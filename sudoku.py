#Sudoku V2 - Programa 3: mantenimiento y mejoras.

#Mejoras implementadas:
#- Acceso por cuentas con usuarios.json y codigo de ingreso SHA-256.
#- Generacion automatica de partidas por dificultad, sin archivo pregrabado.
#- Panel de elementos: numeros, letras o 9 elementos definidos por el jugador.
#- Modo multinivel ciclico: facil -> intermedio -> dificil -> facil.
#- Top X con objetos Partida almacenados en tres ABB serializados con pickle.
#- Funcionalidad propia: boton PISTA para completar una celda correcta.


from __future__ import annotations

import hashlib
import json
import os
import pickle
import random
import re
import smtplib
import ssl
import tkinter as tk
from collections import deque
from copy import deepcopy
from datetime import datetime
from email.message import EmailMessage
from pathlib import Path
from tkinter import messagebox, simpledialog, ttk


BASE_DIR = Path(__file__).resolve().parent
ARCHIVO_CONFIG = BASE_DIR / "sudoku2026configuracion.json"
ARCHIVO_USUARIOS = BASE_DIR / "usuarios.json"
ARCHIVO_BITACORA = BASE_DIR / "sudoku2026_bitacora_jugadas.pkl"
ARCHIVO_JUEGO_ACTUAL = BASE_DIR / "sudoku2026juegoactual.json"
ARCHIVO_TOP = BASE_DIR / "sudoku2026_top.pdf"
ARCHIVO_MANUAL = BASE_DIR / "manual_de_usuario_sudoku.PDF"
ARCHIVO_HISTORIAL_PARTIDAS = BASE_DIR / "sudoku2026_historial_partidas.json"
ARCHIVO_CORREO_LOCAL = BASE_DIR / "correo_simulado_codigo_ingreso.txt"

NIVELES = ("facil", "intermedio", "dificil")
NIVELES_CONFIG = ("facil", "intermedio", "dificil", "multinivel")
ELEMENTOS_NUMEROS = tuple(str(numero) for numero in range(1, 10))
ELEMENTOS_LETRAS = tuple(chr(ord("A") + indice) for indice in range(9))
ELEMENTOS_PERSONALIZADOS_DEFAULT = ("@", "#", "$", "%", "&", "?", "!", "+", "*")
CLAVES_TIMER = ("horas", "minutos", "segundos")
DIFICULTAD_CELDAS_INICIALES = {"facil": 40, "intermedio": 32, "dificil": 26}
CORREO_REGEX = re.compile(r"^[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}$")


class Partida:
    #Representa una partida terminada que puede aparecer en el Top X.

    def __init__(self, jugador: str, correo: str, dificultad: str, tiempo: int, fecha_hora: str, pistas: int = 0) -> None:
        self.jugador = jugador
        self.correo = correo
        self.dificultad = dificultad
        self.tiempo = int(tiempo)
        self.fecha_hora = fecha_hora
        self.pistas = int(pistas)

    def llave_ordenamiento(self) -> tuple[int, str, str]:
        return (self.tiempo, self.fecha_hora, self.jugador.lower())

    def get_partida(self, posicion: int | None = None) -> str:
        prefijo = f"{posicion:>2}- " if posicion is not None else ""
        return (
            f"{prefijo}{self.jugador[:22]:<22} "
            f"{segundos_a_texto(self.tiempo):<10} "
            f"{fecha_legible(self.fecha_hora):<19} "
            f"Pistas: {self.pistas}"
        )


class NodoABB:
    #Nodo de un arbol binario de busqueda para objetos Partida.

    def __init__(self, partida: Partida) -> None:
        self.partida = partida
        self.izquierdo: NodoABB | None = None
        self.derecho: NodoABB | None = None


class ABB:
    #ABB ordenado por tiempo de finalizacion de partida.

    def __init__(self) -> None:
        self.raiz: NodoABB | None = None

    def insertar_nodo(self, partida: Partida) -> None:
        def insertar_recursivo(nodo: NodoABB | None, nueva: Partida) -> NodoABB:
            if nodo is None:
                return NodoABB(nueva)
            if nueva.llave_ordenamiento() < nodo.partida.llave_ordenamiento():
                nodo.izquierdo = insertar_recursivo(nodo.izquierdo, nueva)
            else:
                nodo.derecho = insertar_recursivo(nodo.derecho, nueva)
            return nodo

        self.raiz = insertar_recursivo(self.raiz, partida)

    def recorrer_arbol(self) -> list[Partida]:
        partidas: list[Partida] = []

        def recorrer_recursivo(nodo: NodoABB | None) -> None:
            if nodo is None:
                return
            recorrer_recursivo(nodo.izquierdo)
            partidas.append(nodo.partida)
            recorrer_recursivo(nodo.derecho)

        recorrer_recursivo(self.raiz)
        return partidas

def configuracion_default() -> dict[str, object]:
    return {
        "nivel": "facil",
        "reloj": {
            "tipo": "cronometro",
            "horas": 0,
            "minutos": 0,
            "segundos": 0,
            "multinivel": {
                "facil": {"horas": 0, "minutos": 10, "segundos": 0},
                "intermedio": {"horas": 0, "minutos": 15, "segundos": 0},
                "dificil": {"horas": 0, "minutos": 20, "segundos": 0},
            },
        },
        "top x": 3,
        "elementos": "numeros",
        "elementos_personalizados": list(ELEMENTOS_PERSONALIZADOS_DEFAULT),
    }


def normalizar_configuracion(configuracion: object) -> dict[str, object]:
    base = configuracion_default()
    if not isinstance(configuracion, dict):
        return base
    base.update(configuracion)
    if base.get("nivel") not in NIVELES_CONFIG:
        base["nivel"] = "facil"
    if base.get("elementos") not in ("numeros", "letras", "personalizados"):
        base["elementos"] = "numeros"
    personalizados = base.get("elementos_personalizados")
    if not validar_lista_elementos(personalizados):
        base["elementos_personalizados"] = list(ELEMENTOS_PERSONALIZADOS_DEFAULT)
    reloj_default = configuracion_default()["reloj"]
    reloj = base.get("reloj")
    if not isinstance(reloj, dict):
        reloj = deepcopy(reloj_default)
    for clave, valor in reloj_default.items():
        reloj.setdefault(clave, deepcopy(valor))
    if reloj.get("tipo") not in ("cronometro", "timer", "sin reloj"):
        reloj["tipo"] = "cronometro"
    base["reloj"] = reloj
    try:
        top = int(base.get("top x", 3))
    except (TypeError, ValueError):
        top = 3
    base["top x"] = min(10, max(0, top))
    return base


def validar_lista_elementos(elementos: object) -> bool:
    if not isinstance(elementos, list) or len(elementos) != 9:
        return False
    limpios = [str(elemento).strip() for elemento in elementos]
    if any(not elemento or len(elemento) > 3 for elemento in limpios):
        return False
    if any(elemento.isspace() for elemento in limpios):
        return False
    return len(set(limpios)) == 9


def leer_json(ruta: Path, valor_default: object) -> object:
    if not ruta.exists():
        guardar_json(ruta, valor_default)
        return deepcopy(valor_default)
    try:
        return json.loads(ruta.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, OSError):
        guardar_json(ruta, valor_default)
        return deepcopy(valor_default)


def guardar_json(ruta: Path, datos: object) -> None:
    ruta.write_text(json.dumps(datos, indent=4, ensure_ascii=False), encoding="utf-8")


def bosque_default() -> dict[str, ABB]:
    return {nivel: ABB() for nivel in NIVELES}


def cargar_bosque_top() -> dict[str, ABB]:
    if not ARCHIVO_BITACORA.exists():
        bosque = bosque_default()
        guardar_bosque_top(bosque)
        return bosque
    try:
        with ARCHIVO_BITACORA.open("rb") as archivo:
            bosque = pickle.load(archivo)
    except (OSError, pickle.PickleError, EOFError, AttributeError):
        bosque = bosque_default()
        guardar_bosque_top(bosque)
        return bosque
    if not isinstance(bosque, dict):
        bosque = bosque_default()
    for nivel in NIVELES:
        if not isinstance(bosque.get(nivel), ABB):
            bosque[nivel] = ABB()
    return bosque


def guardar_bosque_top(bosque: dict[str, ABB]) -> None:
    with ARCHIVO_BITACORA.open("wb") as archivo:
        pickle.dump(bosque, archivo)


def segundos_a_texto(total: int) -> str:
    total = max(0, int(total))
    horas = total // 3600
    minutos = (total % 3600) // 60
    segundos = total % 60
    return f"{horas:02d}:{minutos:02d}:{segundos:02d}"


def fecha_iso_basica() -> str:
    return datetime.now().strftime("%Y%m%dT%H%M%S")


def fecha_legible(fecha: str) -> str:
    try:
        return datetime.strptime(fecha, "%Y%m%dT%H%M%S").strftime("%d-%m-%Y %H:%M:%S")
    except ValueError:
        return fecha


def hash_codigo(codigo: str) -> str:
    return hashlib.sha256(codigo.encode("utf-8")).hexdigest()


def generar_codigo_ingreso() -> str:
    return f"{random.randint(0, 999999):06d}"


def escapar_pdf(texto: str) -> str:
    return texto.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")


def crear_pdf_simple(ruta: Path, titulo: str, lineas: list[str]) -> None:
    #Genera un PDF basico sin dependencias externas.
    paginas = []
    lineas_por_pagina = 42
    for inicio in range(0, len(lineas), lineas_por_pagina):
        paginas.append(lineas[inicio: inicio + lineas_por_pagina])
    if not paginas:
        paginas = [[]]

    objetos: list[str] = [
        "<< /Type /Catalog /Pages 2 0 R >>",
        f"<< /Type /Pages /Kids [{' '.join(f'{3 + i * 2} 0 R' for i in range(len(paginas)))}] /Count {len(paginas)} >>",
    ]
    for indice, pagina in enumerate(paginas):
        pagina_obj = 3 + indice * 2
        contenido_obj = pagina_obj + 1
        comandos = ["BT", "/F1 18 Tf", "72 760 Td", f"({escapar_pdf(titulo)}) Tj"]
        comandos += ["/F1 10 Tf", "0 -28 Td"]
        for linea in pagina:
            comandos.append(f"({escapar_pdf(linea)}) Tj")
            comandos.append("0 -16 Td")
        comandos.append("ET")
        contenido = "\n".join(comandos)
        objetos.append(
            f"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] "
            f"/Resources << /Font << /F1 << /Type /Font /Subtype /Type1 /BaseFont /Courier >> >> >> "
            f"/Contents {contenido_obj} 0 R >>"
        )
        objetos.append(f"<< /Length {len(contenido.encode('latin-1', errors='replace'))} >>\nstream\n{contenido}\nendstream")

    salida = ["%PDF-1.4\n"]
    offsets = [0]
    for numero, objeto in enumerate(objetos, start=1):
        offsets.append(sum(len(parte.encode("latin-1", errors="replace")) for parte in salida))
        salida.append(f"{numero} 0 obj\n{objeto}\nendobj\n")
    xref = sum(len(parte.encode("latin-1", errors="replace")) for parte in salida)
    salida.append(f"xref\n0 {len(objetos) + 1}\n0000000000 65535 f \n")
    for offset in offsets[1:]:
        salida.append(f"{offset:010d} 00000 n \n")
    salida.append(f"trailer\n<< /Size {len(objetos) + 1} /Root 1 0 R >>\nstartxref\n{xref}\n%%EOF")
    ruta.write_bytes("".join(salida).encode("latin-1", errors="replace"))


def patron_tablero(tablero: list[list[int]]) -> str:
    return "".join(str(celda) for fila in tablero for celda in fila)


class GeneradorSudoku:
    #Genera tableros aleatorios validos por backtracking recursivo.

    def generar(self, nivel: str) -> tuple[list[list[int]], list[list[int]]]:
        solucion = self.generar_solucion()
        inicial = self.quitar_celdas_con_solucion_unica(solucion, DIFICULTAD_CELDAS_INICIALES[nivel])
        return inicial, solucion

    def generar_solucion(self) -> list[list[int]]:
        tablero = [[0] * 9 for _ in range(9)]
        self.llenar_tablero(tablero)
        return tablero

    def llenar_tablero(self, tablero: list[list[int]]) -> bool:
        celda = self.buscar_vacia(tablero)
        if celda is None:
            return True
        fila, columna = celda
        numeros = list(range(1, 10))
        random.shuffle(numeros)
        for numero in numeros:
            if self.es_valido(tablero, fila, columna, numero):
                tablero[fila][columna] = numero
                if self.llenar_tablero(tablero):
                    return True
                tablero[fila][columna] = 0
        return False

    def quitar_celdas_con_solucion_unica(self, solucion: list[list[int]], pistas_objetivo: int) -> list[list[int]]:
        tablero = deepcopy(solucion)
        posiciones = [(fila, columna) for fila in range(9) for columna in range(9)]
        random.shuffle(posiciones)
        celdas_a_quitar = 81 - pistas_objetivo
        quitadas = 0
        intentos = 0
        indice = 0
        while quitadas < celdas_a_quitar and intentos < 180:
            if indice >= len(posiciones):
                random.shuffle(posiciones)
                indice = 0
            fila, columna = posiciones[indice]
            indice += 1
            intentos += 1
            if tablero[fila][columna] == 0:
                continue
            respaldo = tablero[fila][columna]
            tablero[fila][columna] = 0
            if self.contar_soluciones(deepcopy(tablero), 2) == 1:
                quitadas += 1
            else:
                tablero[fila][columna] = respaldo
        return tablero

    def contar_soluciones(self, tablero: list[list[int]], limite: int) -> int:
        celda = self.buscar_vacia_mrv(tablero)
        if celda is None:
            return 1
        fila, columna, candidatos = celda
        total = 0
        for numero in candidatos:
            tablero[fila][columna] = numero
            total += self.contar_soluciones(tablero, limite)
            tablero[fila][columna] = 0
            if total >= limite:
                break
        return total

    def buscar_vacia(self, tablero: list[list[int]]) -> tuple[int, int] | None:
        for fila in range(9):
            for columna in range(9):
                if tablero[fila][columna] == 0:
                    return fila, columna
        return None

    def buscar_vacia_mrv(self, tablero: list[list[int]]) -> tuple[int, int, list[int]] | None:
        mejor: tuple[int, int, list[int]] | None = None
        for fila in range(9):
            for columna in range(9):
                if tablero[fila][columna] != 0:
                    continue
                candidatos = [numero for numero in range(1, 10) if self.es_valido(tablero, fila, columna, numero)]
                if not candidatos:
                    return fila, columna, []
                if mejor is None or len(candidatos) < len(mejor[2]):
                    mejor = fila, columna, candidatos
        return mejor

    def es_valido(self, tablero: list[list[int]], fila: int, columna: int, numero: int) -> bool:
        if any(tablero[fila][col] == numero for col in range(9)):
            return False
        if any(tablero[fil][columna] == numero for fil in range(9)):
            return False
        inicio_fila = (fila // 3) * 3
        inicio_columna = (columna // 3) * 3
        for fil in range(inicio_fila, inicio_fila + 3):
            for col in range(inicio_columna, inicio_columna + 3):
                if tablero[fil][col] == numero:
                    return False
        return True