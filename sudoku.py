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
    
    class SudokuApp(tk.Tk):
    def __init__(self) -> None:
        super().__init__()
        self.withdraw()
        self.inicio_cancelado = False
        self.title("SUDOKU V2 - Programa 3")
        self.geometry("1040x780")
        self.minsize(980, 720)
        self.configure(bg="#f3f6f4")

        self.usuarios = leer_json(ARCHIVO_USUARIOS, [])
        self.usuario_actual: dict[str, object] | None = None
        if not self.autenticar_usuario():
            self.inicio_cancelado = True
            self.destroy()
            return

        self.configuracion = normalizar_configuracion(leer_json(ARCHIVO_CONFIG, configuracion_default()))
        guardar_json(ARCHIVO_CONFIG, self.configuracion)
        self.bitacora = cargar_bosque_top()
        self.juegos_guardados = leer_json(ARCHIVO_JUEGO_ACTUAL, {})
        self.historial_partidas = self.cargar_historial_partidas()
        self.generador = GeneradorSudoku()

        self.tablero_inicial = [[0] * 9 for _ in range(9)]
        self.tablero_actual = [[0] * 9 for _ in range(9)]
        self.solucion = [[0] * 9 for _ in range(9)]
        self.jugadas_realizadas: deque[tuple[int, int, int]] = deque()
        self.jugadas_eliminadas: deque[tuple[int, int, int]] = deque()

        self.juego_iniciado = False
        self.juego_cargado_pendiente = False
        self.jugador = tk.StringVar(value=str(self.usuario_actual.get("nombre", "")))
        self.correo_jugador = tk.StringVar(value=str(self.usuario_actual.get("correo", "")))
        self.nivel = tk.StringVar(value=str(self.configuracion.get("nivel", "facil")))
        self.nivel_juego_actual = "facil"
        self.nivel_multinivel_actual = "facil"
        self.elemento_seleccionado: int | None = None
        self.celda_seleccionada: tuple[int, int] | None = None
        self.reloj_id: str | None = None
        self.fecha_hora_inicio = ""
        self.segundos_transcurridos = 0
        self.timer_restante = 0
        self.timer_inicial = 0
        self.pistas_usadas = 0
        self.celdas_canvas: dict[tuple[int, int], int] = {}
        self.textos_canvas: dict[tuple[int, int], int] = {}
        self.botones_elementos: dict[int, tk.Button] = {}

        self.crear_interfaz()
        self.aplicar_configuracion_visual()
        self.dibujar_tablero()
        self.deiconify()

    def autenticar_usuario(self) -> bool:
        while True:
            correo = simpledialog.askstring("Ingreso a Sudoku", "Correo electronico:", parent=self)
            if correo is None:
                return False
            correo = correo.strip().lower()
            if not CORREO_REGEX.match(correo):
                messagebox.showerror("Correo invalido", "Digite una direccion de correo valida.")
                continue
            usuario = self.buscar_usuario_por_correo(correo)
            if usuario is None:
                agregar = messagebox.askyesno("Usuario no existe", "El correo no existe. Desea agregar el usuario?")
                if not agregar:
                    continue
                usuario = self.crear_usuario(correo)
                if usuario is None:
                    continue
            codigo = generar_codigo_ingreso()
            usuario["código_ingreso"] = hash_codigo(codigo)
            usuario.pop("codigo_ingreso", None)
            self.guardar_usuarios()
            destino = self.enviar_codigo_ingreso(str(usuario["correo"]), codigo)
            for intento in range(3):
                ingresado = simpledialog.askstring(
                    "Codigo de ingreso",
                    f"Se envio un codigo de 6 digitos a {destino}.\nDigite el codigo:",
                    parent=self,
                )
                if ingresado is None:
                    return False
                if ingresado.strip().isdigit() and len(ingresado.strip()) == 6:
                    codigo_guardado = usuario.get("código_ingreso", usuario.get("codigo_ingreso"))
                    if hash_codigo(ingresado.strip()) == codigo_guardado:
                        self.usuario_actual = usuario
                        return True
                messagebox.showerror("Codigo invalido", f"Codigo incorrecto. Intento {intento + 1} de 3.")

    def crear_usuario(self, correo: str) -> dict[str, object] | None:
        while True:
            nombre = simpledialog.askstring("Nuevo usuario", "Nombre del jugador:", parent=self)
            if nombre is None:
                return None
            nombre = nombre.strip()
            if not 1 <= len(nombre) <= 30:
                messagebox.showerror("Nombre invalido", "El nombre debe tener de 1 a 30 caracteres.")
                continue
            if any(str(usuario.get("nombre", "")).lower() == nombre.lower() for usuario in self.usuarios):
                messagebox.showerror("Nombre repetido", "Ya existe un usuario con ese nombre.")
                continue
            siguiente_id = max((int(usuario.get("id", 0)) for usuario in self.usuarios), default=0) + 1
            usuario = {
                "id": siguiente_id,
                "correo": correo,
                "código_ingreso": "",
                "nombre": nombre,
                "fecha_creación": fecha_iso_basica(),
            }
            self.usuarios.append(usuario)
            self.guardar_usuarios()
            return usuario

    def buscar_usuario_por_correo(self, correo: str) -> dict[str, object] | None:
        for usuario in self.usuarios:
            if str(usuario.get("correo", "")).lower() == correo:
                return usuario
        return None

    def guardar_usuarios(self) -> None:
        guardar_json(ARCHIVO_USUARIOS, self.usuarios)

    def enviar_codigo_ingreso(self, correo: str, codigo: str) -> str:
        #Envia el codigo por SMTP si hay configuracion; si no, crea correo local.
        host = os.environ.get("SUDOKU_SMTP_HOST", "").strip()
        puerto = int(os.environ.get("SUDOKU_SMTP_PORT", "587"))
        usuario = os.environ.get("SUDOKU_SMTP_USER", "").strip()
        contrasena = os.environ.get("SUDOKU_SMTP_PASSWORD", "")
        remitente = os.environ.get("SUDOKU_SMTP_FROM", usuario or "sudoku-v2@local")
        asunto = "Codigo de ingreso Sudoku V2"
        cuerpo = f"Su codigo de ingreso para Sudoku V2 es: {codigo}"

        if host and usuario and contrasena:
            try:
                mensaje = EmailMessage()
                mensaje["From"] = remitente
                mensaje["To"] = correo
                mensaje["Subject"] = asunto
                mensaje.set_content(cuerpo)
                contexto = ssl.create_default_context()
                with smtplib.SMTP(host, puerto, timeout=12) as servidor:
                    servidor.starttls(context=contexto)
                    servidor.login(usuario, contrasena)
                    servidor.send_message(mensaje)
                return correo
            except (OSError, smtplib.SMTPException) as error:
                messagebox.showwarning(
                    "Correo no enviado",
                    f"No se pudo enviar por SMTP.\nSe usara correo local de prueba.\n\nDetalle: {error}",
                )

        ARCHIVO_CORREO_LOCAL.write_text(
            f"Para: {correo}\nAsunto: {asunto}\nFecha: {fecha_legible(fecha_iso_basica())}\n\n{cuerpo}\n",
            encoding="utf-8",
        )
        return str(ARCHIVO_CORREO_LOCAL)

    def cargar_historial_partidas(self) -> dict[str, list[str]]:
        historial = leer_json(ARCHIVO_HISTORIAL_PARTIDAS, {nivel: [] for nivel in NIVELES})
        if not isinstance(historial, dict):
            historial = {nivel: [] for nivel in NIVELES}
        for nivel in NIVELES:
            historial[nivel] = list(historial.get(nivel, []))[-50:]
        return historial

    def guardar_historial_partidas(self) -> None:
        guardar_json(ARCHIVO_HISTORIAL_PARTIDAS, self.historial_partidas)

    def crear_interfaz(self) -> None:
        barra = tk.Frame(self, bg="#17324d")
        barra.pack(fill="x")
        tk.Label(
            barra,
            text="S U D O K U   V 2",
            bg="#17324d",
            fg="white",
            font=("Segoe UI", 22, "bold"),
            padx=18,
            pady=10,
        ).pack(side="left")
        for texto, comando in (
            ("Jugar", self.mostrar_jugar),
            ("Configurar", self.abrir_configuracion),
            ("Ayuda", self.abrir_ayuda),
            ("Acerca de", self.abrir_acerca_de),
            ("Salir", self.destroy),
        ):
            tk.Button(barra, text=texto, command=comando, width=12, bg="#e8eef2").pack(side="left", padx=4)

        cuerpo = tk.Frame(self, bg="#f3f6f4")
        cuerpo.pack(fill="both", expand=True, padx=18, pady=16)

        panel_izquierdo = tk.Frame(cuerpo, bg="#f3f6f4")
        panel_izquierdo.pack(side="left", fill="both", expand=True)
        panel_derecho = tk.Frame(cuerpo, bg="#f3f6f4")
        panel_derecho.pack(side="right", fill="y", padx=(18, 0))

        datos = tk.LabelFrame(panel_izquierdo, text="Datos del juego", bg="#f3f6f4", padx=10, pady=8)
        datos.pack(fill="x", pady=(0, 12))
        tk.Label(datos, text="Jugador:", bg="#f3f6f4").grid(row=0, column=0, sticky="w")
        self.entrada_jugador = tk.Entry(datos, textvariable=self.jugador, width=26, state="readonly")
        self.entrada_jugador.grid(row=0, column=1, padx=8)
        tk.Label(datos, text="Correo:", bg="#f3f6f4").grid(row=0, column=2, sticky="w", padx=(12, 0))
        self.entrada_correo = tk.Entry(datos, textvariable=self.correo_jugador, width=30, state="readonly")
        self.entrada_correo.grid(row=0, column=3, padx=8)
        tk.Label(datos, text="Nivel:", bg="#f3f6f4").grid(row=1, column=0, sticky="w", pady=(8, 0))
        self.combo_nivel = ttk.Combobox(datos, textvariable=self.nivel, values=NIVELES_CONFIG, width=14, state="readonly")
        self.combo_nivel.grid(row=1, column=1, padx=8, pady=(8, 0), sticky="w")
        self.etiqueta_nivel_real = tk.Label(datos, text="", bg="#f3f6f4", font=("Segoe UI", 9, "bold"))
        self.etiqueta_nivel_real.grid(row=1, column=2, columnspan=2, sticky="w", pady=(8, 0))

        self.marco_reloj = tk.LabelFrame(panel_izquierdo, text="Reloj", bg="#f3f6f4", padx=10, pady=8)
        self.marco_reloj.pack(fill="x", pady=(0, 12))
        self.etiqueta_tipo_reloj = tk.Label(self.marco_reloj, text="", bg="#f3f6f4", font=("Segoe UI", 10, "bold"))
        self.etiqueta_tipo_reloj.grid(row=0, column=0, padx=8)
        self.etiqueta_reloj = tk.Label(self.marco_reloj, text="00:00:00", bg="#f3f6f4", font=("Consolas", 20, "bold"))
        self.etiqueta_reloj.grid(row=0, column=1, padx=8)
        self.marco_timer = tk.Frame(self.marco_reloj, bg="#f3f6f4")
        self.marco_timer.grid(row=0, column=2, padx=10)
        self.spin_horas = tk.Spinbox(self.marco_timer, from_=0, to=4, width=3)
        self.spin_minutos = tk.Spinbox(self.marco_timer, from_=0, to=59, width=3)
        self.spin_segundos = tk.Spinbox(self.marco_timer, from_=0, to=59, width=3)
        for columna, (texto, spin) in enumerate((("Horas", self.spin_horas), ("Minutos", self.spin_minutos), ("Segundos", self.spin_segundos))):
            tk.Label(self.marco_timer, text=texto, bg="#f3f6f4").grid(row=0, column=columna)
            spin.grid(row=1, column=columna, padx=3)

        self.canvas = tk.Canvas(panel_izquierdo, width=540, height=540, bg="white", highlightthickness=0)
        self.canvas.pack(pady=8)
        self.canvas.bind("<Button-1>", self.click_tablero)

        panel_elementos = tk.LabelFrame(panel_derecho, text="Elementos", bg="#f3f6f4", padx=12, pady=12)
        panel_elementos.pack(fill="x")
        for indice in range(9):
            valor = indice + 1
            boton = tk.Button(
                panel_elementos,
                text=str(valor),
                width=5,
                height=2,
                font=("Segoe UI", 13, "bold"),
                command=lambda numero=valor: self.seleccionar_elemento(numero),
            )
            boton.grid(row=indice // 3, column=indice % 3, padx=4, pady=4)
            self.botones_elementos[valor] = boton

        acciones = tk.LabelFrame(panel_derecho, text="Acciones", bg="#f3f6f4", padx=12, pady=12)
        acciones.pack(fill="x", pady=14)
        botones = (
            ("INICIAR\nJUEGO", self.iniciar_juego),
            ("GUARDAR\nJUEGO", self.guardar_juego),
            ("CARGAR\nJUEGO", self.cargar_juego),
            ("DESHACER\nJUGADA", self.deshacer_jugada),
            ("REHACER\nJUGADA", self.rehacer_jugada),
            ("BORRAR\nJUEGO", self.borrar_juego),
            ("TERMINAR\nJUEGO", self.terminar_juego),
            ("PISTA", self.dar_pista),
            ("TOP X", self.mostrar_top),
        )
        self.boton_iniciar: tk.Button | None = None
        for indice, (texto, comando) in enumerate(botones):
            boton = tk.Button(acciones, text=texto, width=14, height=2, command=comando, bg="#ffffff")
            boton.grid(row=indice, column=0, sticky="ew", pady=3)
            if texto.startswith("INICIAR"):
                self.boton_iniciar = boton

        self.estado = tk.Label(self, text="Listo para jugar.", anchor="w", bg="#dfe8e2", padx=12, pady=8)
        self.estado.pack(fill="x")
