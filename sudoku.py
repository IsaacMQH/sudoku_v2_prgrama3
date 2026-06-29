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


    def mostrar_jugar(self) -> None:
        self.estado.config(text="Opcion Jugar activa.")

    def abrir_configuracion(self) -> None:
        ventana = tk.Toplevel(self)
        ventana.title("Configurar Sudoku V2")
        ventana.resizable(False, False)
        ventana.transient(self)
        ventana.grab_set()

        nivel_var = tk.StringVar(value=str(self.configuracion.get("nivel", "facil")))
        reloj = dict(self.configuracion.get("reloj", {}))
        reloj_var = tk.StringVar(value=str(reloj.get("tipo", "cronometro")))
        elementos_var = tk.StringVar(value=str(self.configuracion.get("elementos", "numeros")))
        top_var = tk.StringVar(value=str(self.configuracion.get("top x", 3)))
        personalizados = list(self.configuracion.get("elementos_personalizados", ELEMENTOS_PERSONALIZADOS_DEFAULT))

        marco = tk.Frame(ventana, padx=18, pady=16)
        marco.pack(fill="both", expand=True)
        tk.Label(marco, text="Nivel").grid(row=0, column=0, sticky="w")
        for indice, nivel in enumerate(NIVELES_CONFIG, start=1):
            texto = nivel.capitalize() if nivel != "multinivel" else "Multinivel"
            tk.Radiobutton(marco, text=texto, value=nivel, variable=nivel_var).grid(row=indice, column=0, sticky="w")

        tk.Label(marco, text="Reloj").grid(row=0, column=1, sticky="w", padx=(28, 0))
        for indice, (valor, texto) in enumerate((("cronometro", "Cronometro"), ("timer", "Timer"), ("sin reloj", "No usar reloj")), start=1):
            tk.Radiobutton(marco, text=texto, value=valor, variable=reloj_var).grid(row=indice, column=1, sticky="w", padx=(28, 0))

        tk.Label(marco, text="Timer normal").grid(row=5, column=0, pady=(12, 0), sticky="w")
        horas = tk.Spinbox(marco, from_=0, to=4, width=4)
        minutos = tk.Spinbox(marco, from_=0, to=59, width=4)
        segundos = tk.Spinbox(marco, from_=0, to=59, width=4)
        for spin, valor in ((horas, reloj.get("horas", 0)), (minutos, reloj.get("minutos", 0)), (segundos, reloj.get("segundos", 0))):
            spin.delete(0, "end")
            spin.insert(0, str(valor))
        for columna, (texto, spin) in enumerate((("Horas", horas), ("Minutos", minutos), ("Segundos", segundos))):
            tk.Label(marco, text=texto).grid(row=6, column=columna, padx=6)
            spin.grid(row=7, column=columna, padx=6)

        tk.Label(marco, text="Timer multinivel").grid(row=8, column=0, pady=(12, 0), sticky="w")
        tk.Label(marco, text="Horas").grid(row=9, column=1)
        tk.Label(marco, text="Minutos").grid(row=9, column=2)
        tk.Label(marco, text="Segundos").grid(row=9, column=3)
        spins_multinivel: dict[str, dict[str, tk.Spinbox]] = {}
        tiempos_multi = dict(reloj.get("multinivel", {}))
        for fila, nivel in enumerate(NIVELES, start=10):
            tk.Label(marco, text=nivel.capitalize()).grid(row=fila, column=0, sticky="w")
            spins_multinivel[nivel] = {}
            valores_nivel = dict(tiempos_multi.get(nivel, {}))
            for columna, clave in enumerate(CLAVES_TIMER, start=1):
                maximo = 4 if clave == "horas" else 59
                spin = tk.Spinbox(marco, from_=0, to=maximo, width=4)
                spin.delete(0, "end")
                spin.insert(0, str(valores_nivel.get(clave, 0)))
                spin.grid(row=fila, column=columna, padx=4)
                spins_multinivel[nivel][clave] = spin

        tk.Label(marco, text="Top X (0 a 10)").grid(row=13, column=0, pady=(14, 0), sticky="w")
        tk.Entry(marco, textvariable=top_var, width=8).grid(row=13, column=1, sticky="w")

        tk.Label(marco, text="Panel de elementos").grid(row=14, column=0, pady=(14, 0), sticky="w")
        tk.Radiobutton(marco, text="Numeros", value="numeros", variable=elementos_var).grid(row=15, column=0, sticky="w")
        tk.Radiobutton(marco, text="Letras A-I", value="letras", variable=elementos_var).grid(row=15, column=1, sticky="w")
        tk.Radiobutton(marco, text="Definido por jugador", value="personalizados", variable=elementos_var).grid(row=15, column=2, sticky="w")
        tk.Label(marco, text="Elementos propios").grid(row=16, column=0, pady=(10, 0), sticky="w")
        entradas_personalizadas: list[tk.Entry] = []
        for indice in range(9):
            entrada = tk.Entry(marco, width=5)
            entrada.insert(0, str(personalizados[indice]))
            entrada.grid(row=17 + indice // 3, column=indice % 3, padx=6, pady=3, sticky="w")
            entradas_personalizadas.append(entrada)

        def leer_tiempo(spins: dict[str, tk.Spinbox]) -> dict[str, int] | None:
            try:
                tiempo = {clave: int(spins[clave].get()) for clave in CLAVES_TIMER}
            except ValueError:
                return None
            if not (0 <= tiempo["horas"] <= 4 and 0 <= tiempo["minutos"] <= 59 and 0 <= tiempo["segundos"] <= 59):
                return None
            return tiempo

        def guardar_configuracion() -> None:
            try:
                top = int(top_var.get())
            except ValueError:
                messagebox.showerror("Error", "Top X debe ser entero.")
                return
            if not 0 <= top <= 10:
                messagebox.showerror("Error", "Top X debe estar entre 0 y 10.")
                return
            tiempo_normal = leer_tiempo({"horas": horas, "minutos": minutos, "segundos": segundos})
            if tiempo_normal is None:
                messagebox.showerror("Error", "Timer normal invalido.")
                return
            if reloj_var.get() == "timer" and nivel_var.get() != "multinivel" and sum(tiempo_normal.values()) == 0:
                messagebox.showerror("Error", "El timer normal debe tener al menos un valor mayor a cero.")
                return
            tiempos_guardar: dict[str, dict[str, int]] = {}
            for nivel in NIVELES:
                tiempo_nivel = leer_tiempo(spins_multinivel[nivel])
                if tiempo_nivel is None:
                    messagebox.showerror("Error", f"Timer invalido para nivel {nivel}.")
                    return
                if reloj_var.get() == "timer" and nivel_var.get() == "multinivel" and sum(tiempo_nivel.values()) == 0:
                    messagebox.showerror("Error", f"El nivel {nivel} debe tener tiempo mayor a cero.")
                    return
                tiempos_guardar[nivel] = tiempo_nivel
            elementos_propios = [entrada.get().strip() for entrada in entradas_personalizadas]
            if not validar_lista_elementos(elementos_propios):
                messagebox.showerror("Error", "Los 9 elementos propios deben ser no vacios, diferentes y de maximo 3 caracteres.")
                return
            self.configuracion = {
                "nivel": nivel_var.get(),
                "reloj": {
                    "tipo": reloj_var.get(),
                    "horas": tiempo_normal["horas"],
                    "minutos": tiempo_normal["minutos"],
                    "segundos": tiempo_normal["segundos"],
                    "multinivel": tiempos_guardar,
                },
                "top x": top,
                "elementos": elementos_var.get(),
                "elementos_personalizados": elementos_propios,
            }
            guardar_json(ARCHIVO_CONFIG, self.configuracion)
            self.nivel.set(nivel_var.get())
            if nivel_var.get() == "multinivel":
                self.nivel_multinivel_actual = "facil"
            self.aplicar_configuracion_visual()
            ventana.destroy()
            self.estado.config(text="Configuracion guardada.")

        tk.Button(marco, text="Guardar configuracion", command=guardar_configuracion).grid(row=20, column=0, columnspan=4, pady=16)

    def aplicar_configuracion_visual(self) -> None:
        elementos = self.elementos_actuales()
        for valor, boton in self.botones_elementos.items():
            boton.config(text=elementos[valor - 1], bg="#ffffff", relief="raised")
        tipo = dict(self.configuracion.get("reloj", {})).get("tipo", "cronometro")
        if tipo == "sin reloj":
            self.marco_reloj.pack_forget()
        else:
            if not self.marco_reloj.winfo_manager():
                self.marco_reloj.pack(fill="x", pady=(0, 12), before=self.canvas)
            self.etiqueta_tipo_reloj.config(text="Timer" if tipo == "timer" else "Cronometro")
            if tipo == "timer":
                self.marco_timer.grid()
                tiempo = self.obtener_tiempo_timer_configurado(self.nivel_juego_actual)
                for spin, clave in ((self.spin_horas, "horas"), (self.spin_minutos, "minutos"), (self.spin_segundos, "segundos")):
                    spin.config(state="normal")
                    spin.delete(0, "end")
                    spin.insert(0, str(tiempo.get(clave, 0)))
            else:
                self.marco_timer.grid_remove()
            self.actualizar_etiqueta_reloj()
        self.actualizar_etiqueta_nivel_real()

    def elementos_actuales(self) -> tuple[str, ...]:
        tipo = self.configuracion.get("elementos")
        if tipo == "letras":
            return ELEMENTOS_LETRAS
        if tipo == "personalizados":
            elementos = self.configuracion.get("elementos_personalizados", list(ELEMENTOS_PERSONALIZADOS_DEFAULT))
            if validar_lista_elementos(elementos):
                return tuple(str(elemento) for elemento in elementos)
        return ELEMENTOS_NUMEROS

    def texto_elemento(self, valor: int) -> str:
        if valor == 0:
            return ""
        return self.elementos_actuales()[valor - 1]

    def actualizar_etiqueta_nivel_real(self) -> None:
        if self.nivel.get() == "multinivel":
            self.etiqueta_nivel_real.config(text=f"Modo multinivel - siguiente nivel: {self.nivel_multinivel_actual}")
        else:
            self.etiqueta_nivel_real.config(text=f"Nivel actual: {self.nivel.get()}")

    def dibujar_tablero(self) -> None:
        self.canvas.delete("all")
        self.celdas_canvas.clear()
        self.textos_canvas.clear()
        tamano = 60
        for fila in range(9):
            for columna in range(9):
                x1, y1 = columna * tamano, fila * tamano
                x2, y2 = x1 + tamano, y1 + tamano
                fijo = self.tablero_inicial[fila][columna] != 0
                seleccionada = self.celda_seleccionada == (fila, columna)
                color = "#d9ead3" if seleccionada else ("#dde7f2" if fijo else "#ffffff")
                rect = self.canvas.create_rectangle(x1, y1, x2, y2, fill=color, outline="#b8c2c9")
                texto = self.canvas.create_text(
                    x1 + tamano / 2,
                    y1 + tamano / 2,
                    text=self.texto_elemento(self.tablero_actual[fila][columna]),
                    font=("Segoe UI", 20, "bold" if fijo else "normal"),
                    fill="#17324d" if fijo else "#1d1d1f",
                )
                self.celdas_canvas[(fila, columna)] = rect
                self.textos_canvas[(fila, columna)] = texto
        for indice in range(10):
            ancho = 4 if indice % 3 == 0 else 1
            self.canvas.create_line(indice * tamano, 0, indice * tamano, 540, width=ancho, fill="#1d2935")
            self.canvas.create_line(0, indice * tamano, 540, indice * tamano, width=ancho, fill="#1d2935")

    def seleccionar_elemento(self, valor: int) -> None:
        self.elemento_seleccionado = valor
        for numero, boton in self.botones_elementos.items():
            boton.config(bg="#bde5c8" if numero == valor else "#ffffff", relief="sunken" if numero == valor else "raised")
        self.estado.config(text=f"Elemento seleccionado: {self.texto_elemento(valor)}")

    def validar_nombre(self) -> str | None:
        if self.usuario_actual is None:
            return None
        nombre = str(self.usuario_actual.get("nombre", "")).strip()
        if not nombre:
            messagebox.showerror("Error", "La cuenta no tiene nombre de jugador.")
            return None
        self.jugador.set(nombre)
        return nombre

    def iniciar_juego(self) -> None:
        if self.juego_iniciado:
            return
        nombre = self.validar_nombre()
        if not nombre:
            return
        self.nivel.set(self.nivel.get() if self.nivel.get() in NIVELES_CONFIG else str(self.configuracion.get("nivel", "facil")))
        self.configuracion["nivel"] = self.nivel.get()
        self.nivel_juego_actual = self.nivel_multinivel_actual if self.nivel.get() == "multinivel" else self.nivel.get()
        continua_juego_cargado = self.juego_cargado_pendiente
        if not continua_juego_cargado:
            self.generar_partida_aleatoria(self.nivel_juego_actual)
        if not self.preparar_reloj(continua_juego_cargado):
            return
        self.juego_cargado_pendiente = False
        self.juego_iniciado = True
        self.fecha_hora_inicio = self.fecha_hora_inicio or fecha_iso_basica()
        self.jugadas_realizadas.clear()
        self.jugadas_eliminadas.clear()
        self.pistas_usadas = 0 if not continua_juego_cargado else self.pistas_usadas
        if self.boton_iniciar is not None:
            self.boton_iniciar.config(state="disabled")
        self.combo_nivel.config(state="disabled")
        self.actualizar_etiqueta_nivel_real()
        self.dibujar_tablero()
        self.iniciar_reloj()
        self.estado.config(text=f"Juego iniciado. Nivel: {self.nivel_juego_actual}.")

    def generar_partida_aleatoria(self, nivel: str) -> None:
        for _ in range(80):
            tablero, solucion = self.generador.generar(nivel)
            firma = patron_tablero(tablero)
            if firma not in self.historial_partidas[nivel]:
                self.tablero_inicial = tablero
                self.tablero_actual = deepcopy(tablero)
                self.solucion = solucion
                self.historial_partidas[nivel].append(firma)
                self.historial_partidas[nivel] = self.historial_partidas[nivel][-50:]
                self.guardar_historial_partidas()
                self.fecha_hora_inicio = fecha_iso_basica()
                return
        self.tablero_inicial = tablero
        self.tablero_actual = deepcopy(tablero)
        self.solucion = solucion
        self.fecha_hora_inicio = fecha_iso_basica()

    def obtener_tiempo_timer_configurado(self, nivel: str) -> dict[str, int]:
        reloj = dict(self.configuracion.get("reloj", {}))
        if self.nivel.get() == "multinivel":
            multi = dict(reloj.get("multinivel", {}))
            return dict(multi.get(nivel, {"horas": 0, "minutos": 10, "segundos": 0}))
        return {clave: int(reloj.get(clave, 0)) for clave in CLAVES_TIMER}

    def preparar_reloj(self, continua_juego_cargado: bool = False) -> bool:
        reloj = dict(self.configuracion.get("reloj", {}))
        tipo = reloj.get("tipo", "cronometro")
        self.segundos_transcurridos = int(getattr(self, "segundos_transcurridos", 0) or 0) if continua_juego_cargado else 0
        if tipo == "timer":
            if self.nivel.get() == "multinivel":
                tiempo = self.obtener_tiempo_timer_configurado(self.nivel_juego_actual)
                h, m, s = int(tiempo["horas"]), int(tiempo["minutos"]), int(tiempo["segundos"])
            else:
                try:
                    h, m, s = int(self.spin_horas.get()), int(self.spin_minutos.get()), int(self.spin_segundos.get())
                except ValueError:
                    messagebox.showerror("Error", "El timer debe tener numeros enteros.")
                    return False
            if not (0 <= h <= 4 and 0 <= m <= 59 and 0 <= s <= 59) or h + m + s == 0:
                messagebox.showerror("Error", "Timer invalido: horas 0-4, minutos 0-59, segundos 0-59 y al menos un valor mayor a cero.")
                return False
            self.timer_inicial = h * 3600 + m * 60 + s
            if not continua_juego_cargado or self.timer_restante <= 0:
                self.timer_restante = self.timer_inicial
            if self.nivel.get() != "multinivel":
                self.configuracion["reloj"] = {**reloj, "tipo": "timer", "horas": h, "minutos": m, "segundos": s}
        self.actualizar_etiqueta_reloj()
        return True

    def iniciar_reloj(self) -> None:
        self.detener_reloj()
        if dict(self.configuracion.get("reloj", {})).get("tipo") != "sin reloj":
            self.reloj_id = self.after(1000, self.tick_reloj)

    def detener_reloj(self) -> None:
        if self.reloj_id is not None:
            self.after_cancel(self.reloj_id)
            self.reloj_id = None

    def tick_reloj(self) -> None:
        if not self.juego_iniciado:
            return
        tipo = dict(self.configuracion.get("reloj", {})).get("tipo", "cronometro")
        if tipo == "timer":
            self.timer_restante -= 1
            if self.timer_restante <= 0:
                self.timer_restante = 0
                self.actualizar_etiqueta_reloj()
                continuar = messagebox.askyesno("Tiempo expirado", "TIEMPO EXPIRADO. DESEA CONTINUAR EL MISMO JUEGO?")
                if continuar:
                    self.configuracion["reloj"]["tipo"] = "cronometro"
                    self.segundos_transcurridos = self.timer_inicial
                    self.aplicar_configuracion_visual()
                else:
                    self.reiniciar_estado_juego(limpiar_tablero=True)
                    return
            else:
                self.actualizar_etiqueta_reloj()
        else:
            self.segundos_transcurridos += 1
            self.actualizar_etiqueta_reloj()
        self.reloj_id = self.after(1000, self.tick_reloj)

    def actualizar_etiqueta_reloj(self) -> None:
        tipo = dict(self.configuracion.get("reloj", {})).get("tipo", "cronometro")
        if tipo == "timer":
            self.etiqueta_reloj.config(text=segundos_a_texto(self.timer_restante))
        elif tipo == "sin reloj":
            self.etiqueta_reloj.config(text="")
        else:
            self.etiqueta_reloj.config(text=segundos_a_texto(self.segundos_transcurridos))

    def click_tablero(self, evento: tk.Event) -> None:
        fila = int(evento.y // 60)
        columna = int(evento.x // 60)
        if not (0 <= fila < 9 and 0 <= columna < 9):
            return
        self.celda_seleccionada = (fila, columna)
        if not self.juego_iniciado:
            self.dibujar_tablero()
            messagebox.showwarning("Aviso", "NO SE HA INICIADO EL JUEGO.")
            return
        if self.elemento_seleccionado is None:
            self.dibujar_tablero()
            messagebox.showwarning("Aviso", "FALTA SELECCIONAR UN ELEMENTO.")
            return
        self.realizar_jugada(fila, columna, self.elemento_seleccionado)

    def realizar_jugada(self, fila: int, columna: int, valor: int) -> None:
        if self.tablero_inicial[fila][columna] != 0:
            self.marcar_error([(fila, columna)], "JUGADA NO ES VALIDA PORQUE ESTE ES UN ELEMENTO FIJO.")
            return
        if valor != self.solucion[fila][columna]:
            self.marcar_error([(fila, columna)], "JUGADA NO ES VALIDA PORQUE NO CORRESPONDE A LA SOLUCION.")
            self.tablero_actual[fila][columna] = 0
            self.dibujar_tablero()
            return
        conflicto, mensaje = self.buscar_conflicto(fila, columna, valor)
        if conflicto:
            self.marcar_error([conflicto, (fila, columna)], mensaje)
            self.tablero_actual[fila][columna] = 0
            self.dibujar_tablero()
            return
        self.tablero_actual[fila][columna] = valor
        self.jugadas_realizadas.append((fila, columna, valor))
        self.jugadas_eliminadas.clear()
        self.dibujar_tablero()
        if self.tablero_completo():
            self.finalizar_juego_completado()

    def buscar_conflicto(self, fila: int, columna: int, valor: int) -> tuple[tuple[int, int] | None, str]:
        for col in range(9):
            if col != columna and self.tablero_actual[fila][col] == valor:
                return (fila, col), "JUGADA NO ES VALIDA PORQUE EL ELEMENTO YA ESTA EN LA FILA."
        for fil in range(9):
            if fil != fila and self.tablero_actual[fil][columna] == valor:
                return (fil, columna), "JUGADA NO ES VALIDA PORQUE EL ELEMENTO YA ESTA EN LA COLUMNA."
        inicio_fila = (fila // 3) * 3
        inicio_columna = (columna // 3) * 3
        for fil in range(inicio_fila, inicio_fila + 3):
            for col in range(inicio_columna, inicio_columna + 3):
                if (fil, col) != (fila, columna) and self.tablero_actual[fil][col] == valor:
                    return (fil, col), "JUGADA NO ES VALIDA PORQUE EL ELEMENTO YA ESTA EN LA CUADRICULA."
        return None, ""

    def marcar_error(self, celdas: list[tuple[int, int]], mensaje: str) -> None:
        for celda in celdas:
            rect = self.celdas_canvas.get(celda)
            if rect:
                self.canvas.itemconfig(rect, fill="#f7b6b2")
        messagebox.showerror("Jugada no valida", mensaje)
        self.dibujar_tablero()

    def tablero_completo(self) -> bool:
        return all(self.tablero_actual[fila][columna] != 0 for fila in range(9) for columna in range(9))

    def finalizar_juego_completado(self) -> None:
        self.detener_reloj()
        tiempo = self.segundos_transcurridos
        if dict(self.configuracion.get("reloj", {})).get("tipo") == "timer":
            tiempo = self.timer_inicial - self.timer_restante
        if dict(self.configuracion.get("reloj", {})).get("tipo") != "sin reloj":
            self.registrar_bitacora(tiempo)
        if self.nivel.get() == "multinivel":
            self.avanzar_multinivel()
        else:
            messagebox.showinfo("Juego completado", "EXCELENTE! JUEGO COMPLETADO.")
            self.reiniciar_estado_juego(limpiar_tablero=True)

    def avanzar_multinivel(self) -> None:
        indice = NIVELES.index(self.nivel_juego_actual)
        siguiente = NIVELES[(indice + 1) % len(NIVELES)]
        messagebox.showinfo(
            "Juego completado",
            f"EXCELENTE! Completo el nivel {self.nivel_juego_actual}.\n"
            f"El siguiente nivel multinivel es: {siguiente}.",
        )
        self.nivel_multinivel_actual = siguiente
        self.reiniciar_estado_juego(limpiar_tablero=True)
        self.nivel.set("multinivel")
        self.configuracion["nivel"] = "multinivel"
        self.actualizar_etiqueta_nivel_real()
        self.estado.config(text=f"Multinivel listo. Presione INICIAR JUEGO para jugar nivel {siguiente}.")

    def registrar_bitacora(self, tiempo: int) -> None:
        nombre = self.jugador.get().strip()
        correo = self.correo_jugador.get().strip()
        self.bitacora = cargar_bosque_top()
        partida = Partida(nombre, correo, self.nivel_juego_actual, int(tiempo), self.fecha_hora_inicio, self.pistas_usadas)
        self.bitacora[self.nivel_juego_actual].insertar_nodo(partida)
        guardar_bosque_top(self.bitacora)

    def deshacer_jugada(self) -> None:
        if not self.juego_iniciado:
            messagebox.showwarning("Aviso", "NO SE HA INICIADO EL JUEGO.")
            return
        if not self.jugadas_realizadas:
            messagebox.showwarning("Aviso", "NO HAY JUGADAS PARA DESHACER.")
            return
        fila, columna, valor = self.jugadas_realizadas.pop()
        self.tablero_actual[fila][columna] = 0
        self.jugadas_eliminadas.append((fila, columna, valor))
        self.dibujar_tablero()

    def rehacer_jugada(self) -> None:
        if not self.juego_iniciado:
            messagebox.showwarning("Aviso", "NO SE HA INICIADO EL JUEGO.")
            return
        if not self.jugadas_eliminadas:
            messagebox.showwarning("Aviso", "NO HAY JUGADAS PARA REHACER.")
            return
        fila, columna, valor = self.jugadas_eliminadas.pop()
        conflicto, mensaje = self.buscar_conflicto(fila, columna, valor)
        if conflicto:
            self.marcar_error([conflicto, (fila, columna)], mensaje)
            return
        self.tablero_actual[fila][columna] = valor
        self.jugadas_realizadas.append((fila, columna, valor))
        self.dibujar_tablero()

    def borrar_juego(self) -> None:
        if not self.juego_iniciado:
            messagebox.showwarning("Aviso", "NO SE HA INICIADO EL JUEGO.")
            return
        if messagebox.askyesno("Borrar juego", "ESTA SEGURO DE BORRAR EL JUEGO?"):
            self.tablero_actual = deepcopy(self.tablero_inicial)
            self.jugadas_realizadas.clear()
            self.jugadas_eliminadas.clear()
            self.pistas_usadas = 0
            self.dibujar_tablero()

    def terminar_juego(self) -> None:
        if not self.juego_iniciado:
            messagebox.showwarning("Aviso", "NO SE HA INICIADO EL JUEGO.")
            return
        if messagebox.askyesno("Terminar juego", "ESTA SEGURO DE TERMINAR EL JUEGO?"):
            self.reiniciar_estado_juego(limpiar_tablero=True)

    def dar_pista(self) -> None:
        if not self.juego_iniciado:
            messagebox.showwarning("Aviso", "NO SE HA INICIADO EL JUEGO.")
            return
        vacias = [
            (fila, columna)
            for fila in range(9)
            for columna in range(9)
            if self.tablero_actual[fila][columna] == 0 and self.tablero_inicial[fila][columna] == 0
        ]
        if not vacias:
            messagebox.showinfo("Pista", "No hay celdas vacias para completar.")
            return
        fila, columna = self.celda_seleccionada if self.celda_seleccionada in vacias else random.choice(vacias)
        valor = self.solucion[fila][columna]
        self.tablero_actual[fila][columna] = valor
        self.jugadas_realizadas.append((fila, columna, valor))
        self.jugadas_eliminadas.clear()
        self.pistas_usadas += 1
        self.celda_seleccionada = (fila, columna)
        self.dibujar_tablero()
        self.estado.config(text=f"Pista aplicada en fila {fila + 1}, columna {columna + 1}.")
        if self.tablero_completo():
            self.finalizar_juego_completado()

    def reiniciar_estado_juego(self, limpiar_tablero: bool) -> None:
        self.detener_reloj()
        self.juego_iniciado = False
        self.juego_cargado_pendiente = False
        self.elemento_seleccionado = None
        self.celda_seleccionada = None
        self.jugadas_realizadas.clear()
        self.jugadas_eliminadas.clear()
        self.segundos_transcurridos = 0
        self.timer_restante = 0
        self.timer_inicial = 0
        self.pistas_usadas = 0
        self.fecha_hora_inicio = ""
        if limpiar_tablero:
            self.tablero_inicial = [[0] * 9 for _ in range(9)]
            self.tablero_actual = [[0] * 9 for _ in range(9)]
            self.solucion = [[0] * 9 for _ in range(9)]
        if self.boton_iniciar is not None:
            self.boton_iniciar.config(state="normal")
        self.combo_nivel.config(state="readonly")
        self.aplicar_configuracion_visual()
        self.dibujar_tablero()
        self.estado.config(text="Listo para jugar.")

    def guardar_juego(self) -> None:
        if not self.juego_iniciado:
            messagebox.showwarning("Aviso", "NO SE HA INICIADO EL JUEGO.")
            return
        nombre = self.validar_nombre()
        if not nombre:
            return
        clave = f"{nombre}|{self.nivel.get()}|{self.nivel_juego_actual}"
        datos = {
            "jugador": nombre,
            "correo": self.correo_jugador.get(),
            "nivel_configurado": self.nivel.get(),
            "nivel_juego_actual": self.nivel_juego_actual,
            "nivel_multinivel_actual": self.nivel_multinivel_actual,
            "tablero_inicial": self.tablero_inicial,
            "tablero_actual": self.tablero_actual,
            "solucion": self.solucion,
            "configuracion": self.configuracion,
            "segundos_transcurridos": self.segundos_transcurridos,
            "timer_restante": self.timer_restante,
            "timer_inicial": self.timer_inicial,
            "fecha_hora_inicio": self.fecha_hora_inicio,
            "pistas_usadas": self.pistas_usadas,
        }
        self.juegos_guardados = leer_json(ARCHIVO_JUEGO_ACTUAL, {})
        self.juegos_guardados[clave] = datos
        guardar_json(ARCHIVO_JUEGO_ACTUAL, self.juegos_guardados)
        messagebox.showinfo("Guardado", "Juego guardado correctamente.")

    def cargar_juego(self) -> None:
        if self.juego_iniciado:
            messagebox.showwarning("Aviso", "CARGAR JUEGO solo se usa cuando no hay un juego iniciado.")
            return
        nombre = self.validar_nombre()
        if not nombre:
            return
        self.juegos_guardados = leer_json(ARCHIVO_JUEGO_ACTUAL, {})
        claves = [
            clave for clave in self.juegos_guardados
            if clave.startswith(f"{nombre}|") and f"|{self.nivel.get()}|" in clave
        ]
        if not claves:
            messagebox.showerror("Error", "NO TIENE UN JUEGO GUARDADO CON ESTA CONFIGURACION.")
            return
        clave = claves[-1]
        datos = self.juegos_guardados.get(clave)
        if not isinstance(datos, dict):
            messagebox.showerror("Error", "El juego guardado no es valido.")
            return
        self.tablero_inicial = deepcopy(datos["tablero_inicial"])
        self.tablero_actual = deepcopy(datos["tablero_actual"])
        self.solucion = deepcopy(datos["solucion"])
        self.configuracion = normalizar_configuracion(datos.get("configuracion", self.configuracion))
        self.nivel.set(str(datos.get("nivel_configurado", self.nivel.get())))
        self.nivel_juego_actual = str(datos.get("nivel_juego_actual", "facil"))
        self.nivel_multinivel_actual = str(datos.get("nivel_multinivel_actual", self.nivel_juego_actual))
        self.segundos_transcurridos = int(datos.get("segundos_transcurridos", 0))
        self.timer_restante = int(datos.get("timer_restante", 0))
        self.timer_inicial = int(datos.get("timer_inicial", 0))
        self.fecha_hora_inicio = str(datos.get("fecha_hora_inicio", fecha_iso_basica()))
        self.pistas_usadas = int(datos.get("pistas_usadas", 0))
        self.juego_cargado_pendiente = True
        self.aplicar_configuracion_visual()
        self.dibujar_tablero()
        self.estado.config(text="Juego cargado. Presione INICIAR JUEGO para continuar.")

    def mostrar_top(self) -> None:
        estaba_activo = self.juego_iniciado
        if estaba_activo:
            self.detener_reloj()
        self.bitacora = cargar_bosque_top()
        lineas = self.construir_lineas_top()
        crear_pdf_simple(ARCHIVO_TOP, "TOP X SUDOKU V2", lineas)
        ventana = tk.Toplevel(self)
        ventana.title("Top X")
        ventana.geometry("720x520")
        texto = tk.Text(ventana, wrap="none")
        texto.pack(fill="both", expand=True, padx=10, pady=10)
        texto.insert("1.0", "\n".join(lineas) + f"\n\nPDF creado: {ARCHIVO_TOP}")
        texto.config(state="disabled")
        tk.Button(ventana, text="Abrir PDF", command=lambda: os.startfile(ARCHIVO_TOP)).pack(pady=(0, 10))

        def cerrar() -> None:
            ventana.destroy()
            if estaba_activo and self.juego_iniciado:
                self.iniciar_reloj()

        ventana.protocol("WM_DELETE_WINDOW", cerrar)

    def construir_lineas_top(self) -> list[str]:
        cantidad = int(self.configuracion.get("top x", 3))
        lineas = ["TOP X generado desde tres ABB independientes, uno por nivel."]
        for nivel in ("dificil", "intermedio", "facil"):
            lineas.append("")
            lineas.append(f"NIVEL {nivel.upper()}:  JUGADOR                 TIEMPO     JUGADO EL           PISTAS")
            partidas = self.bitacora[nivel].recorrer_arbol()
            if cantidad > 0:
                partidas = partidas[:cantidad]
            if not partidas:
                lineas.append("  No hay partidas registradas.")
            for indice, partida in enumerate(partidas, start=1):
                lineas.append(partida.get_partida(indice))
        return lineas

    def abrir_ayuda(self) -> None:
        if ARCHIVO_MANUAL.exists():
            os.startfile(ARCHIVO_MANUAL)
        else:
            messagebox.showerror(
                "Ayuda",
                f"No se encontro el manual de usuario.\n\n"
                f"Debe estar en la misma carpeta del programa con este nombre:\n"
                f"{ARCHIVO_MANUAL.name}",
            )

    def abrir_acerca_de(self) -> None:
        messagebox.showinfo(
            "Acerca de",
            "Nombre: Sudoku V2\nVersion: 2.0\nFecha: 28-06-2026\nAutor: Isaac Quesada Herrera 2026079797",
        )


if __name__ == "__main__":
    app = SudokuApp()
    if not getattr(app, "inicio_cancelado", False):
        app.mainloop()
