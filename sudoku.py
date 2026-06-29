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