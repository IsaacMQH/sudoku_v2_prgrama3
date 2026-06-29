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
