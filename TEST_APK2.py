import tkinter as tk
from tkinter import simpledialog, messagebox, filedialog, colorchooser, ttk
import serial
import serial.tools.list_ports
import threading
import time
import matplotlib.pyplot as plt
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg
from scipy.interpolate import make_interp_spline
import numpy as np
import datetime
from PIL import Image, ImageTk, ImageEnhance, ImageOps, ImageDraw, ImageFont
from reportlab.lib.pagesizes import letter, A4
from reportlab.pdfgen import canvas
from reportlab.lib.units import inch
from reportlab.lib import colors
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, Image as RLImage, PageBreak, Table, TableStyle
from reportlab.lib.styles import getSampleStyleSheet, ParagraphStyle
from reportlab.lib.enums import TA_CENTER, TA_LEFT
import random
from tkinter.scrolledtext import ScrolledText
import os

# Costanti di conversione
CM_TO_INCH = 0.393701
INCH_TO_FOOT = 1 / 12
CM_SQUARE_TO_FOOT_SQUARE = (CM_TO_INCH * INCH_TO_FOOT)**2

# Funzioni di conversione basate sulla nuova logica
def analog_to_velocity(analog_value):
    velocity_value = (analog_value / 1023.0) * 30.0
    return velocity_value

def calculate_cfm(velocity_mps, pipe_area_cm2):
    velocity_fpm = velocity_mps * 60 * 3.28084
    area_ft2 = pipe_area_cm2 * CM_SQUARE_TO_FOOT_SQUARE
    cfm = velocity_fpm * area_ft2
    return cfm

def analog_to_atmospheric_pressure(analog_value):
    """
    Converte il valore analogico del sensore di pressione in hPa.
    Assumiamo un range tipico di 950-1050 hPa per un sensore comune.
    """
    pressure = 950 + (analog_value / 1023.0) * 100
    return pressure
    
def analog_to_dynamic_pressure(analog_value):
    """
    Converte il valore analogico del sensore di pressione dinamica.
    Assumiamo un range tipico di 0-200 hPa per il flusso d'aria.
    """
    pressure = (analog_value / 1023.0) * 200.0
    return pressure

class DualAnalyzer(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Analisi CFM vs. Alzata Valvole")
        self.geometry("1400x700")

        self.arduino = None
        self.baud_rate = 9600
        self.readings = []
        self.temp_value = 0
        self.pressure_value = 0
        self.all_data_series = []
        self.total_readings = 0
        self.readings_count = 0
        
        # Variabili di input per l'alzata
        self.max_lift = 0.0
        self.num_divisions = 0
        self.valve_lift_increment = 0.0
        self.pipe_area = 0.0
        self.working_pressure = 0.0
        
        self.current_series_color = None
        self.max_cfm = 0
        self.best_cfm_series = []
        self.best_cfm = 0

        self.plot_visibility = {}
        self.checkboxes = {}
        self.logo_path = None
        self.logo_label = None
        self.custom_image_path = None
        self.gui_bg_color = '#F0F0F0'
        self.gui_fg_color = 'black'
        self.plot_bg_color = 'white'
        self.plot_fg_color = 'black'
        
        self.calibration_ranges = []
        self.calibration_steps = 0
        self.current_calibration_step = 0
        
        # Stato dell'aspirazione: False = spenta, True = accesa
        self.fan_on = False 
        self.fan_button = None 

        # Variabili per la finestra sinottica
        self.synoptic_window = None
        self.led_labels = {}
        self.is_synoptic_open = False
        
        # Mappatura delle porte di Arduino con le loro funzioni, ora con l'aggiunta del sensore di pressione atmosferica
        self.arduino_ports = {
            'out': {'D3': 'Relè Aspirazione', 'D9': 'Controllo Motori'},
            'in': {'D6': 'Pulsante di Avvio'},
            'analog': {'A0': 'Tensione Sensore Pressione', 'A1': 'Tensione Sensore Velocità', 'A2': 'Pressione Atmosferica'}
        }
        self.analog_labels = {} # Per le etichette che mostrano i valori di tensione
        self.analog_out_labels = {} # NUOVO: Per le uscite analogiche
        
        self.measurement_popup = None
        self.measurement_in_progress = False
        
        # Variabile per la modalità simulazione
        self.simulation_mode = False
        self.simulation_button = None
        
        # Nuovi parametri per i limiti del grafico
        self.y_min = 0.0
        self.y_max = 200.0
        
        # MODIFICA: Variabile per il colore della prossima serie di dati
        self.next_series_color = '#1f77b4' # Colore blu di default
        
        # Aumentiamo la dimensione del carattere predefinita per l'applicazione Tkinter
        self.option_add("*Font", "Helvetica 12")
        
        # Nuove variabili per la stabilizzazione
        self.pressure_stabilized = False
        self.stabilization_thread = None
        self.inverter_setpoint = 0
        
        # Variabile per il LED di stabilizzazione
        self.pressure_led = None

        self.create_widgets()
        self.create_menu()
        self.protocol("WM_DELETE_WINDOW", self.on_closing)
        
        # Avvia il thread per il monitoraggio continuo dei valori
        self.monitor_thread = threading.Thread(target=self.continuous_monitoring, daemon=True)
        self.monitor_thread.start()

    def continuous_monitoring(self):
        """
        Thread che si occupa di leggere continuamente i dati da Arduino (se connesso)
        per aggiornare le etichette in tempo reale.
        """
        while True:
            if self.arduino and self.arduino.is_open and not self.measurement_in_progress:
                try:
                    self.arduino.write(b'R')
                    time.sleep(0.1)
                    response = self.arduino.readline().decode('utf-8').strip()
                    if response:
                        self.update_live_readings(response)
                except Exception as e:
                    print(f"Errore nella lettura continua da Arduino: {e}")
            time.sleep(0.5)

    def update_live_readings(self, data_string):
        """
        Aggiorna le etichette dei valori in tempo reale sulla GUI principale.
        """
        try:
            state_map = {}
            for item in data_string.split(','):
                if ':' in item:
                    port, state = item.split(':')
                    state_map[port.strip()] = state.strip()
            
            # Aggiorna la pressione dinamica
            if 'A0' in state_map:
                analog_value = int(state_map['A0'])
                self.pressure_value = analog_to_dynamic_pressure(analog_value)
                self.pressure_label.config(text=f"Pressione: {self.pressure_value:.2f} hPa")

            # Aggiorna la temperatura
            if 'A1' in state_map:
                # Da verificare quale pin è la temperatura
                temp_value = float(state_map.get('A1', 0))
                self.temp_label.config(text=f"Temperatura: {temp_value:.2f} °C")

            # Aggiorna la pressione atmosferica
            if 'A2' in state_map:
                analog_value = int(state_map['A2'])
                self.atmospheric_pressure_label.config(text=f"Pressione Atmosferica: {analog_value:.2f} hPa")

            self.check_pressure_stabilization()
            
        except Exception as e:
            print(f"Errore nell'aggiornamento delle letture in tempo reale: {e}")

    def check_pressure_stabilization(self):
        """
        Controlla se la pressione dinamica è stabile e aggiorna il LED.
        """
        try:
            working_pressure = float(self.working_pressure_entry.get())
            tolerance = 2.0  # Tolleranza di +/- 2 hPa
            
            if (working_pressure - tolerance) <= self.pressure_value <= (working_pressure + tolerance):
                self.pressure_led.itemconfig(self.pressure_led.find_withtag("led"), fill="green")
            else:
                self.pressure_led.itemconfig(self.pressure_led.find_withtag("led"), fill="red")
        except (ValueError, tk.TclError):
            # Gestisce il caso in cui il valore di input non è valido
            self.pressure_led.itemconfig(self.pressure_led.find_withtag("led"), fill="gray")

    def center_window(self, win):
        """
        Centra una finestra sul display principale.
        """
        win.update_idletasks()
        width = win.winfo_width()
        height = win.winfo_height()
        x = (win.winfo_screenwidth() // 2) - (width // 2)
        y = (win.winfo_screenheight() // 2) - (height // 2)
        win.geometry(f'{width}x{height}+{x}+{y}')

    def toggle_simulation_mode(self):
        """Attiva o disattiva la modalità simulazione."""
        self.simulation_mode = not self.simulation_mode
        if self.simulation_mode:
            self.simulation_button.config(text="Modalità Simulazione ON", bg='green', fg='white')
            self.status_label.config(text="Stato: Modalità Simulazione ON", fg='orange')
            if self.arduino and self.arduino.is_open:
                self.arduino.close()
                self.arduino = None
            self.connect_button.config(text="Connetti", state=tk.DISABLED)
            self.fan_button.config(state=tk.DISABLED)
        else:
            self.simulation_button.config(text="Modalità Simulazione OFF", bg='SystemButtonFace', fg='black')
            self.status_label.config(text="Stato: Disconnesso", fg='red')
            self.connect_button.config(text="Connetti", state=tk.NORMAL)
            self.fan_button.config(state=tk.NORMAL)

    def toggle_fan(self):
        """Accende o spegne l'aspirazione inviando un comando all'Arduino e aggiorna il colore del pulsante."""
        if not self.arduino or not self.arduino.is_open:
            messagebox.showerror("Errore", "Connettersi prima all'Arduino per controllare l'aspirazione.")
            return

        try:
            if self.fan_on:
                self.arduino.write(b'F0')  # Invia 'F0' per spegnere l'aspirazione
                self.fan_on = False
                self.fan_button.config(bg='SystemButtonFace', fg='black') # Colore predefinito (grigio)
                messagebox.showinfo("Controllo Aspirazione", "Aspirazione spenta.")
            else:
                self.arduino.write(b'F1')  # Invia 'F1' per accendere l'aspirazione
                self.fan_on = True
                self.fan_button.config(bg='green', fg='white') # Colore verde quando accesa
                messagebox.showinfo("Controllo Aspirazione", "Aspirazione accesa.")
        except Exception as e:
            messagebox.showerror("Errore di Comunicazione", f"Impossibile inviare il comando ad Arduino: {e}")

    def create_synoptic_window(self):
        if self.is_synoptic_open:
            self.synoptic_window.lift()
            return
            
        self.synoptic_window = tk.Toplevel(self)
        self.synoptic_window.title("Quadro Sinottico Arduino")
        self.synoptic_window.geometry("600x400")
        self.synoptic_window.attributes("-topmost", True)  # Rende la finestra in primo piano
        self.center_window(self.synoptic_window)
        self.synoptic_window.protocol("WM_DELETE_WINDOW", self.on_synoptic_close)
        self.is_synoptic_open = True
        
        # Frame principale
        main_frame = tk.Frame(self.synoptic_window, padx=10, pady=10)
        main_frame.pack(fill=tk.BOTH, expand=True)
        
        # Creazione dei LED e delle etichette per le uscite e ingressi digitali
        y_offset = 10
        tk.Label(main_frame, text="Uscite e Ingressi Digitali", font=("Arial", 14, "bold")).pack(pady=5)
        
        for pin, func in self.arduino_ports['out'].items():
            frame = tk.Frame(main_frame)
            frame.pack(fill=tk.X, pady=2)
            
            # LED
            canvas = tk.Canvas(frame, width=20, height=20, highlightthickness=0)
            canvas.pack(side=tk.LEFT, padx=5)
            canvas.create_oval(5, 5, 15, 15, fill="gray", tags=f"led_{pin}")
            self.led_labels[pin] = canvas
            
            # Etichetta del pin e della funzione
            tk.Label(frame, text=f"PIN {pin}: {func}", anchor='w').pack(side=tk.LEFT, padx=5)

        for pin, func in self.arduino_ports['in'].items():
            frame = tk.Frame(main_frame)
            frame.pack(fill=tk.X, pady=2)
            
            # LED
            canvas = tk.Canvas(frame, width=20, height=20, highlightthickness=0)
            canvas.pack(side=tk.LEFT, padx=5)
            canvas.create_oval(5, 5, 15, 15, fill="gray", tags=f"led_{pin}")
            self.led_labels[pin] = canvas
            
            # Etichetta del pin e della funzione
            tk.Label(frame, text=f"PIN {pin}: {func}", anchor='w').pack(side=tk.LEFT, padx=5)

        # Etichette per gli ingressi analogici
        tk.Label(main_frame, text="Ingressi Analogici", font=("Arial", 14, "bold")).pack(pady=10)
        
        for pin, func in self.arduino_ports['analog'].items():
            frame = tk.Frame(main_frame)
            frame.pack(fill=tk.X, pady=2)
            
            tk.Label(frame, text=f"PIN {pin}: {func}", anchor='w').pack(side=tk.LEFT, padx=5)
            
            value_label = tk.Label(frame, text="N/A", width=10, anchor='w')
            value_label.pack(side=tk.LEFT, padx=5)
            self.analog_labels[pin] = value_label

        # Etichette per le uscite analogiche
        tk.Label(main_frame, text="Uscite Analogiche", font=("Arial", 14, "bold")).pack(pady=10)
        
        # Assumiamo che l'uscita PWM per il motore sia sul pin D9
        frame = tk.Frame(main_frame)
        frame.pack(fill=tk.X, pady=2)
        tk.Label(frame, text=f"PIN D9: Controllo Motori", anchor='w').pack(side=tk.LEFT, padx=5)
        
        value_label = tk.Label(frame, text="N/A", width=10, anchor='w')
        value_label.pack(side=tk.LEFT, padx=5)
        self.analog_out_labels['D9'] = value_label
            
        self.update_synoptic_status()

    def update_synoptic_status(self):
        if not self.is_synoptic_open or not self.arduino or not self.arduino.is_open:
            if self.is_synoptic_open:
                self.synoptic_window.after(1000, self.update_synoptic_status)
            return

        try:
            self.arduino.write(b'R')
            time.sleep(0.1)
            response = self.arduino.readline().decode('utf-8').strip()
            
            if response:
                port_states = response.split(',')
                state_map = {}
                for item in port_states:
                    if ':' in item:
                        port, state = item.split(':')
                        state_map[port.strip()] = state.strip()
                
                # Aggiorna gli ingressi e le uscite digitali
                for pin, canvas in self.led_labels.items():
                    state = state_map.get(pin)
                    if state is None:
                        canvas.itemconfig(f"led_{pin}", fill="red")
                    elif state == '1':
                        canvas.itemconfig(f"led_{pin}", fill="green")
                    elif state == '0':
                        canvas.itemconfig(f"led_{pin}", fill="gray")

                # Aggiorna gli ingressi analogici nel quadro sinottico
                for pin, label in self.analog_labels.items():
                    state = state_map.get(pin)
                    if state is None:
                        label.config(text="Errore")
                    else:
                        analog_value = int(state)
                        if pin == 'A2':
                            pressure_hpa = analog_to_atmospheric_pressure(analog_value)
                            label.config(text=f"{pressure_hpa:.2f} hPa")
                        else:
                            voltage = (analog_value / 1023.0) * 5.0
                            label.config(text=f"{voltage:.2f} V")
                
                # Aggiorna le uscite analogiche nel quadro sinottico
                for pin, label in self.analog_out_labels.items():
                    label.config(text=str(self.inverter_setpoint))

        except Exception as e:
            print(f"Errore nella lettura da Arduino: {e}")
            if self.is_synoptic_open:
                for canvas in self.led_labels.values():
                    canvas.itemconfig(f"led_{pin}", fill="red")
                for label in self.analog_labels.values():
                    label.config(text="Errore")
                for label in self.analog_out_labels.values():
                    label.config(text="Errore")

        self.synoptic_window.after(500, self.update_synoptic_status)

    def on_synoptic_close(self):
        self.is_synoptic_open = False
        self.synoptic_window.destroy()

    def create_widgets(self):
        self.config(bg=self.gui_bg_color)
        
        main_frame = tk.Frame(self, bg=self.gui_bg_color)
        main_frame.pack(fill=tk.BOTH, expand=True)

        # Left panel for real-time readings and controls
        readings_frame = tk.Frame(main_frame, bg=self.gui_bg_color, padx=10, pady=10)
        readings_frame.pack(side=tk.LEFT, fill=tk.Y)
        
        tk.Label(readings_frame, text="Letture in Tempo Reale", font=("Helvetica", 16, "bold"), fg=self.gui_fg_color, bg=self.gui_bg_color).pack(pady=10)
        
        self.status_label = tk.Label(readings_frame, text="Stato: Disconnesso", font=("Arial", 14), bg=self.gui_bg_color, fg=self.gui_fg_color)
        self.status_label.pack(pady=10)
        
        self.max_cfm_label = tk.Label(readings_frame, text="CFM Max: N/A", font=("Arial", 18, "bold"), fg="blue", bg=self.gui_bg_color)
        self.max_cfm_label.pack(pady=15)
        
        self.temp_label = tk.Label(readings_frame, text="Temperatura: N/A °C", font=("Arial", 16, "bold"), fg="purple", bg=self.gui_bg_color)
        self.temp_label.pack(pady=15)
        
        # Frame per la pressione dinamica e il suo LED
        pressure_frame = tk.Frame(readings_frame, bg=self.gui_bg_color)
        pressure_frame.pack(pady=15)
        
        self.pressure_label = tk.Label(pressure_frame, text="Pressione: N/A hPa", font=("Arial", 16, "bold"), fg="green", bg=self.gui_bg_color)
        self.pressure_label.pack(side=tk.LEFT)
        
        self.pressure_led = tk.Canvas(pressure_frame, width=20, height=20, highlightthickness=0, bg=self.gui_bg_color)
        self.pressure_led.pack(side=tk.LEFT, padx=5)
        self.pressure_led.create_oval(5, 5, 15, 15, fill="red", tags="led")
        
        self.atmospheric_pressure_label = tk.Label(readings_frame, text="Pressione Atmosferica: N/A hPa", font=("Arial", 16, "bold"), fg="darkblue", bg=self.gui_bg_color)
        self.atmospheric_pressure_label.pack(pady=15)
        
        # visibility_frame spostato qui
        self.visibility_frame = tk.Frame(readings_frame, bg=self.gui_bg_color)
        self.visibility_frame.pack(pady=10)
        tk.Label(self.visibility_frame, text="Nascondi/Mostra Curve", font=("Arial", 12, "bold"), bg=self.gui_bg_color, fg=self.gui_fg_color).pack(pady=5)

        self.remove_button = tk.Button(self.visibility_frame, text="Rimuovi Curve Selezionate", command=self.remove_selected_series, font=("Arial", 12))
        self.remove_button.pack(pady=5, fill=tk.X)

        # Right panel for user inputs and controls
        control_frame = tk.Frame(main_frame, bg=self.gui_bg_color, padx=10, pady=10)
        control_frame.pack(side=tk.RIGHT, fill=tk.Y)
        
        tk.Label(control_frame, text="Pannello di Controllo", font=("Helvetica", 16, "bold"), fg=self.gui_fg_color, bg=self.gui_bg_color).pack(pady=10)

        # Pulsante di simulazione
        self.simulation_button = tk.Button(control_frame, text="Modalità Simulazione OFF", command=self.toggle_simulation_mode, font=("Arial", 12, "bold"))
        self.simulation_button.pack(pady=10, padx=10, fill=tk.X)

        # Pannello di connessione
        connection_frame = tk.Frame(control_frame, bg=self.gui_bg_color, bd=2, relief=tk.GROOVE)
        connection_frame.pack(pady=10, padx=10, fill=tk.X)
        
        tk.Label(connection_frame, text="Pannello Connessione Arduino", font=("Helvetica", 12, "bold"), bg=self.gui_bg_color, fg=self.gui_fg_color).pack(pady=5)
        
        port_frame = tk.Frame(connection_frame, bg=self.gui_bg_color)
        port_frame.pack(fill=tk.X, pady=5)
        tk.Label(port_frame, text="Porta Seriale:", bg=self.gui_bg_color, fg=self.gui_fg_color, font=("Arial", 12)).pack(side=tk.LEFT, padx=5)
        
        self.port_combobox = ttk.Combobox(port_frame, state="readonly", font=("Arial", 12))
        self.port_combobox.pack(side=tk.RIGHT, expand=True, fill=tk.X, padx=5)
        self.update_port_list()
        
        baud_frame = tk.Frame(connection_frame, bg=self.gui_bg_color)
        baud_frame.pack(fill=tk.X, pady=5)
        tk.Label(baud_frame, text="Baud Rate:", bg=self.gui_bg_color, fg=self.gui_fg_color, font=("Arial", 12)).pack(side=tk.LEFT, padx=5)
        self.baud_entry = tk.Entry(baud_frame, width=10, font=("Arial", 12))
        self.baud_entry.insert(0, "9600")
        self.baud_entry.pack(side=tk.RIGHT, padx=5)
        
        self.connect_button = tk.Button(connection_frame, text="Connetti", command=self.toggle_connection, font=("Arial", 12, "bold"))
        self.connect_button.pack(pady=5)
        
        # Nuovo frame per i pulsanti, per raggrupparli e gestirne la spaziatura
        button_frame = tk.Frame(control_frame, bg=self.gui_bg_color)
        button_frame.pack(pady=10)

        # Pulsante per il controllo dell'aspirazione (spostato qui)
        self.fan_button = tk.Button(button_frame, text="Accensione Aspirazione", command=self.toggle_fan, 
                                     font=("Arial", 12, "bold"), width=20, height=2,
                                     relief=tk.RAISED, bd=3, bg='SystemButtonFace', fg='black')
        self.fan_button.pack(pady=5) # Spaziatura uniforme di 5px
        
        # MODIFICA: Aggiunto selettore colore grafici
        color_frame = tk.Frame(button_frame, bg=self.gui_bg_color)
        color_frame.pack(pady=5)
        tk.Label(color_frame, text="Colore Grafico:", bg=self.gui_bg_color, fg=self.gui_fg_color, font=("Arial", 12)).pack(side=tk.LEFT, padx=5)
        
        self.color_display = tk.Canvas(color_frame, width=20, height=20, bg=self.next_series_color, relief=tk.SUNKEN, bd=1)
        self.color_display.pack(side=tk.LEFT, padx=5)

        self.color_button = tk.Button(color_frame, text="Scegli", command=self.select_series_color, font=("Arial", 12))
        self.color_button.pack(side=tk.LEFT, padx=5)

        self.start_button = tk.Button(button_frame, text="Avvia Misurazione", command=self.start_measurement, width=20, font=("Arial", 12, "bold"))
        self.start_button.pack(pady=5)
        
        self.print_button = tk.Button(button_frame, text="Stampa Report", command=self.print_report, width=20, font=("Arial", 12, "bold"))
        self.print_button.pack(pady=5)
        
        self.synoptic_button = tk.Button(button_frame, text="Sinottico", command=self.create_synoptic_window, width=20, font=("Arial", 12, "bold"))
        self.synoptic_button.pack(pady=5)
        
        self.clear_button = tk.Button(button_frame, text="Pulisci Grafico", command=self.clear_plot_and_data, width=20, font=("Arial", 12, "bold"))
        self.clear_button.pack(pady=5)

        self.advanced_settings_button = tk.Button(button_frame, text="Impostazioni Avanzate", command=self.open_advanced_settings, width=20, font=("Arial", 12, "bold"))
        self.advanced_settings_button.pack(pady=5)

        input_frame = tk.Frame(control_frame, bg=self.gui_bg_color)
        input_frame.pack(pady=10)

        tk.Label(input_frame, text="Alzata Massima (mm):", bg=self.gui_bg_color, fg=self.gui_fg_color, font=("Arial", 12)).grid(row=0, column=0, sticky=tk.W, padx=5, pady=5)
        self.max_lift_entry = tk.Entry(input_frame, width=8, font=("Arial", 12))
        self.max_lift_entry.grid(row=0, column=1, padx=5, pady=5)
        self.max_lift_entry.insert(0, "15.0")
        self.max_lift_entry.bind('<KeyRelease>', self.update_plot)

        tk.Label(input_frame, text="Numero Divisioni:", bg=self.gui_bg_color, fg=self.gui_fg_color, font=("Arial", 12)).grid(row=1, column=0, sticky=tk.W, padx=5, pady=5)
        self.num_divisions_entry = tk.Entry(input_frame, width=8, font=("Arial", 12))
        self.num_divisions_entry.grid(row=1, column=1, padx=5, pady=5)
        self.num_divisions_entry.insert(0, "10")
        self.num_divisions_entry.bind('<KeyRelease>', self.update_plot)
        
        tk.Label(input_frame, text="Sezione Tubo (cm²):", bg=self.gui_bg_color, fg=self.gui_fg_color, font=("Arial", 12)).grid(row=2, column=0, sticky=tk.W, padx=5, pady=5)
        self.pipe_area_entry = tk.Entry(input_frame, width=8, font=("Arial", 12))
        self.pipe_area_entry.grid(row=2, column=1, padx=5, pady=5)
        self.pipe_area_entry.insert(0, "10.0")

        tk.Label(input_frame, text="Pressione di Lavoro (hPa):", bg=self.gui_bg_color, fg=self.gui_fg_color, font=("Arial", 12)).grid(row=3, column=0, sticky=tk.W, padx=5, pady=5)
        self.working_pressure_entry = tk.Entry(input_frame, width=8, font=("Arial", 12))
        self.working_pressure_entry.grid(row=3, column=1, padx=5, pady=5)
        self.working_pressure_entry.insert(0, "100.0")
        
        # SPOSTAMENTO DEL LOGO
        # Il frame del logo e del nome azienda viene spostato qui, in basso a destra del pannello di controllo
        self.logo_frame = tk.Frame(control_frame, bg=self.gui_bg_color)
        self.logo_frame.pack(side=tk.BOTTOM, anchor='se', padx=5, pady=5)

        self.logo_label = tk.Label(self.logo_frame, text="Alessandro Bianco Engeniring", font=("Helvetica", 14, "bold"), fg=self.gui_fg_color, bg=self.gui_bg_color)
        self.logo_label.pack(side=tk.TOP, anchor='se')

        # MODIFICA: Rimossa la visualizzazione dell'immagine personalizzata dalla GUI principale
        # self.custom_image_display_frame = tk.Frame(control_frame, bg=self.gui_bg_color, bd=2, relief=tk.SUNKEN)
        # self.custom_image_display_frame.pack(side=tk.BOTTOM, anchor='se', padx=5, pady=5)
        # self.custom_image_label = tk.Label(self.custom_image_display_frame, bg=self.gui_bg_color)
        # self.custom_image_label.pack()

        # Graph frame in the center
        graph_frame = tk.Frame(main_frame, bg=self.gui_bg_color, padx=10, pady=10, bd=2, relief=tk.GROOVE) # Aggiungo un rilievo per la cornice
        graph_frame.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        
        self.fig1, self.ax1 = plt.subplots(figsize=(12, 6))
        
        # Imposto il bordo del grafico per una cornice
        self.fig1.patch.set_edgecolor('black')
        self.fig1.patch.set_linewidth(2)
        
        self.canvas1 = FigureCanvasTkAgg(self.fig1, master=graph_frame)
        self.canvas_widget1 = self.canvas1.get_tk_widget()
        self.canvas_widget1.pack(fill=tk.BOTH, expand=True, padx=5, pady=5)
        self.setup_plot(self.ax1, "Analisi CFM vs. Alzata Valvole", "Alzata Valvole (mm)", "Portata (CFM)")
        
    def create_menu(self):
        menubar = tk.Menu(self)
        self.config(menu=menubar)

        options_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="Opzioni", menu=options_menu)
        options_menu.add_command(label="Seleziona Logo", command=self.select_logo)
        
        settings_menu = tk.Menu(options_menu, tearoff=0)
        options_menu.add_cascade(label="Impostazioni", menu=settings_menu)
        settings_menu.add_command(label="Imposta Tema GUI", command=self.set_gui_theme)
        settings_menu.add_command(label="Imposta Grafici", command=self.set_plot_colors)
        settings_menu.add_command(label="Calibra Sensore", command=self.start_calibration_procedure)

        # Aggiunta del nuovo menu "Manuale Utente"
        menubar.add_command(label="Manuale Utente", command=self.open_manual)
        
    def open_manual(self):
        manual_window = tk.Toplevel(self)
        manual_window.title("Manuale Utente")
        manual_window.geometry("800x600")
        manual_window.attributes("-topmost", True)  # Rende la finestra in primo piano
        self.center_window(manual_window)
        
        # Uso di ScrolledText per un'area di testo con scorrimento
        text_widget = ScrolledText(manual_window, wrap=tk.WORD, font=("Arial", 11), padx=10, pady=10)
        text_widget.pack(expand=True, fill=tk.BOTH)
        
        manual_content = """
        Manuale Utente
        Benvenuto nel manuale d'uso dell'applicazione per l'analisi CFM vs. Alzata Valvole.

        Questo manuale ti guiderà attraverso le diverse sezioni e funzionalità del software, spiegando lo scopo di ogni componente e la sua logica di funzionamento.

        ---

        1. Pannello delle Letture in Tempo Reale
        Questa sezione, situata nella parte sinistra dell'interfaccia, mostra i dati acquisiti in tempo reale dai sensori.
        - Stato: Indica lo stato attuale della connessione con l'Arduino (Connesso, Disconnesso o in Modalità Simulazione).
        - CFM Max: Mostra il valore di CFM (cubic feet per minute) massimo registrato durante la misurazione in corso.
        - Temperatura: Visualizza la temperatura attuale rilevata dal sensore.
        - Pressione: Mostra la pressione dinamica in hPa (hectopascal), con un LED di stato che indica se il valore è stabile rispetto alla pressione di lavoro impostata (verde = stabile, rosso = instabile).
        - Pressione Atmosferica: Indica la pressione atmosferica ambientale.
        - Nascondi/Mostra Curve: Permette di visualizzare o nascondere le diverse curve di misurazione sul grafico. Utile per confrontare o isolare specifiche serie di dati.
        - Rimuovi Curve Selezionate: Rimuove definitivamente le serie di dati deselezionate dalle checkbox.

        ---

        2. Pannello di Controllo
        Questa sezione, situata a destra, è il centro di controllo per le misurazioni e le impostazioni.

        - Modalità Simulazione: Attiva o disattiva la modalità di simulazione. Quando è attiva, l'applicazione genera dati fittizi, permettendo di testare il software senza una connessione fisica ad Arduino.
        - Pannello Connessione Arduino:
            - Porta Seriale: Un menu a tendina che elenca le porte seriali disponibili. Seleziona quella a cui è collegato l'Arduino.
            - Baud Rate: La velocità di comunicazione. Il valore predefinito è 9600.
            - Connetti: Stabilisce o interrompe la connessione con l'Arduino selezionato.
        - Accensione Aspirazione: Accende o spegne l'aspiratore/motore. Il pulsante diventa verde quando l'aspirazione è attiva.
        - Scegli Colore Grafico: Permette di selezionare il colore della prossima curva che verrà tracciata.
        - Avvia Misurazione: Avvia la procedura di misurazione guidata. Un pop-up ti chiederà di regolare l'alzata della valvola e catturare la misura.
        - Stampa Report: Genera un report PDF con il grafico e i dati delle misurazioni.
        - Sinottico: Apre un quadro sinottico che mostra lo stato in tempo reale dei pin digitali e analogici di Arduino. Utile per il debug e il monitoraggio.
        - Pulisci Grafico: Cancella tutte le curve di misurazione dal grafico e dai dati salvati.
        - Impostazioni Avanzate: Apre una nuova finestra per regolare i limiti dell'asse Y del grafico e gestire l'immagine personalizzata per il report.
        - Campi di Input:
            - Alzata Massima (mm): L'alzata massima della valvola da raggiungere.
            - Numero Divisioni: Il numero di step in cui verrà divisa l'alzata massima per le misurazioni.
            - Sezione Tubo (cm²): L'area della sezione del tubo, necessaria per il calcolo del CFM.
            - Pressione di Lavoro (hPa): Il valore di pressione desiderato. Il LED di pressione diventerà verde quando il valore in tempo reale si avvicina a questo setpoint.

        ---

        3. Area del Grafico
        La sezione centrale dell'applicazione è dedicata alla visualizzazione del grafico.
        - Il grafico mostra la relazione tra l'Alzata Valvole (asse X) e la Portata in CFM (asse Y).
        - Le curve delle diverse misurazioni sono visualizzate con colori differenti per una facile distinzione.
        - Ogni punto sul grafico rappresenta una singola misurazione catturata. La linea continua è un'interpolazione che unisce i punti per creare una curva più fluida.
        """
        text_widget.insert(tk.END, manual_content)
        text_widget.config(state=tk.DISABLED) # Rende il testo non modificabile
        
    def open_advanced_settings(self):
        settings_window = tk.Toplevel(self)
        settings_window.title("Impostazioni Avanzate")
        settings_window.geometry("400x300")
        settings_window.attributes("-topmost", True)  # Rende la finestra in primo piano
        self.center_window(settings_window)

        settings_frame = tk.Frame(settings_window, padx=10, pady=10)
        settings_frame.pack(fill=tk.BOTH, expand=True)

        # Sezione per i limiti dell'asse Y
        y_limits_frame = tk.LabelFrame(settings_frame, text="Limiti Asse Y (Portata CFM)", padx=10, pady=10)
        y_limits_frame.pack(fill=tk.X, pady=10)

        tk.Label(y_limits_frame, text="Valore Minimo:").grid(row=0, column=0, sticky=tk.W, padx=5, pady=5)
        self.y_min_entry = tk.Entry(y_limits_frame, width=10)
        self.y_min_entry.insert(0, str(self.y_min))
        self.y_min_entry.grid(row=0, column=1, padx=5, pady=5)

        tk.Label(y_limits_frame, text="Valore Massimo:").grid(row=1, column=0, sticky=tk.W, padx=5, pady=5)
        self.y_max_entry = tk.Entry(y_limits_frame, width=10)
        self.y_max_entry.insert(0, str(self.y_max))
        self.y_max_entry.grid(row=1, column=1, padx=5, pady=5)

        # Pulsante per applicare i limiti
        apply_y_limits_button = tk.Button(y_limits_frame, text="Applica", command=self.apply_y_limits)
        apply_y_limits_button.grid(row=2, columnspan=2, pady=10)
        
        # Sezione per l'immagine personalizzata
        image_frame = tk.LabelFrame(settings_frame, text="Immagine Report PDF", padx=10, pady=10)
        image_frame.pack(fill=tk.X, pady=10)

        tk.Label(image_frame, text="Immagine da inserire nel report:").pack(pady=5)
        self.image_path_label = tk.Label(image_frame, text="Nessuna immagine selezionata")
        self.image_path_label.pack(pady=5)
        
        # MODIFICA: Aggiunto un label per la preview dell'immagine
        self.custom_image_label = tk.Label(image_frame, bg=self.gui_bg_color)
        self.custom_image_label.pack(pady=5)

        select_image_button = tk.Button(image_frame, text="Seleziona Immagine", command=self.select_custom_image)
        select_image_button.pack(pady=5)
        
        # Mostra l'immagine se già selezionata
        if self.custom_image_path:
            self.image_path_label.config(text=os.path.basename(self.custom_image_path))
            self.load_custom_image_preview()

    def load_custom_image_preview(self):
        """Carica l'immagine personalizzata per la preview."""
        try:
            pil_image = Image.open(self.custom_image_path)
            pil_image.thumbnail((150, 150), Image.Resampling.LANCZOS)
            self.custom_image_tk = ImageTk.PhotoImage(pil_image)
            self.custom_image_label.config(image=self.custom_image_tk)
        except Exception as e:
            messagebox.showerror("Errore", f"Impossibile caricare l'immagine: {e}")
            self.custom_image_path = None
            self.custom_image_label.config(image='')
            self.image_path_label.config(text="Nessuna immagine selezionata")

    def apply_y_limits(self):
        try:
            self.y_min = float(self.y_min_entry.get())
            self.y_max = float(self.y_max_entry.get())
            self.ax1.set_ylim(self.y_min, self.y_max)
            self.canvas1.draw()
            messagebox.showinfo("Successo", "Limiti dell'asse Y applicati correttamente.")
        except ValueError:
            messagebox.showerror("Errore di input", "Inserisci valori numerici validi per i limiti dell'asse Y.")

    def select_custom_image(self):
        file_path = filedialog.askopenfilename(filetypes=[("Image files", "*.png;*.jpg;*.jpeg;*.gif")])
        if file_path:
            self.custom_image_path = file_path
            self.image_path_label.config(text=os.path.basename(file_path))
            # Carica e ridimensiona l'immagine per la preview
            self.load_custom_image_preview()

    def update_port_list(self):
        ports = serial.tools.list_ports.comports()
        port_names = [port.device for port in ports]
        self.port_combobox['values'] = port_names
        if port_names:
            self.port_combobox.current(0)
    
    def toggle_connection(self):
        if self.arduino and self.arduino.is_open:
            self.arduino.close()
            self.arduino = None
            self.status_label.config(text="Stato: Disconnesso", fg='red')
            self.connect_button.config(text="Connetti")
            messagebox.showinfo("Disconnesso", "Connessione Arduino chiusa.")
        else:
            selected_port = self.port_combobox.get()
            try:
                self.baud_rate = int(self.baud_entry.get())
                self.arduino = serial.Serial(selected_port, self.baud_rate, timeout=1)
                time.sleep(2) # Attesa per l'inizializzazione di Arduino
                self.status_label.config(text=f"Stato: Connesso a {selected_port}", fg='green')
                self.connect_button.config(text="Disconnetti")
                messagebox.showinfo("Connesso", f"Connessione stabilita con {selected_port}.")
            except Exception as e:
                messagebox.showerror("Errore di Connessione", f"Impossibile connettersi ad Arduino.\nErrore: {e}")
                self.arduino = None

    def start_calibration_procedure(self):
        if self.simulation_mode:
            messagebox.showwarning("Avviso", "La calibrazione non è supportata in modalità simulazione.")
            return

        if not self.arduino or not self.arduino.is_open:
            messagebox.showerror("Errore", "Connettersi prima all'Arduino per la calibrazione.")
            return

        response = simpledialog.askstring("Calibrazione Sensore", "Inserisci il valore CFM reale per il primo punto di calibrazione:")
        if response:
            try:
                cfm_value = float(response)
                self.read_calibration_point(cfm_value)
                messagebox.showinfo("Calibrazione", "Punto di calibrazione acquisito. Ripetere per altri punti.")
            except ValueError:
                messagebox.showerror("Errore", "Valore non valido. Inserisci un numero.")

    def read_calibration_point(self, real_cfm):
        try:
            self.arduino.write(b'R')
            time.sleep(0.5)
            data_string = self.arduino.readline().decode('utf-8').strip()
            if data_string:
                state_map = {item.split(':')[0].strip(): int(item.split(':')[1].strip()) for item in data_string.split(',')}
                analog_value = state_map.get('A1') # Sensore di velocità
                
                # In questo esempio, salviamo solo una coppia di valori
                # In una calibrazione reale, si userebbe un array per la curva
                print(f"Punto di calibrazione: Valore Analogico={analog_value}, Valore CFM Reale={real_cfm}")
            else:
                messagebox.showwarning("Attenzione", "Nessun dato ricevuto da Arduino. Assicurati che i sensori siano connessi.")
        except Exception as e:
            messagebox.showerror("Errore", f"Errore durante la lettura del punto di calibrazione: {e}")
            
    # MODIFICA: Aggiunta funzione per selezionare il colore della prossima serie
    def select_series_color(self):
        color_code = colorchooser.askcolor(title="Scegli il colore della nuova curva")
        if color_code:
            self.next_series_color = color_code[1]
            self.color_display.config(bg=self.next_series_color)

    def start_measurement(self):
        try:
            self.max_lift = float(self.max_lift_entry.get())
            self.num_divisions = int(self.num_divisions_entry.get())
            self.pipe_area = float(self.pipe_area_entry.get())
            self.working_pressure = float(self.working_pressure_entry.get())
            if self.num_divisions <= 0:
                raise ValueError("Il numero di divisioni deve essere maggiore di 0.")
            self.valve_lift_increment = self.max_lift / self.num_divisions
        except (ValueError, tk.TclError) as e:
            messagebox.showerror("Errore di Input", f"Controlla i valori inseriti. Errore: {e}")
            return
        
        self.readings = []
        self.total_readings = self.num_divisions + 1
        self.readings_count = 0
        self.measurement_in_progress = True
        
        # MODIFICA: Utilizza il colore selezionato dall'utente
        self.current_series_color = self.next_series_color

        self.measurement_popup = tk.Toplevel(self)
        self.measurement_popup.title("Misurazione in Corso")
        self.measurement_popup.geometry("400x200")
        self.measurement_popup.attributes("-topmost", True)  # Rende la finestra in primo piano
        self.center_window(self.measurement_popup)

        tk.Label(self.measurement_popup, text="Preparazione alla misurazione...", font=("Arial", 14, "bold")).pack(pady=20)
        self.measurement_status_label = tk.Label(self.measurement_popup, text="", font=("Arial", 12))
        self.measurement_status_label.pack(pady=10)

        self.current_step_label = tk.Label(self.measurement_popup, text="", font=("Arial", 12, "bold"))
        self.current_step_label.pack(pady=5)
        
        # Pulsante per catturare la lettura
        self.capture_button = tk.Button(self.measurement_popup, text="Cattura Misura", command=self.capture_reading, state=tk.DISABLED, font=("Arial", 12))
        self.capture_button.pack(pady=10)
        
        # Start the measurement process in a new thread to keep the GUI responsive
        self.measurement_thread = threading.Thread(target=self.run_measurement_sequence, daemon=True)
        self.measurement_thread.start()

    def run_measurement_sequence(self):
        """
        Sequence to guide the user through the measurement process.
        """
        for i in range(self.total_readings):
            lift = i * self.valve_lift_increment
            self.measurement_status_label.config(text=f"Alzata attuale: {lift:.2f} mm")
            self.current_step_label.config(text=f"Passo {i+1} di {self.total_readings}")
            
            # Attiva il pulsante per la cattura
            self.capture_button.config(state=tk.NORMAL)
            
            # Wait for user to click the button
            self.button_clicked_event = threading.Event()
            self.button_clicked_event.wait()
            
            # Disattiva il pulsante dopo la cattura
            self.capture_button.config(state=tk.DISABLED)

        self.measurement_in_progress = False
        self.measurement_popup.destroy()
        
        # Add the completed series to the main data list
        self.all_data_series.append({
            'label': f"Misurazione {len(self.all_data_series) + 1}",
            'data': self.readings,
            'color': self.current_series_color,
            'visible': True
        })
        self.update_plot()
        self.update_visibility_checkboxes()
        messagebox.showinfo("Misurazione Completata", "La misurazione è stata completata con successo.")
        
    def capture_reading(self):
        """
        Capture a single reading from the Arduino.
        """
        current_lift = self.readings_count * self.valve_lift_increment
        
        # Simulation Mode
        if self.simulation_mode:
            cfm_value = random.uniform(50, 150)
            self.readings.append({'lift': current_lift, 'cfm': cfm_value})
            self.readings_count += 1
            if cfm_value > self.max_cfm:
                self.max_cfm = cfm_value
                self.max_cfm_label.config(text=f"CFM Max: {self.max_cfm:.2f}")
            self.button_clicked_event.set()
            return
            
        # Real Mode
        if not self.arduino or not self.arduino.is_open:
            messagebox.showerror("Errore", "Connessione Arduino non attiva.")
            self.measurement_in_progress = False
            if self.measurement_popup:
                self.measurement_popup.destroy()
            return

        try:
            self.arduino.write(b'R')
            time.sleep(0.5)
            data_string = self.arduino.readline().decode('utf-8').strip()
            if data_string:
                state_map = {item.split(':')[0].strip(): int(item.split(':')[1].strip()) for item in data_string.split(',')}
                analog_value = state_map.get('A1') # Sensore di velocità
                if analog_value is not None:
                    velocity_mps = analog_to_velocity(analog_value)
                    cfm_value = calculate_cfm(velocity_mps, self.pipe_area)
                    self.readings.append({'lift': current_lift, 'cfm': cfm_value})
                    self.readings_count += 1
                    if cfm_value > self.max_cfm:
                        self.max_cfm = cfm_value
                        self.max_cfm_label.config(text=f"CFM Max: {self.max_cfm:.2f}")
                else:
                    messagebox.showwarning("Attenzione", "Dato di velocità non ricevuto da Arduino.")
            else:
                messagebox.showwarning("Attenzione", "Nessun dato ricevuto da Arduino.")
        except Exception as e:
            messagebox.showerror("Errore", f"Errore durante la lettura da Arduino: {e}")
        finally:
            self.button_clicked_event.set() # Sblocca il thread della misurazione

    def update_plot(self, event=None):
        self.ax1.clear()
        
        # MODIFICA: Aggiornamento dinamico della griglia
        try:
            max_lift = float(self.max_lift_entry.get())
            num_divisions = int(self.num_divisions_entry.get())
            
            if num_divisions > 0:
                # Imposta i limiti dell'asse X
                self.ax1.set_xlim(0, max_lift)
                
                # Genera i "ticks" per la griglia dinamica
                x_ticks = np.arange(0, max_lift + (max_lift / num_divisions), max_lift / num_divisions)
                self.ax1.set_xticks(x_ticks)
                
                # Attiva la griglia solo per i ticks principali
                self.ax1.grid(which='major', axis='x', linestyle='--', color='gray', alpha=0.7)
            
        except (ValueError, tk.TclError):
            # Se i valori non sono validi, imposta un layout di base
            self.ax1.set_xlim(0, 20)
            self.ax1.set_xticks(np.arange(0, 21, 2))
        
        self.setup_plot(self.ax1, "Analisi CFM vs. Alzata Valvole", "Alzata Valvole (mm)", "Portata (CFM)")
        
        if not self.all_data_series:
            self.canvas1.draw()
            return
            
        max_cfm_overall = 0
        
        for series in self.all_data_series:
            if series['visible']:
                x_data = [item['lift'] for item in series['data']]
                y_data = [item['cfm'] for item in series['data']]
                label = series['label']
                color = series['color']
                
                if x_data and y_data:
                    # Smoothing con spline cubica
                    x_smooth = np.linspace(min(x_data), max(x_data), 300)
                    try:
                        spline = make_interp_spline(x_data, y_data, k=3)
                        y_smooth = spline(x_smooth)
                        
                        self.ax1.plot(x_smooth, y_smooth, label=label, color=color, linewidth=2)
                        self.ax1.plot(x_data, y_data, 'o', color=color, markersize=5)
                        
                        max_cfm_series = max(y_data)
                        if max_cfm_series > max_cfm_overall:
                            max_cfm_overall = max_cfm_series
                            self.best_cfm_series = series['data']
                            self.best_cfm = max_cfm_series
                            
                    except ValueError:
                        self.ax1.plot(x_data, y_data, '-o', label=label, color=color)
        
        self.ax1.legend(loc='best')
        self.max_cfm_label.config(text=f"CFM Max: {self.best_cfm:.2f}")
        self.canvas1.draw()

    def update_visibility_checkboxes(self):
        # Pulisce i widget esistenti
        for widget in self.visibility_frame.winfo_children():
            if isinstance(widget, tk.Checkbutton):
                widget.destroy()
        
        # Ricrea le checkbox per ogni serie
        self.checkboxes = {}
        row = 0
        for series in self.all_data_series:
            label = series['label']
            self.plot_visibility[label] = tk.BooleanVar(value=series['visible'])
            cb = tk.Checkbutton(self.visibility_frame, text=label, variable=self.plot_visibility[label],
                                 command=lambda s=series: self.toggle_plot_visibility(s), bg=self.gui_bg_color, fg=self.gui_fg_color)
            cb.pack(anchor='w')
            self.checkboxes[label] = cb

    def toggle_plot_visibility(self, series):
        series['visible'] = self.plot_visibility[series['label']].get()
        self.update_plot()

    def remove_selected_series(self):
        series_to_remove = [series for series in self.all_data_series if not self.plot_visibility[series['label']].get()]
        if not series_to_remove:
            messagebox.showwarning("Avviso", "Seleziona almeno una curva da rimuovere.")
            return

        response = messagebox.askyesno("Conferma Rimozione", f"Sei sicuro di voler rimuovere {len(series_to_remove)} curva/e?")
        if response:
            self.all_data_series = [series for series in self.all_data_series if series['visible']]
            self.update_visibility_checkboxes()
            self.update_plot()
            messagebox.showinfo("Rimozione Completata", "Le curve selezionate sono state rimosse.")
            
    def clear_plot_and_data(self):
        if not self.all_data_series:
            return
            
        response = messagebox.askyesno("Conferma", "Sei sicuro di voler cancellare tutti i dati e il grafico?")
        if response:
            self.all_data_series = []
            self.readings = []
            self.max_cfm = 0
            self.best_cfm = 0
            self.best_cfm_series = []
            self.max_cfm_label.config(text="CFM Max: N/A")
            self.update_plot()
            self.update_visibility_checkboxes()
            messagebox.showinfo("Grafico Pulito", "Il grafico e i dati sono stati cancellati.")

    def setup_plot(self, ax, title, xlabel, ylabel):
        ax.set_title(title, fontsize=16, color=self.plot_fg_color)
        ax.set_xlabel(xlabel, fontsize=12, color=self.plot_fg_color)
        ax.set_ylabel(ylabel, fontsize=12, color=self.plot_fg_color)
        
        # Imposta lo stile della griglia Y-axis
        ax.grid(which='major', axis='y', linestyle='--', color='gray', alpha=0.7)
        
        ax.set_facecolor(self.plot_bg_color)
        ax.tick_params(colors=self.plot_fg_color)
        ax.spines['left'].set_color(self.plot_fg_color)
        ax.spines['bottom'].set_color(self.plot_fg_color)
        
        # Imposta i limiti dell'asse Y
        ax.set_ylim(self.y_min, self.y_max)
        
    def set_gui_theme(self):
        color_code = colorchooser.askcolor(title="Scegli il colore di sfondo della GUI")
        if color_code:
            self.gui_bg_color = color_code[1]
            self.gui_fg_color = 'white' if self.is_dark_color(self.gui_bg_color) else 'black'
            self.update_gui_colors()
            
    def set_plot_colors(self):
        bg_color_code = colorchooser.askcolor(title="Scegli il colore di sfondo del grafico")
        if bg_color_code:
            self.plot_bg_color = bg_color_code[1]
            self.plot_fg_color = 'white' if self.is_dark_color(self.plot_bg_color) else 'black'
            self.update_plot_colors()
            self.setup_plot(self.ax1, "Analisi CFM vs. Alzata Valvole", "Alzata Valvole (mm)", "Portata (CFM)")
            self.update_plot()
            
    def is_dark_color(self, hex_color):
        hex_color = hex_color.lstrip('#')
        rgb = tuple(int(hex_color[i:i+2], 16) for i in (0, 2, 4))
        # Calcola la luminosità relativa (Luminance)
        luminance = (0.299 * rgb[0] + 0.587 * rgb[1] + 0.114 * rgb[2]) / 255
        return luminance < 0.5

    def update_gui_colors(self):
        self.config(bg=self.gui_bg_color)
        for widget in self.winfo_children():
            self.apply_bg_fg_to_widget(widget)
            
    def apply_bg_fg_to_widget(self, widget):
        if isinstance(widget, (tk.Frame, tk.Label, tk.Checkbutton, tk.LabelFrame)):
            widget.config(bg=self.gui_bg_color, fg=self.gui_fg_color)
            for child in widget.winfo_children():
                self.apply_bg_fg_to_widget(child)

    def update_plot_colors(self):
        # Update plot colors
        self.fig1.set_facecolor(self.gui_bg_color)
        self.ax1.set_facecolor(self.plot_bg_color)
        self.ax1.set_title("Analisi CFM vs. Alzata Valvole", color=self.plot_fg_color)
        self.ax1.set_xlabel("Alzata Valvole (mm)", color=self.plot_fg_color)
        self.ax1.set_ylabel("Portata (CFM)", color=self.plot_fg_color)
        self.ax1.tick_params(colors=self.plot_fg_color)
        self.ax1.spines['left'].set_color(self.plot_fg_color)
        self.ax1.spines['bottom'].set_color(self.plot_fg_color)
        self.canvas1.draw()
        
    def select_logo(self):
        file_path = filedialog.askopenfilename(filetypes=[("Image files", "*.png;*.jpg;*.jpeg;*.gif")])
        if file_path:
            self.logo_path = file_path
            try:
                # Carica il logo, ridimensionalo e aggiorna l'etichetta
                pil_image = Image.open(file_path)
                pil_image.thumbnail((200, 200), Image.Resampling.LANCZOS)
                self.logo_tk = ImageTk.PhotoImage(pil_image)
                self.logo_label.config(text="", image=self.logo_tk)
            except Exception as e:
                messagebox.showerror("Errore", f"Impossibile caricare il logo: {e}")
                self.logo_path = None
                self.logo_label.config(text="Alessandro Bianco Engeniring", image='')

    def generate_pdf_report(self, filename):
        # MODIFICA: Riduzione margini per un PDF più compatto
        doc = SimpleDocTemplate(filename, pagesize=A4, rightMargin=0.5*inch, leftMargin=0.5*inch, topMargin=0.5*inch, bottomMargin=0.5*inch)
        story = []
        styles = getSampleStyleSheet()

        # Stile personalizzato per il titolo
        title_style = ParagraphStyle(
            'TitleStyle',
            parent=styles['Heading1'],
            alignment=TA_CENTER,
            fontSize=18,
            spaceAfter=12,
            textColor=colors.HexColor('#003366')
        )
        
        # Stile per il testo del report
        body_style = ParagraphStyle(
            'BodyStyle',
            parent=styles['Normal'],
            fontSize=10,
            spaceAfter=3
        )

        # 1. Logo
        if self.logo_path and os.path.exists(self.logo_path):
            # MODIFICA: Ridotte dimensioni logo
            img = RLImage(self.logo_path, width=1.5*inch, height=1.5*inch)
            story.append(img)
            story.append(Spacer(1, 0.1*inch))

        # 2. Titolo del Report
        title_text = "Report Analisi CFM vs. Alzata Valvole"
        story.append(Paragraph(title_text, title_style))
        story.append(Spacer(1, 0.2*inch))

        # 3. Dettagli misurazione
        now = datetime.datetime.now().strftime("%d-%m-%Y %H:%M:%S")
        story.append(Paragraph(f"<b>Data e Ora:</b> {now}", body_style))
        story.append(Paragraph(f"<b>Alzata Massima:</b> {self.max_lift:.2f} mm", body_style))
        story.append(Paragraph(f"<b>Numero Divisioni:</b> {self.num_divisions}", body_style))
        story.append(Paragraph(f"<b>Sezione Tubo:</b> {self.pipe_area:.2f} cm²", body_style))
        story.append(Paragraph(f"<b>Pressione di Lavoro:</b> {self.working_pressure:.2f} hPa", body_style))
        story.append(Spacer(1, 0.1*inch))
        
        # Sezione per l'immagine personalizzata
        if self.custom_image_path and os.path.exists(self.custom_image_path):
            story.append(Paragraph("<b>Immagine Personalizzata:</b>", body_style))
            # MODIFICA: Ridotte dimensioni immagine personalizzata
            img_custom = RLImage(self.custom_image_path, width=2.5*inch, height=2.5*inch)
            story.append(img_custom)
            story.append(Spacer(1, 0.1*inch))

        # 4. Grafico
        # MODIFICA: Il grafico viene aggiunto prima delle tabelle
        story.append(Paragraph("<b>Grafico CFM vs. Alzata Valvole:</b>", body_style))
        
        temp_image_path = "temp_plot.png"
        self.fig1.savefig(temp_image_path, dpi=300)
        
        # MODIFICA: Ridotte dimensioni grafico
        img = RLImage(temp_image_path, width=6*inch, height=3.5*inch)
        story.append(img)
        story.append(Spacer(1, 0.1*inch))
        
        # 5. Tabella dei dati
        # MODIFICA: Creazione di una lista di tabelle per posizionarle affiancate
        if self.all_data_series:
            story.append(Paragraph("<b>Dati di Misurazione:</b>", body_style))

            all_tables = []
            for series in self.all_data_series:
                data = [[f"<b>{series['label']}</b>", ""]]
                data.append(["Alzata (mm)", "Portata (CFM)"])
                for reading in series['data']:
                    data.append([f"{reading['lift']:.2f}", f"{reading['cfm']:.2f}"])

                table = Table(data, colWidths=[1.5*inch, 1.5*inch])
                table.setStyle(TableStyle([
                    ('BACKGROUND', (0, 0), (-1, 0), colors.HexColor('#A9D08E')),
                    ('TEXTCOLOR', (0, 0), (-1, 0), colors.black),
                    ('ALIGN', (0, 0), (-1, -1), 'CENTER'),
                    ('FONTNAME', (0, 0), (1, 0), 'Helvetica-Bold'),
                    ('BOTTOMPADDING', (0, 0), (-1, 0), 6),
                    ('GRID', (0, 0), (-1, -1), 1, colors.black),
                    ('BOX', (0, 0), (-1, -1), 1, colors.black),
                    ('SPAN', (0, 0), (1, 0)),
                ]))
                all_tables.append(table)

            # Crea una tabella contenitore per mettere tutte le tabelle affiancate
            tables_container = Table([all_tables], hAlign='LEFT')
            tables_container.setStyle(TableStyle([('VALIGN', (0, 0), (-1, -1), 'TOP')]))
            story.append(tables_container)
            story.append(Spacer(1, 0.1*inch))

        # 6. Risultato migliore
        if self.best_cfm > 0:
            story.append(Paragraph(f"<b>Portata CFM Massima:</b> {self.best_cfm:.2f} CFM", body_style))
            
        doc.build(story)
        os.remove(temp_image_path) # Rimuove l'immagine temporanea

    def print_report(self):
        if not self.all_data_series:
            messagebox.showwarning("Avviso", "Nessun dato di misurazione disponibile per la stampa.")
            return

        file_path = filedialog.asksaveasfilename(defaultextension=".pdf",
                                                  filetypes=[("PDF files", "*.pdf")],
                                                  title="Salva Report PDF")
        if not file_path:
            return

        try:
            # Chiamo la funzione per la generazione del report
            self.generate_pdf_report(file_path)
            messagebox.showinfo("Successo", f"Report generato con successo in:\n{file_path}")
        except Exception as e:
            messagebox.showerror("Errore di Stampa", f"Si è verificato un errore durante la generazione del PDF:\n{e}")

    def on_closing(self):
        if self.arduino and self.arduino.is_open:
            self.arduino.close()
        self.destroy()

if __name__ == "__main__":
    app = DualAnalyzer()
    app.mainloop()
