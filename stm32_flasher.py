"""
STM32 UART/RS-485 Flasher.

Implementa o protocolo de bootloader USART (AN3155):
  - Init / GET / GET ID
  - Read Memory / Write Memory / GO
  - Erase (0x43) e Extended Erase (0x44) - escolhido automaticamente
    com base nos comandos suportados retornados pelo GET.

Interface Tkinter; entrada/saida serial em thread separada para
manter a GUI responsiva durante operacoes longas.
"""

import os
import threading
import time
import tkinter as tk
from queue import Empty, Queue
from tkinter import filedialog, messagebox, scrolledtext, simpledialog, ttk

import serial
from serial.tools import list_ports

# ---------- Constantes do protocolo (AN3155) ----------
ACK = 0x79
NACK = 0x1F
INIT = 0x7F

CMD_GET = 0x00
CMD_GET_ID = 0x02
CMD_READ_MEM = 0x11
CMD_GO = 0x21
CMD_WRITE_MEM = 0x31
CMD_ERASE = 0x43
CMD_EXT_ERASE = 0x44

DEFAULT_FLASH_ADDR = 0x08000000
MAX_CHUNK = 256  # limite por Read/Write Memory

PRODUCT_IDS = {
    0x0410: "STM32F10x medium-density",
    0x0411: "STM32F2xx",
    0x0412: "STM32F10x low-density",
    0x0413: "STM32F40x/41x",
    0x0414: "STM32F10x high-density",
    0x0415: "STM32L4x1/4x5/4x6",
    0x0416: "STM32L1xx medium-density",
    0x0417: "STM32L05x/06x",
    0x0418: "STM32F105/107",
    0x0419: "STM32F42x/43x",
    0x0420: "STM32F10x medium-density VL",
    0x0421: "STM32F446",
    0x0422: "STM32F302/303",
    0x0423: "STM32F401xB/C",
    0x0425: "STM32L031/041",
    0x0427: "STM32L1xx medium+ density",
    0x0428: "STM32F10x high-density VL",
    0x0429: "STM32L1xx medium-density",
    0x0430: "STM32F10x XL-density",
    0x0431: "STM32F411xC/E",
    0x0432: "STM32F37x",
    0x0433: "STM32F401xD/E",
    0x0434: "STM32F469/479",
    0x0435: "STM32L43x/44x",
    0x0436: "STM32L1xx high-density",
    0x0437: "STM32L152/162 XL",
    0x0438: "STM32F334/303x6/8",
    0x0439: "STM32F301/F318",
    0x0440: "STM32F05x/030x8",
    0x0441: "STM32F412",
    0x0442: "STM32F09x/F030xC",
    0x0444: "STM32F03x",
    0x0445: "STM32F04x/070x6",
    0x0446: "STM32F303x D/E",
    0x0447: "STM32L0xx Cat.5",
    0x0448: "STM32F07x",
    0x0449: "STM32F74x/75x",
    0x0450: "STM32H743/753",
    0x0451: "STM32F76x/77x",
    0x0452: "STM32F72x/73x",
    0x0457: "STM32L01x/02x",
    0x0458: "STM32F410",
    0x0460: "STM32G07x/08x",
    0x0461: "STM32L496/4A6",
    0x0462: "STM32L45x/46x",
    0x0463: "STM32F413",
    0x0464: "STM32L412/422",
    0x0466: "STM32G03x/04x",
    0x0467: "STM32G0Bx/0Cx",
    0x0468: "STM32G43x/44x",
    0x0469: "STM32G47x/48x",
    0x0470: "STM32H743/753",
    0x0471: "STM32L4P5/Q5",
    0x0472: "STM32L552/562",
    0x0479: "STM32G491/A1",
    0x0480: "STM32H7Ax/7Bx",
    0x0482: "STM32U575/585",
    0x0483: "STM32H72x/73x",
    0x0494: "STM32WB1x",
    0x0495: "STM32WB55",
    0x0496: "STM32WB35",
    0x0497: "STM32WLEx",
}


# ---------- Camada de protocolo ----------
class BootloaderError(Exception):
    pass


class STM32Bootloader:
    def __init__(self, ser, log_fn=print):
        self.ser = ser
        self.log = log_fn
        self.supports_ext_erase = False
        self.supports_erase = False
        self.bootloader_version = None
        self.product_id = None

    def _write(self, data):
        self.ser.write(data)
        self.ser.flush()

    def _read(self, n, timeout=None):
        if timeout is not None:
            old = self.ser.timeout
            self.ser.timeout = timeout
        try:
            data = self.ser.read(n)
        finally:
            if timeout is not None:
                self.ser.timeout = old
        if len(data) != n:
            raise BootloaderError(
                f"Timeout: esperava {n} bytes, recebi {len(data)}"
            )
        return data

    def _expect_ack(self, timeout=2.0, ctx=""):
        b = self._read(1, timeout=timeout)
        if b[0] == ACK:
            return
        if b[0] == NACK:
            raise BootloaderError(f"NACK recebido ({ctx})")
        raise BootloaderError(f"Resposta inesperada 0x{b[0]:02X} ({ctx})")

    def _send_cmd(self, cmd):
        self._write(bytes([cmd, cmd ^ 0xFF]))
        self._expect_ack(ctx=f"cmd 0x{cmd:02X}")

    def _send_addr(self, addr):
        b = addr.to_bytes(4, "big")
        chk = b[0] ^ b[1] ^ b[2] ^ b[3]
        self._write(b + bytes([chk]))
        self._expect_ack(ctx=f"addr 0x{addr:08X}")

    def init(self):
        self.ser.reset_input_buffer()
        self._write(bytes([INIT]))
        b = self._read(1, timeout=2.0)
        if b[0] == ACK:
            self.log("Bootloader respondeu ACK ao 0x7F")
        elif b[0] == NACK:
            self.log("Bootloader respondeu NACK ao 0x7F (ja iniciado)")
        else:
            raise BootloaderError(
                f"Resposta inesperada ao 0x7F: 0x{b[0]:02X}"
            )

    def get(self):
        self._send_cmd(CMD_GET)
        n = self._read(1)[0]
        payload = self._read(n + 1)
        self._expect_ack(ctx="GET tail")
        version = payload[0]
        cmds = list(payload[1:])
        self.bootloader_version = version
        self.supports_erase = CMD_ERASE in cmds
        self.supports_ext_erase = CMD_EXT_ERASE in cmds
        cmd_list = ", ".join(f"0x{c:02X}" for c in cmds)
        self.log(
            f"Bootloader v{version >> 4}.{version & 0xF}  "
            f"cmds=[{cmd_list}]"
        )
        return version, cmds

    def get_id(self):
        self._send_cmd(CMD_GET_ID)
        n = self._read(1)[0]
        payload = self._read(n + 1)
        self._expect_ack(ctx="GET ID tail")
        pid = int.from_bytes(payload, "big")
        self.product_id = pid
        name = PRODUCT_IDS.get(pid, "desconhecido")
        self.log(f"Product ID: 0x{pid:04X} ({name})")
        return pid

    def read_memory(self, address, length, progress=None):
        out = bytearray()
        total = length
        while length > 0:
            chunk = min(MAX_CHUNK, length)
            self._send_cmd(CMD_READ_MEM)
            self._send_addr(address)
            n = chunk - 1
            self._write(bytes([n, n ^ 0xFF]))
            self._expect_ack(ctx="READ count")
            data = self._read(chunk, timeout=5.0)
            out.extend(data)
            address += chunk
            length -= chunk
            if progress:
                progress(total - length, total)
        return bytes(out)

    def write_memory(self, address, data, progress=None):
        if address % 4 != 0:
            raise BootloaderError("Endereco deve ser alinhado em 4 bytes")
        # Pad para multiplo de 4 (bootloader exige)
        if len(data) % 4 != 0:
            data = data + b"\xFF" * (4 - len(data) % 4)
        total = len(data)
        offset = 0
        while offset < total:
            chunk = data[offset:offset + MAX_CHUNK]
            self._send_cmd(CMD_WRITE_MEM)
            self._send_addr(address + offset)
            n = len(chunk) - 1
            chk = n
            for d in chunk:
                chk ^= d
            self._write(bytes([n]) + chunk + bytes([chk]))
            self._expect_ack(timeout=5.0, ctx="WRITE data")
            offset += len(chunk)
            if progress:
                progress(min(offset, total), total)

    def erase_all(self):
        if self.supports_ext_erase:
            self._erase_ext_all()
        elif self.supports_erase:
            self._erase_std_all()
        else:
            raise BootloaderError(
                "Bootloader nao suporta nenhum comando de erase"
            )

    def erase_pages(self, pages):
        if self.supports_ext_erase:
            self._erase_ext_pages(pages)
        elif self.supports_erase:
            self._erase_std_pages(pages)
        else:
            raise BootloaderError(
                "Bootloader nao suporta nenhum comando de erase"
            )

    def _erase_std_all(self):
        self._send_cmd(CMD_ERASE)
        self._write(bytes([0xFF, 0x00]))
        self._expect_ack(timeout=30.0, ctx="ERASE all")

    def _erase_std_pages(self, pages):
        if len(pages) > 255:
            raise BootloaderError(
                "Erase padrao: max 255 paginas por chamada"
            )
        self._send_cmd(CMD_ERASE)
        n = len(pages) - 1
        payload = bytes([n]) + bytes(pages)
        chk = 0
        for b in payload:
            chk ^= b
        self._write(payload + bytes([chk]))
        self._expect_ack(timeout=30.0, ctx="ERASE pages")

    def _erase_ext_all(self):
        self._send_cmd(CMD_EXT_ERASE)
        payload = bytes([0xFF, 0xFF])  # 0xFFFF = mass erase global
        chk = payload[0] ^ payload[1]
        self._write(payload + bytes([chk]))
        self._expect_ack(timeout=60.0, ctx="EXT ERASE all")

    def _erase_ext_pages(self, pages):
        n = len(pages) - 1
        payload = bytearray()
        payload.append((n >> 8) & 0xFF)
        payload.append(n & 0xFF)
        for p in pages:
            payload.append((p >> 8) & 0xFF)
            payload.append(p & 0xFF)
        chk = 0
        for b in payload:
            chk ^= b
        self._send_cmd(CMD_EXT_ERASE)
        self._write(bytes(payload) + bytes([chk]))
        self._expect_ack(timeout=60.0, ctx="EXT ERASE pages")

    def go(self, address):
        self._send_cmd(CMD_GO)
        self._send_addr(address)
        self.log(f"GO 0x{address:08X} enviado")


def _pretty_ascii(data: bytes) -> str:
    """Mostra bytes como texto, escapando nao-imprimiveis (\\r, \\n, \\xNN)."""
    out = []
    for b in data:
        if b == 0x0D:
            out.append("\\r")
        elif b == 0x0A:
            out.append("\\n")
        elif b == 0x09:
            out.append("\\t")
        elif 0x20 <= b < 0x7F:
            out.append(chr(b))
        else:
            out.append(f"\\x{b:02X}")
    return "".join(out)


# ---------- Parser de arquivos ----------
def parse_firmware_file(path):
    ext = os.path.splitext(path)[1].lower()
    if ext == ".bin":
        with open(path, "rb") as f:
            return f.read(), None
    if ext == ".hex":
        return parse_hex(path)
    raise ValueError(f"Extensao nao suportada: {ext}")


def parse_hex(path):
    """Parser minimo de Intel HEX. Retorna (data, start_addr)."""
    base = 0
    addr_min = None
    segments = []
    with open(path, "r") as f:
        for lineno, line in enumerate(f, 1):
            line = line.strip()
            if not line or not line.startswith(":"):
                continue
            try:
                raw = bytes.fromhex(line[1:])
            except ValueError:
                raise ValueError(f"HEX invalido na linha {lineno}")
            if len(raw) < 5:
                raise ValueError(f"Linha HEX curta {lineno}")
            count = raw[0]
            offset = (raw[1] << 8) | raw[2]
            rectype = raw[3]
            data = raw[4:4 + count]
            checksum = raw[4 + count]
            calc = (-(sum(raw[:4 + count]) & 0xFF)) & 0xFF
            if calc != checksum:
                raise ValueError(f"Checksum HEX errado linha {lineno}")
            if rectype == 0x00:
                abs_addr = base + offset
                segments.append((abs_addr, data))
                if addr_min is None or abs_addr < addr_min:
                    addr_min = abs_addr
            elif rectype == 0x01:
                break
            elif rectype == 0x02:
                base = ((raw[4] << 8) | raw[5]) << 4
            elif rectype == 0x04:
                base = ((raw[4] << 8) | raw[5]) << 16
            # rectypes 0x03, 0x05 ignorados (start address)
    if not segments:
        return b"", None
    end = max(a + len(d) for a, d in segments)
    size = end - addr_min
    buf = bytearray(b"\xFF" * size)
    for a, d in segments:
        off = a - addr_min
        buf[off:off + len(d)] = d
    return bytes(buf), addr_min


# ---------- Interface grafica ----------
class FlasherApp:
    PARITY_MAP = {
        "Even (8E1) - Bootloader": serial.PARITY_EVEN,
        "None (8N1)": serial.PARITY_NONE,
        "Odd (8O1)": serial.PARITY_ODD,
    }
    STOP_MAP = {
        "1": serial.STOPBITS_ONE,
        "1.5": serial.STOPBITS_ONE_POINT_FIVE,
        "2": serial.STOPBITS_TWO,
    }

    def __init__(self, root):
        self.root = root
        root.title("STM32 UART/RS-485 Flasher")
        root.geometry("880x780")

        self.ser = None
        self.bl = None
        self.busy = False
        self.log_queue = Queue()

        self._build_ui()
        self._refresh_ports()
        self.root.after(100, self._drain_log)
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

    # ----- construcao da UI -----
    def _build_ui(self):
        pad = {"padx": 6, "pady": 4}

        conn = ttk.LabelFrame(self.root, text="Conexao Serial")
        conn.pack(fill="x", **pad)

        ttk.Label(conn, text="Porta:").grid(row=0, column=0, sticky="e", padx=4, pady=4)
        self.cmb_port = ttk.Combobox(conn, width=34, state="readonly")
        self.cmb_port.grid(row=0, column=1, padx=4, pady=4)
        ttk.Button(conn, text="Atualizar", width=10,
                   command=self._refresh_ports).grid(row=0, column=2, padx=2)

        ttk.Label(conn, text="Baud:").grid(row=0, column=3, sticky="e", padx=4)
        self.cmb_baud = ttk.Combobox(conn, width=10, state="readonly", values=[
            "1200", "2400", "4800", "9600", "19200", "38400",
            "57600", "115200", "230400", "460800", "921600",
        ])
        self.cmb_baud.set("115200")
        self.cmb_baud.grid(row=0, column=4, padx=4)

        ttk.Label(conn, text="Paridade:").grid(row=1, column=0, sticky="e", padx=4, pady=4)
        self.cmb_parity = ttk.Combobox(conn, width=24, state="readonly",
                                       values=list(self.PARITY_MAP))
        self.cmb_parity.set("Even (8E1) - Bootloader")
        self.cmb_parity.grid(row=1, column=1, sticky="w", padx=4)

        ttk.Label(conn, text="Stop bits:").grid(row=1, column=3, sticky="e", padx=4)
        self.cmb_stop = ttk.Combobox(conn, width=10, state="readonly",
                                     values=list(self.STOP_MAP))
        self.cmb_stop.set("1")
        self.cmb_stop.grid(row=1, column=4, padx=4)

        self.btn_connect = ttk.Button(conn, text="Conectar",
                                      command=self._toggle_connect)
        self.btn_connect.grid(row=0, column=5, rowspan=2, padx=8, pady=4, sticky="ns")

        self.lbl_status = ttk.Label(conn, text="Desconectado", foreground="red")
        self.lbl_status.grid(row=0, column=6, rowspan=2, padx=8, sticky="w")

        # --- modo boot / comando customizado ---
        boot = ttk.LabelFrame(self.root, text="Modo Boot / Comando UART")
        boot.pack(fill="x", **pad)

        ttk.Label(boot, text="Comando:").grid(row=0, column=0, sticky="e", padx=4, pady=4)
        self.ent_cmd = ttk.Entry(boot, width=60)
        self.ent_cmd.grid(row=0, column=1, columnspan=3, sticky="ew", padx=4)

        self.var_hex = tk.BooleanVar(value=False)
        self.var_crlf = tk.BooleanVar(value=True)
        ttk.Checkbutton(boot, text="Interpretar como HEX (ex: AA 55 01)",
                        variable=self.var_hex).grid(row=1, column=1, sticky="w", padx=4)
        ttk.Checkbutton(boot, text="Adicionar CR+LF",
                        variable=self.var_crlf).grid(row=1, column=2, sticky="w", padx=4)

        ttk.Button(boot, text="Enviar Comando",
                   command=self._send_custom).grid(row=0, column=4, padx=4, sticky="ew")
        ttk.Button(boot, text="Init Bootloader (0x7F + GET)",
                   command=self._init_bl).grid(row=1, column=4, padx=4, sticky="ew")

        boot.columnconfigure(1, weight=1)

        # --- firmware ---
        fw = ttk.LabelFrame(self.root, text="Firmware")
        fw.pack(fill="x", **pad)

        ttk.Label(fw, text="Arquivo:").grid(row=0, column=0, sticky="e", padx=4, pady=4)
        self.ent_file = ttk.Entry(fw, width=70)
        self.ent_file.grid(row=0, column=1, columnspan=3, sticky="ew", padx=4)
        ttk.Button(fw, text="Procurar...",
                   command=self._browse).grid(row=0, column=4, padx=4, sticky="ew")

        ttk.Label(fw, text="Endereco inicial:").grid(row=1, column=0, sticky="e", padx=4, pady=4)
        self.ent_addr = ttk.Entry(fw, width=14)
        self.ent_addr.insert(0, f"0x{DEFAULT_FLASH_ADDR:08X}")
        self.ent_addr.grid(row=1, column=1, sticky="w", padx=4)

        ttk.Label(fw, text="Tam. leitura (bytes):").grid(row=1, column=2, sticky="e", padx=4)
        self.ent_rdlen = ttk.Entry(fw, width=10)
        self.ent_rdlen.insert(0, "1024")
        self.ent_rdlen.grid(row=1, column=3, sticky="w", padx=4)

        ttk.Button(fw, text="Apagar tudo (Mass Erase)",
                   command=self._erase_all).grid(row=2, column=0, columnspan=2,
                                                 sticky="ew", padx=4, pady=4)
        ttk.Button(fw, text="Apagar paginas...",
                   command=self._erase_pages).grid(row=2, column=2,
                                                   sticky="ew", padx=4, pady=4)
        ttk.Button(fw, text="Gravar Firmware",
                   command=self._write_fw).grid(row=2, column=3,
                                                sticky="ew", padx=4, pady=4)
        ttk.Button(fw, text="GO (executar)",
                   command=self._go).grid(row=2, column=4,
                                          sticky="ew", padx=4, pady=4)

        ttk.Button(fw, text="Ler memoria -> arquivo",
                   command=self._read_mem).grid(row=3, column=0, columnspan=2,
                                                sticky="ew", padx=4, pady=4)
        ttk.Button(fw, text="Verificar (ler e comparar com arquivo)",
                   command=self._verify).grid(row=3, column=2, columnspan=3,
                                              sticky="ew", padx=4, pady=4)

        self.progress = ttk.Progressbar(fw, mode="determinate")
        self.progress.grid(row=4, column=0, columnspan=5,
                           sticky="ew", padx=4, pady=6)
        fw.columnconfigure(1, weight=1)

        # --- log ---
        logf = ttk.LabelFrame(self.root, text="Log")
        logf.pack(fill="both", expand=True, **pad)
        self.txt_log = scrolledtext.ScrolledText(logf, height=16,
                                                 font=("Consolas", 9), wrap="word")
        self.txt_log.pack(fill="both", expand=True, padx=4, pady=4)
        bottom = ttk.Frame(logf)
        bottom.pack(fill="x")
        ttk.Button(bottom, text="Limpar log",
                   command=lambda: self.txt_log.delete("1.0", "end")).pack(
                       side="right", padx=6, pady=2)

    # ----- log thread-safe -----
    def log(self, msg):
        self.log_queue.put(msg)

    def _drain_log(self):
        try:
            while True:
                msg = self.log_queue.get_nowait()
                ts = time.strftime("%H:%M:%S")
                self.txt_log.insert("end", f"[{ts}] {msg}\n")
                self.txt_log.see("end")
        except Empty:
            pass
        self.root.after(80, self._drain_log)

    # ----- portas -----
    def _refresh_ports(self):
        ports = list_ports.comports()
        labels = [f"{p.device} - {p.description}" for p in ports]
        self.cmb_port["values"] = labels
        if labels and not self.cmb_port.get():
            self.cmb_port.current(0)
        self.log(f"{len(ports)} porta(s) encontrada(s)")

    def _selected_port(self):
        v = self.cmb_port.get()
        return v.split(" - ")[0] if v else ""

    # ----- conexao -----
    def _toggle_connect(self):
        if self.ser and self.ser.is_open:
            self._disconnect()
        else:
            self._connect()

    def _connect(self):
        port = self._selected_port()
        if not port:
            messagebox.showwarning("Porta", "Selecione uma porta serial")
            return
        baud = int(self.cmb_baud.get())
        try:
            self.ser = serial.Serial(
                port=port,
                baudrate=baud,
                bytesize=serial.EIGHTBITS,
                parity=self.PARITY_MAP[self.cmb_parity.get()],
                stopbits=self.STOP_MAP[self.cmb_stop.get()],
                timeout=1.0,
                write_timeout=2.0,
            )
            self.bl = STM32Bootloader(self.ser, log_fn=self.log)
            self.lbl_status.config(
                text=f"Conectado: {port} @ {baud}",
                foreground="green",
            )
            self.btn_connect.config(text="Desconectar")
            self.log(
                f"Conectado em {port} @ {baud} "
                f"{self.cmb_parity.get()} stop={self.cmb_stop.get()}"
            )
        except Exception as e:
            messagebox.showerror("Conexao", str(e))
            self.log(f"Erro ao conectar: {e}")

    def _disconnect(self):
        try:
            if self.ser:
                self.ser.close()
        finally:
            self.ser = None
            self.bl = None
            self.lbl_status.config(text="Desconectado", foreground="red")
            self.btn_connect.config(text="Conectar")
            self.log("Desconectado")

    def _require_serial(self):
        if not self.ser or not self.ser.is_open:
            messagebox.showwarning("Serial", "Conecte primeiro")
            return False
        return True

    def _require_bl_ready(self):
        if not self._require_serial():
            return False
        if self.bl.bootloader_version is None:
            messagebox.showwarning(
                "Bootloader",
                "Execute 'Init Bootloader' antes de operacoes de flash",
            )
            return False
        return True

    # ----- helper para executar em thread -----
    def _run_async(self, fn, *args, **kwargs):
        if self.busy:
            messagebox.showinfo("Ocupado",
                                "Aguarde a operacao atual terminar")
            return
        self.busy = True

        def task():
            try:
                fn(*args, **kwargs)
            except BootloaderError as e:
                self.log(f"FALHA: {e}")
            except Exception as e:
                self.log(f"ERRO: {e}")
            finally:
                self.busy = False
                self.root.after(0, lambda: self.progress.config(value=0))

        threading.Thread(target=task, daemon=True).start()

    # ----- comando customizado -----
    def _send_custom(self):
        if not self._require_serial():
            return
        raw = self.ent_cmd.get()
        if not raw:
            return
        try:
            if self.var_hex.get():
                cleaned = (raw.replace(" ", "")
                              .replace("-", "")
                              .replace(",", "")
                              .replace("0x", "")
                              .replace("0X", ""))
                data = bytes.fromhex(cleaned)
            else:
                data = raw.encode("utf-8")
                if self.var_crlf.get():
                    data += b"\r\n"
        except ValueError as e:
            messagebox.showerror("Comando",
                                 f"Nao consegui interpretar como HEX: {e}")
            return

        is_hex_mode = self.var_hex.get()

        def task():
            self.ser.reset_input_buffer()
            self.ser.write(data)
            self.ser.flush()
            if is_hex_mode:
                self.log(f"TX ({len(data)}B): "
                         + " ".join(f"{b:02X}" for b in data))
            else:
                self.log(f"TX: {_pretty_ascii(data)}")
            # Coleta resposta por ate ~300ms, parando quando para de chegar byte
            resp = bytearray()
            deadline = time.time() + 0.30
            last_rx = time.time()
            while time.time() < deadline:
                n = self.ser.in_waiting
                if n:
                    resp.extend(self.ser.read(n))
                    last_rx = time.time()
                elif resp and (time.time() - last_rx) > 0.05:
                    break
                else:
                    time.sleep(0.01)
            if resp:
                if is_hex_mode:
                    self.log(f"RX ({len(resp)}B): "
                             + " ".join(f"{b:02X}" for b in resp))
                else:
                    self.log(f"RX: {_pretty_ascii(bytes(resp))}")

        self._run_async(task)

    # ----- bootloader: init -----
    def _init_bl(self):
        if not self._require_serial():
            return
        if self.ser.parity != serial.PARITY_EVEN:
            if messagebox.askyesno(
                "Paridade",
                "O bootloader STM32 usa 8E1 (paridade EVEN).\n"
                "Sua porta esta aberta com outra paridade.\n\n"
                "Deseja reconfigurar a porta para 8E1 mantendo o baud?",
            ):
                try:
                    self.ser.parity = serial.PARITY_EVEN
                    self.cmb_parity.set("Even (8E1) - Bootloader")
                    self.log("Porta reconfigurada para 8E1")
                except Exception as e:
                    self.log(f"Falha ao reconfigurar paridade: {e}")
                    return

        def task():
            self.bl.init()
            self.bl.get()
            self.bl.get_id()
            self.log("OK - Bootloader pronto")

        self._run_async(task)

    # ----- erase -----
    def _erase_all(self):
        if not self._require_bl_ready():
            return
        if not messagebox.askyesno(
            "Confirmar",
            "Apagar TODA a memoria Flash do microcontrolador?",
        ):
            return

        def task():
            self.log("Iniciando mass erase...")
            self.bl.erase_all()
            self.log("OK - Mass erase concluido")

        self._run_async(task)

    def _erase_pages(self):
        if not self._require_bl_ready():
            return
        s = simpledialog.askstring(
            "Apagar paginas",
            "Numeros das paginas a apagar (ex: 0,1,2 ou 0-7):",
        )
        if not s:
            return
        pages = []
        for part in s.split(","):
            part = part.strip()
            if "-" in part:
                a, b = part.split("-", 1)
                pages.extend(range(int(a), int(b) + 1))
            elif part:
                pages.append(int(part))
        if not pages:
            return

        def task():
            self.log(f"Apagando {len(pages)} pagina(s)...")
            self.bl.erase_pages(pages)
            self.log("OK - Paginas apagadas")

        self._run_async(task)

    # ----- write firmware -----
    def _write_fw(self):
        if not self._require_bl_ready():
            return
        path = self.ent_file.get().strip()
        if not path or not os.path.isfile(path):
            messagebox.showwarning("Arquivo",
                                   "Selecione um arquivo .bin ou .hex valido")
            return
        try:
            addr = self._parse_addr(self.ent_addr.get())
        except ValueError:
            messagebox.showerror("Endereco", "Endereco invalido")
            return
        try:
            data, hex_start = parse_firmware_file(path)
        except Exception as e:
            messagebox.showerror("Arquivo", str(e))
            return
        if not data:
            messagebox.showwarning("Arquivo", "Arquivo vazio")
            return
        if hex_start is not None and hex_start != addr:
            if messagebox.askyesno(
                "HEX",
                f"O HEX comeca em 0x{hex_start:08X}.\n"
                f"Usar esse endereco em vez de 0x{addr:08X}?",
            ):
                addr = hex_start
                self.ent_addr.delete(0, "end")
                self.ent_addr.insert(0, f"0x{addr:08X}")
        size = len(data)
        if not messagebox.askyesno(
            "Confirmar",
            f"Gravar {size} bytes ({size/1024:.1f} KiB) em 0x{addr:08X}?",
        ):
            return

        def task():
            self.log(f"Gravando {size} bytes em 0x{addr:08X}...")
            t0 = time.time()
            self.bl.write_memory(addr, data, progress=self._progress_cb)
            dt = time.time() - t0
            kbs = (size / 1024) / dt if dt else 0
            self.log(f"OK - Gravacao concluida em {dt:.1f}s ({kbs:.1f} KiB/s)")

        self._run_async(task)

    # ----- read memory -----
    def _read_mem(self):
        if not self._require_bl_ready():
            return
        try:
            addr = self._parse_addr(self.ent_addr.get())
            length = self._parse_addr(self.ent_rdlen.get())
        except ValueError:
            messagebox.showerror("Parametros",
                                 "Endereco ou tamanho invalido")
            return
        path = filedialog.asksaveasfilename(
            title="Salvar leitura como...",
            defaultextension=".bin",
            filetypes=[("Binario", "*.bin"), ("Todos", "*.*")],
        )
        if not path:
            return

        def task():
            self.log(f"Lendo {length} bytes de 0x{addr:08X}...")
            t0 = time.time()
            data = self.bl.read_memory(addr, length,
                                       progress=self._progress_cb)
            with open(path, "wb") as f:
                f.write(data)
            dt = time.time() - t0
            kbs = (len(data) / 1024) / dt if dt else 0
            self.log(f"OK - Lidos {len(data)} bytes em {dt:.1f}s "
                     f"({kbs:.1f} KiB/s) -> {path}")

        self._run_async(task)

    # ----- verify -----
    def _verify(self):
        if not self._require_bl_ready():
            return
        path = self.ent_file.get().strip()
        if not path or not os.path.isfile(path):
            messagebox.showwarning("Arquivo",
                                   "Selecione um arquivo .bin ou .hex valido")
            return
        try:
            addr = self._parse_addr(self.ent_addr.get())
        except ValueError:
            messagebox.showerror("Endereco", "Endereco invalido")
            return
        try:
            data, hex_start = parse_firmware_file(path)
        except Exception as e:
            messagebox.showerror("Arquivo", str(e))
            return
        if hex_start is not None:
            addr = hex_start

        def task():
            length = len(data)
            self.log(f"Verificando {length} bytes em 0x{addr:08X}...")
            read = self.bl.read_memory(addr, length,
                                       progress=self._progress_cb)
            mismatches = sum(1 for a, b in zip(read, data) if a != b)
            if mismatches == 0:
                self.log("OK - Verificacao OK, conteudo identico")
            else:
                self.log(f"FALHA - {mismatches} bytes diferentes")

        self._run_async(task)

    # ----- go -----
    def _go(self):
        if not self._require_bl_ready():
            return
        try:
            addr = self._parse_addr(self.ent_addr.get())
        except ValueError:
            messagebox.showerror("Endereco", "Endereco invalido")
            return

        def task():
            self.bl.go(addr)
            self.log("OK - Comando GO enviado; micro executando firmware")

        self._run_async(task)

    # ----- browse -----
    def _browse(self):
        path = filedialog.askopenfilename(
            title="Selecione firmware",
            filetypes=[
                ("Firmware", "*.bin *.hex"),
                ("Binario", "*.bin"),
                ("Intel HEX", "*.hex"),
                ("Todos", "*.*"),
            ],
        )
        if not path:
            return
        self.ent_file.delete(0, "end")
        self.ent_file.insert(0, path)
        if path.lower().endswith(".hex"):
            try:
                _, start = parse_hex(path)
                if start is not None:
                    self.ent_addr.delete(0, "end")
                    self.ent_addr.insert(0, f"0x{start:08X}")
                    self.log(
                        f"Endereco auto-detectado do HEX: 0x{start:08X}"
                    )
            except Exception as e:
                self.log(f"Aviso parse HEX: {e}")
        else:
            try:
                size = os.path.getsize(path)
                self.log(f"Arquivo BIN selecionado: {size} bytes")
            except OSError:
                pass

    # ----- util -----
    @staticmethod
    def _parse_addr(s):
        s = s.strip()
        if s.lower().startswith("0x"):
            return int(s, 16)
        return int(s)

    def _progress_cb(self, done, total):
        pct = (done / total * 100) if total else 0
        self.root.after(0,
                        lambda: self.progress.config(value=pct, maximum=100))

    def _on_close(self):
        try:
            if self.ser and self.ser.is_open:
                self.ser.close()
        except Exception:
            pass
        self.root.destroy()


def main():
    root = tk.Tk()
    try:
        style = ttk.Style()
        if "vista" in style.theme_names():
            style.theme_use("vista")
    except Exception:
        pass
    FlasherApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()
