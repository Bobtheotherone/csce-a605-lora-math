"""Phase 8 shared helpers: power check, low priority, clock, the target firewall, non-target law pools."""
from __future__ import annotations

import ctypes
import hashlib
import json
import time
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import class_key, parse_law

LAB = Path(__file__).resolve().parents[1]
OPEN_LIST = LAB / "research" / "hunt_open_list.json"
OPEN_LIST_SHA = "f58e653d00253ea2bc47ffd4333aeed68c8fba31ce8c559357ddcf379542fa63"


def now() -> str:
    return time.strftime("%Y-%m-%d %H:%M:%S")


def log(*a):
    print(time.strftime("%H:%M:%S"), *a, flush=True)


class _SPS(ctypes.Structure):
    _fields_ = [("ACLineStatus", ctypes.c_byte), ("BatteryFlag", ctypes.c_byte), ("BatteryLifePercent", ctypes.c_byte),
                ("SystemStatusFlag", ctypes.c_byte), ("BatteryLifeTime", ctypes.c_ulong),
                ("BatteryFullLifeTime", ctypes.c_ulong)]


WINDOWS = hasattr(ctypes, "windll")


def on_ac() -> bool:
    """The power rule is about the lab laptop.  On another machine (2026-11-17: the mains-powered Linux workstation)
    there is no battery to protect and this returns True."""
    if not WINDOWS:
        return True
    s = _SPS()
    if not ctypes.windll.kernel32.GetSystemPowerStatus(ctypes.byref(s)):
        return False
    return s.ACLineStatus == 1


def low_priority():
    """BELOW_NORMAL for this process (children started afterwards inherit it)."""
    if not WINDOWS:
        return
    k = ctypes.windll.kernel32
    k.GetCurrentProcess.restype = ctypes.c_void_p
    k.SetPriorityClass.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
    k.SetPriorityClass(k.GetCurrentProcess(), 0x00004000)


def high_priority():
    """HIGH for this process: the Python thread that feeds the GPU.  On this 6P+8E+2LPE machine, with the prover
    workers busy, a normal-priority sampling loop ran on slow cores and the GPU sat at 25-35 % (2026-11-16 23:47);
    with HIGH it ran at 75-80 %.  It is the priority of our own process, not a system setting."""
    if not WINDOWS:
        return
    k = ctypes.windll.kernel32
    k.GetCurrentProcess.restype = ctypes.c_void_p
    k.SetPriorityClass.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
    k.SetPriorityClass(k.GetCurrentProcess(), 0x00000080)


def sha_file(p) -> str:
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def key(law) -> str:
    return str(class_key(law))


def open_list() -> dict:
    assert sha_file(OPEN_LIST) == OPEN_LIST_SHA, "the frozen open list changed"
    return json.loads(OPEN_LIST.read_text())


def firewall_keys() -> set:
    """Duality-class keys that must never appear in training data or in development probes: every entry of the
    frozen open list (targets or not), every listed order-five law except the ten public Austin laws of Table 20.1
    (this includes the 32 calibration laws), and the ladder's ALPS proven-Austin units (known-answer test set)."""
    bad = {key(parse_law(e["law"])) for e in open_list()["entries"]}
    bad |= {key(parse_law(s)) for k, s in record5.all_order5_listed().items() if k not in record5.KNOWN_AUSTIN_10}
    uf = LAB / "runs7s0" / "units_alps.json"
    if uf.exists():
        for u in json.loads(uf.read_text())["units"]:
            bad |= {key(parse_law(t)) for t in u["laws"].values()}
    return bad


def dev_laws(split="train", status=("HARD",)) -> list:
    """Generated non-target laws from the phase-5 development pools (never open or calibration), firewall applied.
    Returns [(pool, law_text)] in a fixed order."""
    bad = firewall_keys()
    out, seen = [], set()
    for p in ("runs5/pools/dev_o6.json", "runs5/pools/dev_o7.json"):
        for r in json.loads((LAB / p).read_text())["laws"]:
            if r["split"] == split and r["status"] in status:
                k = key(parse_law(r["law"]))
                if k in bad or k in seen:
                    continue
                seen.add(k)
                out.append((Path(p).stem, r["law"]))
    return out
