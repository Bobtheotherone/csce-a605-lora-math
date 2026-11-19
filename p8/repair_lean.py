"""Phase 8: kernel replay of the repairs that settle an open entry (2026-11-19).

For every open law with an exact repair on record (runs8/repair/land_open*.jsonl, or the wins of an adapter run) that
was not settled before, p8.leanmodel9 writes the term model of the completed system of {law, g} and the Lean kernel
checks the law in it (four rule priorities are tried).  This is the replay of a certificate found by a control or by
an adapter; this module writes no rule.
  python -m p8.repair_lean run [--source land_open] [--all]   -> runs8/repair/open_lean.json
  python -m p8.repair_lean table
"""
from __future__ import annotations

import argparse
import json
import sys

from p8 import common as K
from p8 import harvest9
from p8 import leanmodel9

OUT = K.LAB / "runs8" / "repair"
ORDERS = ("given", "small", "big", "rev")


def repairs(source: str) -> list:
    """[{id, law, g, cls}] every repaired open law of a land file (first hit of every class) or of a wins file"""
    f = OUT / f"{source}.jsonl"
    out = []
    if f.exists():
        for x in f.read_text().splitlines():
            r = json.loads(x)
            for c, v in r.get("classes", {}).items():
                if v["hit"]:
                    out.append({"id": r["id"], "law": r["law"], "g": v["hit"]["g"], "cls": c, "rules": len(v["hit"]["rules"])})
    else:
        for w in json.loads((OUT / source / "wins.json").read_text()):
            out.append({"id": w["id"], "law": w["law"], "g": w["g"], "cls": "adapter:" + source, "rules": len(w["rules"] or [])})
    return out


def cmd_run(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    kn = {(n, str(j)) for (n, j) in harvest9.known()}
    of = OUT / "open_lean.json"
    res = json.loads(of.read_text()) if of.exists() else {}
    for r in repairs(a.source):
        s, j = r["id"].split(":")
        if (s, j) in kn and not a.all:
            continue
        key = r["id"] + "|" + r["g"]
        if key in res and (res[key]["ok"] or not a.retry):
            continue
        best = None
        for order in ORDERS:
            leanmodel9.ORDER["name"] = order
            rec = leanmodel9.check(r["law"], timeout=a.timeout, extra=(r["g"],))
            rec["order"] = order
            best = rec
            if rec["ok"]:
                break
            if str(rec.get("why", "")).startswith("unsupported: the completion"):
                break
        res[key] = {"id": r["id"], "law": r["law"], "g": r["g"], "cls": r["cls"], "ok": best["ok"], "order": best["order"],
                    "file": best.get("file"), "sha256": best.get("sha256"), "axioms": best.get("axioms"), "rules": best.get("rules"),
                    "splits": best.get("splits"), "secs": best.get("secs"), "why": best.get("why")}
        of.write_text(json.dumps(res, indent=1))
        K.log(f"{r['id']:<18}{'KERNEL OK' if best['ok'] else 'no certificate':<16}[{r['cls']}] rules {best.get('rules')} splits {best.get('splits')} "
              f"{best.get('secs')} s {'' if best['ok'] else str(best.get('why'))[:120]}")
    return cmd_table(a)


def cmd_l3(a):
    """every NEW open entry of runs8/repair/l3.json (it holds, by normal forms, in a repair system made for its own law
    or for another law): the term model of that system with the entry as the theorem.  The entry or its mirror image
    is tried (the mirror image holding means the entry holds in the opposite magma)."""
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    from protected.phase5.terms5 import show_law
    from p8 import cone9
    opens = cone9.open_sets()
    rows = [r for r in json.loads((OUT / "l3.json").read_text())["rows"] if not r["before"]]
    of = OUT / "open_lean_l3.json"
    res = json.loads(of.read_text()) if of.exists() else {}
    for r in rows:
        key = f"{r['set']}:{r['open_id']}"
        if key in res and (res[key]["ok"] or not a.retry):
            continue
        B = opens[r["set"]][r["open_id"]] if r["open_id"] in opens[r["set"]] else opens[r["set"]][int(r["open_id"])]
        best = None
        leanmodel9.THEOREM_ONLY["on"] = True       # the model is the system on record; the entry is only the theorem
        for side, law in (("entry", show_law(B)), ("mirror", show_law((B[0], leanmodel9.mirror(B[1]))))):
            for order in ORDERS:
                leanmodel9.ORDER["name"] = order
                rec = leanmodel9.check(law, timeout=a.timeout, extra=tuple(r["smallest"]))
                rec["order"], rec["side"] = order, side
                if best is None or rec["ok"]:
                    best = rec
                if rec["ok"] or str(rec.get("why", "")).startswith("unsupported: the completion"):
                    break                                  # another rule priority can still give a model
            if best["ok"]:
                break
        res[key] = {"id": key, "ok": best["ok"], "side": best["side"], "order": best["order"], "system": r["smallest"],
                    "made_for": r["made_for"], "own_target": r["own_target"], "by": r["by"], "file": best.get("file"),
                    "sha256": best.get("sha256"), "axioms": best.get("axioms"), "rules": best.get("rules"), "splits": best.get("splits"),
                    "secs": best.get("secs"), "why": best.get("why")}
        of.write_text(json.dumps(res, indent=1))
        K.log(f"{key:<18}{'KERNEL OK' if best['ok'] else 'no certificate':<16}{best['side']:<7} rules {best.get('rules')} splits {best.get('splits')} "
              f"{best.get('secs')} s {'' if best['ok'] else str(best.get('why'))[:110]}")
    ok = sum(1 for v in res.values() if v["ok"])
    print(f"NEW open entries put to the kernel: {len(res)}; with a kernel certificate: {ok}; exact only: {len(res) - ok}")
    return 0


def cmd_table(a):
    of = OUT / "open_lean.json"
    if not of.exists():
        return 0
    res = json.loads(of.read_text())
    ids = sorted({v["id"] for v in res.values()})
    ok = sorted({v["id"] for v in res.values() if v["ok"]})
    print(f"open entries with a repair put to the kernel: {len(ids)}; with a kernel certificate: {len(ok)}")
    for i in ids:
        vs = [v for v in res.values() if v["id"] == i]
        v = next((x for x in vs if x["ok"]), vs[0])
        print(f"  {i:<18}{'KERNEL' if v['ok'] else 'exact only':<12}{v['cls']:<8} rules {v['rules']} splits {v['splits']} file {v['file'] if v['ok'] else '-'}"
              + ("" if v["ok"] else f"   ({str(v['why'])[:90]})"))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "table", "l3"])
    ap.add_argument("--source", default="land_open")
    ap.add_argument("--all", action="store_true", help="also the entries settled before")
    ap.add_argument("--retry", action="store_true")
    ap.add_argument("--timeout", type=int, default=300)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
