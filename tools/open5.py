"""Phase 5: the ONE pre-registered opening of the O-ledger (PHASE5_PLAN §5), followed by automatic re-verification
of every hit.  Run only at the opening point; log the clock time in NOTEBOOK.md before running.

For each hit: recompute the certified system from its provenance (target law, hint, ordering), re-check convergence,
joinability of the target law and of the O-law, export a certificate for the independent checker, and apply the
closure tau0 (is the O-law already joinable in the partial completion of the target law ALONE? then: corollary).
Output: runs5/oledger_opened.json (+ certificates under runs5/certs/).
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

from protected.phase5 import observe5
from protected.phase5.terms5 import parse_law, show_law
from protected.phase5.rewrite5 import complete, check_convergent, joinable, Rewriter, ORDERS
from protected.phase5.accept5 import LIMITS
from protected.phase5 import cert5

TOKEN = "phase5-open-O-ledger"


def tau0(target, olaw, order):
    """Closure: partial completion of the target law alone (frozen limits); O-law joinable there -> corollary."""
    res = complete([target], order, **LIMITS)
    rw = Rewriter(res.rules, res.eqs, ORDERS[order])
    try:
        return rw.nf(olaw[0]) == rw.nf(olaw[1]), res.status
    except Exception as e:  # noqa: BLE001  (RewriteLimit/RecursionError: not shown joinable)
        return False, f"{res.status}; {e!r}"


def _law_texts():
    """Provenance stores the class key; the hint was applied to the pool's own law text (x = T form)."""
    d = {}
    for p in Path("runs5/pools").glob("*.json"):
        for r in json.loads(p.read_text())["laws"]:
            d[r["key"]] = r["law"]
    return d


def main():
    entries = observe5.open_ledger(TOKEN)
    olaws = observe5.o_laws()
    texts = _law_texts()
    out = []
    Path("runs5/certs").mkdir(parents=True, exist_ok=True)
    for n, e in enumerate(entries):
        if e.get("corrupt"):
            out.append(e)
            continue
        prov = e["prov"]
        for name, tier, what in e["hits"]:
            rec = {"o_entry": name, "tier": tier, "what": what, "prov": prov}
            if prov.get("kind") == "trs" and name in olaws:
                target = parse_law(prov.get("law_text") or texts.get(prov["law"], prov["law"]))
                hint = [parse_law(prov["hint"])] if prov.get("hint") else []
                o = prov["order"]
                res = complete([target] + hint, o, **LIMITS)
                ok, msg = (False, res.status)
                if res.status == "CONVERGENT":
                    ok, msg = check_convergent(res.rules, res.eqs, o)
                olaw = olaws[name][1]
                rec.update(recomputed=res.status, check=ok, check_msg=msg,
                           target_joinable=ok and joinable(res.rules, res.eqs, target, o),
                           olaw_joinable=ok and joinable(res.rules, res.eqs, olaw, o),
                           nrules=len(res.rules), neqs=len(res.eqs), nconst=res.nconst)
                cpath = Path(f"runs5/certs/hit{n}_{name}.json")
                cert5.dump(cpath, cert5.export(res.rules, res.eqs, o, olaw, [target]))
                rec["cert"] = str(cpath)
                ind = Path("tools/indep_check5.py")
                if ind.exists():
                    r = subprocess.run([sys.executable, str(ind), str(cpath), "--allow-var-rhs"], capture_output=True,
                                       text=True, timeout=3600)
                    rec["independent"] = r.stdout.strip()[-2000:] or r.stderr.strip()[-500:]
                cor, st = tau0(target, olaw, o)
                rec["tau0_corollary"] = cor
                rec["tau0_status"] = st
            out.append(rec)
    Path("runs5/oledger_opened.json").write_text(json.dumps({"n_lines": len(entries), "hits": out}, indent=1,
                                                             default=str))
    print(json.dumps({"n_lines": len(entries), "n_hits": len(out)}, indent=1))
    for r in out:
        print({k: r.get(k) for k in ("o_entry", "tier", "what", "check", "olaw_joinable", "tau0_corollary")},
              r.get("prov", {}).get("arm"), r.get("prov", {}).get("law"), r.get("prov", {}).get("hint"))


if __name__ == "__main__":
    main()
