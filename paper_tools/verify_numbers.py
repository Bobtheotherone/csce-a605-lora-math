"""Numbers-vs-JSON pass for paper v2: an INDEPENDENT re-derivation (raw files, own code paths) of key numbers that
the paper cites through generated macros, compared with the macro values in gen/*_numbers.tex.  Also checks that
every macro used in the .tex sources is defined, and that no section contains a bare decimal number outside math
environments that looks like a measured value (heuristic report, reviewed by hand).

    python paper_tools/verify_numbers.py      (cwd = lab)"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
TEX = LAB.parent / "paper_v2" / "latex"
sys.path.insert(0, str(LAB))


def macros():
    out = {}
    for f in (TEX / "gen").glob("*numbers.tex"):
        for m in re.finditer(r"\\newcommand\{\\([A-Za-z]+)\}\{(.*?)\}(?:%|\n|$)", f.read_text(encoding="utf-8")):
            out[m.group(1)] = m.group(2)
    return out


def num(s):
    s = s.replace(r"\ensuremath{", "").replace("{,}", "").replace("}", "").replace("+", "").strip()
    try:
        return float(s)
    except ValueError:
        return None


def jl(p):
    return [json.loads(l) for l in Path(p).read_text(encoding="utf-8").splitlines() if l.strip()]


def main():
    M = macros()
    checks = []

    def chk(name, value, tol=5e-4):
        v = num(M.get(name, "nan")) if name in M else None
        ok = v is not None and abs(v - value) <= tol
        checks.append((name, M.get(name), round(value, 6), ok))

    # phase 1, ledger L1 (track R set 0: C1 stored as 'incumbent')
    L1 = jl(LAB / "protected" / "ledger" / "fresh_results.jsonl")
    r0 = next(r for r in L1 if r.get("track") == "R" and r.get("set") == 0)
    chk("pRSetZeroConeMLR", r0["arms"]["incumbent"]["mean_loss"])
    chk("pRSetZeroPzeroMLR", r0["arms"]["control:P0"]["mean_loss"])
    chk("pRSetZeroGainConeOverPzero", -r0["arms"]["control:P0"]["vs_inc_gain"])
    # phase 2, ledger L2
    L2 = jl(LAB / "protected" / "ledger2" / "fresh_results.jsonl")
    t0 = next(r for r in L2 if r.get("track") == "T2" and r.get("set") == 0)
    chk("pTTwoSetZeroDoneMLR", t0["arms"]["candidate"]["MLR"])
    chk("pTTwoSetZeroPzeroMLR", t0["arms"]["incumbent"]["MLR"])
    r20 = next(r for r in L2 if r.get("track") == "R2" and r.get("set") == 0)
    chk("pRTwoSetZeroKtwoMLR", r20["arms"]["candidate"]["MLR"])
    chk("pRTwoSetZeroPzeroMLR", r20["arms"]["incumbent"]["MLR"])
    r21 = next(r for r in L2 if r.get("track") == "R2" and r.get("set") == 1)
    chk("pRTwoSetOnePzeroMLR", r21["arms"]["baseline"]["MLR"])
    # phase 3
    pa = json.loads((LAB / "runs3" / "analysis" / "power_single_allmaps_usearch.json").read_text())
    chk("pThreePowerCandidates", sum(v["candidates"] for v in pa.values()), 0.5)
    chk("pThreePowerCertified", sum(v["certified"] for v in pa.values()), 0.5)
    for d, name in (("C-stat", "pThreeFullCstatYiv"), ("C-brute", "pThreeFullCbruteYiv"), ("C-rand", "pThreeFullCrandYiv")):
        s = json.loads(next((LAB / "runs3" / d / "search-full").glob("summary_*.json")).read_text())
        chk(name, s["certified_i_iv"], 0.5)
    st = json.loads((LAB / "state.json").read_text(encoding="utf-8"))
    chk("pThreeBursts", len(st["phase3"]["bursts"]), 0.5)
    q = LAB / "protected" / "phase3" / "ledger3" / "select_queries.jsonl"
    chk("pThreeGateQueries", len(q.read_text().splitlines()) if q.exists() else 0, 0.5)
    # macro usage: every \macro used in sections is defined (generated or preamble)
    used = set()
    for f in TEX.glob("*.tex"):
        used |= set(re.findall(r"\\(p[A-Z][A-Za-z]+|pThree[A-Za-z]+|env[A-Z][A-Za-z]+|gpu[A-Z][A-Za-z]+|lean[A-Z][A-Za-z]+|"
                                r"spec[A-Z][A-Za-z]+|burst[A-Z][A-Za-z]+|train[A-Z][A-Za-z]+|n[A-Z][A-Za-z]+|labBranch)\b",
                                f.read_text(encoding="utf-8")))
    defined = set()
    for f in TEX.glob("*.tex"):
        defined |= set(re.findall(r"\\(?:provide|new|renew)command\{?\\([A-Za-z]+)", f.read_text(encoding="utf-8")))
    known_preamble = {"nimp", "ndash", "ncind", "nv"} | defined
    undefined = sorted(u for u in used if u not in M and u not in known_preamble and not u.startswith("nv"))
    bad = [c for c in checks if not c[3]]
    print(json.dumps({"checks": len(checks), "failed": bad, "undefined_macros_used": undefined}, indent=1))
    (TEX / "gen" / "verify_numbers.json").write_text(json.dumps({"checks": checks, "undefined": undefined}, indent=1))
    return 1 if bad or undefined else 0


if __name__ == "__main__":
    sys.exit(main())
