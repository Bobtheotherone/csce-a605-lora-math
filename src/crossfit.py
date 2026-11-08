"""Cross-fit two-fold screen and gate-adapter training.

    python -m src.crossfit <candidate burst id>            # mirror the recipe on fold B, evaluate on fold A
    python -m src.crossfit <candidate burst id> --full     # also train the gate adapter on folds A+B

The candidate recipe is the chain of bursts ending at <id> (each trained on fold A).  The mirror re-runs the
same segments on fold B ('<id>x<k>' bursts) and evaluates the last one on the other fold.  The screen passes
iff BOTH directions clear the internal cross-fit bar of the track (state.json; written once, never lowered).
--full re-runs the segments on folds A+B ('<id>f<k>'); its spec.json is what goes to protected.gate."""
from __future__ import annotations

import json
import sys
from pathlib import Path

from .burst import LAB, STATE, run, summary

SETS = {"R": ("R:B", "R:A"), "F": ("F:B", "F:A"), "T": ("T", "T"), "R2": ("R2:B", "R2:A"), "T2": ("T2", "T2")}


def chain_of(bid: str) -> list:
    out = []
    while bid:
        sp = json.loads((LAB / "bursts" / "specs" / f"{bid}.json").read_text(encoding="utf-8-sig"))
        out.append(sp)
        bid = sp.get("parent")
    return out[::-1]


def mirror(bid: str, fold: str, tag: str, eval_sets: list, primary: str | None, caps: dict | None = None) -> dict:
    chain = chain_of(bid)
    prev = None
    res = None
    for k, sp in enumerate(chain):
        ns = json.loads(json.dumps(sp))
        ns["id"] = f"{bid}{tag}{k}"
        ns["parent"] = prev
        ns["train"]["fold"] = fold
        rp = LAB / "bursts" / "results" / f"{sp['id']}.json"
        if rp.exists():          # reproduce the recipe exactly: same number of steps per segment
            ns["train"]["steps"] = json.loads(rp.read_text())["train"]["steps_done"]
            ns["train"]["time_cap_s"] = 60
        last = k == len(chain) - 1
        ns["eval"] = {"sets": eval_sets if last else [], "n": {**sp.get("eval", {}).get("n", {}), **(caps or {})}}
        if primary:
            ns["eval"]["primary"] = primary
        ns["hypothesis"] = f"{tag}-mirror of {bid} (fold {fold}), segment {k + 1}/{len(chain)}"
        p = LAB / "bursts" / "specs" / f"{ns['id']}.json"
        p.write_text(json.dumps(ns, indent=1))
        res = run(str(p))
        print(summary(res), flush=True)
        prev = ns["id"]
    return res


def main(argv):
    bid = argv[0]
    full = "--full" in argv
    st = json.loads(STATE.read_text())
    sp = json.loads((LAB / "bursts" / "specs" / f"{bid}.json").read_text(encoding="utf-8-sig"))
    track = argv[argv.index("--track") + 1] if "--track" in argv else sp["track"]
    s_main, s_mirror = SETS[track]
    bar = st["tracks"][track]["crossfit_bar"]
    r0 = json.loads((LAB / "bursts" / "results" / f"{bid}.json").read_text())
    n_main = sp.get("eval", {}).get("n", {}).get(s_main)
    caps = {s_mirror: n_main} if n_main else {}
    rm = mirror(bid, "B", "x", [s_mirror], s_mirror, caps)
    g0 = r0["eval"][s_main]["vs_incumbent"]
    g1 = rm["eval"][s_mirror]["vs_incumbent"]
    ok = all(g["gain"] >= bar["gain"] and g["frac_pos"] >= bar["frac_pos"] for g in (g0, g1))
    out = {"candidate": bid, "track": track, "fold_A_to_B": {k: g0[k] for k in ("gain", "frac_pos", "q10")},
           "fold_B_to_A": {k: g1[k] for k in ("gain", "frac_pos", "q10")}, "bar": bar, "pass": ok}
    if ok and full:
        rf = mirror(bid, "AB", "f", ["T"] if track == "R" else [], None)
        out["gate_spec"] = str(LAB / "runs" / rf["id"] / "spec.json")
    (LAB / "bursts" / "results" / f"{bid}_crossfit.json").write_text(json.dumps(out, indent=1))
    print("CROSSFIT", "PASS" if ok else "fail", json.dumps(out))


if __name__ == "__main__":
    main(sys.argv[1:])
