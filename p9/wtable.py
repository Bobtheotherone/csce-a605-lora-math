"""p9.wtable: validation table of a wcheck run on D3's stage-C pairs of a universe (stored files only).
  python -m p9.wtable <universe> <run file>
Rows: D3's kind x clause6's stored verdict x wcheck's verdict; alarms (an accepted cross pair, an accepted
trivial-sample pair, an accepted pair on a column ALPS lists as TRIVIAL); survivors by how decided their stage-B
evidence is and by the status of their column."""
import collections
import json
import sys
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]


def rj(p):
    return [json.loads(l) for l in Path(p).read_text(encoding="utf-8").splitlines() if l.strip()]


def main(universe, run):
    d = LAB / "runs8" / "swarm" / "D3" / universe
    U = json.loads((d / "universe.json").read_text())
    old = {(r["pid"], r["ol"]): r for r in rj(d / "stageC.jsonl")}
    bver = {(rec["pid"], r["ol"]): r for rec in rj(d / "stageB.jsonl") for r in rec["results"]}
    new = {(r["pid"], r["ol"]): r for r in rj(LAB / run) if "pid" in r}

    def col(ol):
        return U["columns"][U["olaws"][ol]["col"]]

    def status(ol):
        c = col(ol)
        s = "+".join(sorted({a["status"] for a in c["alps"]}) or ["-"])
        return s

    def is_open(ol):
        c = col(ol)
        return bool(c["hunt"] or c["open_all"])

    def ev(k):
        b = bver.get(k)
        if b is None:
            return "-"
        return "decided" if b["unknown"] == 0 else "all-unknown" if b["unknown"] == b["tested"] else "partial"
    tab = collections.Counter()
    for k, r in new.items():
        o = old.get(k)
        tab[(r["kind"], str(o["accepted"]) if o else "-", str(r["accepted"]))] += 1
    print(f"{'D3 kind':16} {'clause6':>8} {'wcheck':>8} {'pairs':>6}")
    for (kind, o, n), v in sorted(tab.items()):
        print(f"{kind:16} {o:>8} {n:>8} {v:6d}")
    alarms = [r for k, r in new.items() if r["accepted"] is True and
              (r["kind"] in ("cross", "trivial-sample") or "TRIVIAL" in status(r["ol"]))]
    print(f"\nALARMS (accepted cross / trivial-sample / TRIVIAL-column pairs): {len(alarms)}")
    for r in alarms[:20]:
        print("   ", r["pid"], r["kind"], status(r["ol"]), r["law"])
    lost = [r for k, r in new.items() if k in old and old[k]["accepted"] is True and r["accepted"] is not True]
    print(f"clause6 acceptances not kept: {len(lost)}")
    surv = [(k, r) for k, r in new.items() if r["kind"].startswith(("survivor", "lead"))
            and not (k in old and old[k]["accepted"] is True)]
    print(f"\nnon-instance survivors / leads: {len(surv)}; wcheck accepts {sum(r['accepted'] is True for _, r in surv)}")
    t2 = collections.Counter((ev(k), status(r["ol"]), "open" if is_open(r["ol"]) else "not-open", str(r["accepted"]))
                             for k, r in surv)
    print(f"{'stage-B evidence':16} {'ALPS status of the column':30} {'list':9} {'wcheck':>8} {'pairs':>6}")
    for key, v in sorted(t2.items()):
        print(f"{key[0]:16} {key[1]:30} {key[2]:9} {key[3]:>8} {v:6d}")
    t3 = collections.Counter((ev(k), str(r["accepted"])) for k, r in surv)
    print("\nby evidence only:")
    for key, v in sorted(t3.items()):
        print(f"  {key[0]:12} wcheck {key[1]:>5}: {v}")
    tt = collections.Counter(r["info"].split(":")[0][:30] for _, r in surv if r["accepted"] is not True)
    print("not accepted, by reason:", dict(tt))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
