"""p9.wdev_table: the development validation table of a wcheck run against D3's stored dev stage C.
  python -m p9.wdev_table runs9/wcheck/dev_v1.jsonl
Rows: D3's kind x clause6's stored verdict x wcheck's verdict; alarms; survivors by program and by how decided their
bounded evidence (stage B) is.  Reads stored files only."""
import collections
import json
import sys
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]


def rj(p):
    return [json.loads(l) for l in Path(p).read_text(encoding="utf-8").splitlines() if l.strip()]


def main(run):
    d = LAB / "runs8" / "swarm" / "D3" / "dev"
    U = json.loads((d / "universe.json").read_text())
    P = {p["pid"]: p for p in json.loads((d / "programs.json").read_text())["programs"]}
    old = {(r["pid"], r["ol"]): r for r in rj(d / "stageC.jsonl")}
    bver = {(rec["pid"], r["ol"]): r for rec in rj(d / "stageB.jsonl") for r in rec["results"]}
    new = {(r["pid"], r["ol"]): r for r in rj(LAB / run) if "pid" in r}

    def status(ol):
        c = U["columns"][U["olaws"][ol]["col"]]
        return "+".join(sorted({a["status"] for a in c["alps"]}) or ["other"])

    def ev(k):
        b = bver.get(k)
        if b is None:
            return "-"
        return "decided" if b["unknown"] == 0 else "all-unknown" if b["unknown"] == b["tested"] else "partial"
    tab = collections.Counter()
    for k, r in new.items():
        tab[(r["kind"], str(old[k]["accepted"]), str(r["accepted"]))] += 1
    print(f"{'D3 kind':16} {'clause6':>8} {'wcheck':>8} {'pairs':>6}")
    for (kind, o, n), v in sorted(tab.items()):
        print(f"{kind:16} {o:>8} {n:>8} {v:6d}")
    alarms = [r for k, r in new.items() if r["accepted"] is True and
              (r["kind"] in ("cross", "trivial-sample") or "TRIVIAL" in status(r["ol"]))]
    print(f"\nALARMS (accepted cross / trivial-sample / TRIVIAL-column pairs): {len(alarms)}")
    for r in alarms:
        print("   ", r["pid"], r["kind"], status(r["ol"]), r["law"])
    lost = [r for k, r in new.items() if old[k]["accepted"] is True and r["accepted"] is not True]
    print(f"clause6 acceptances not kept: {len(lost)}")
    for r in lost:
        print("   ", r["pid"], r["kind"], r["law"], "|", r["info"][:80])
    surv = [(k, r) for k, r in new.items() if r["kind"] == "survivor" and old[k]["accepted"] is not True]
    print(f"\nsurvivors clause6 rejected: {len(surv)}; wcheck accepts {sum(r['accepted'] is True for _, r in surv)}")
    t2 = collections.Counter((ev(k), status(r["ol"]), str(r["accepted"])) for k, r in surv)
    print(f"{'stage-B evidence':16} {'column':18} {'wcheck':>8} {'pairs':>6}")
    for key, v in sorted(t2.items()):
        print(f"{key[0]:16} {key[1]:18} {key[2]:>8} {v:6d}")
    t3 = collections.defaultdict(lambda: [0, 0])
    for k, r in surv:
        t3[r["pid"]][0] += 1
        t3[r["pid"]][1] += r["accepted"] is True
    print("\nper program: survivors / accepted / program")
    for pid, (n, a) in sorted(t3.items()):
        print(f"  {pid} {n:3d} {a:3d}   {P[pid]['text']}")
    print("\nsurvivors still not accepted:")
    for k, r in sorted(surv):
        if r["accepted"] is not True:
            print(f"  {r['pid']} [{ev(k):11}] [{status(r['ol']):16}] {r['law']:48} | {r['info'][:60]}")


if __name__ == "__main__":
    main(sys.argv[1])
