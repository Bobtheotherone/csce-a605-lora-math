"""Learned premise selection for open typed sub-cases (agent-derived tool, 2026-12-02, clock ~09:52).

For an open sub-case y_L__<pattern><youngest>, the premise set is the union of the axioms USED by proved sub-cases of the
same member L with the same youngest-variable type (digits stripped); if fewer than MIN proofs exist in that group, the
union over all proved sub-cases of L; if L has none, the problem is copied unchanged.  Definitions (d_*), the order
axioms lt_*, s_new, s_undef and the conjecture are always kept.  Restricting premises cannot make a problem unsound:
a proof from a subset of the axioms is a proof from all of them.
  python3 premsel27.py SRC_DIR OUT_DIR OPEN_LIST MIN AXFILE...
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import collections
import re
import sys
from pathlib import Path


def norm(stem):
    n = re.sub(r"^(g\d+[a-z0-9]*|ga\d+[a-z0-9]*)_", "", stem)
    return n


def key(name):
    m = re.match(r"y_(\w+?)__(\d+)([A-Za-z]\w*)$", name)
    if not m:
        return None, None
    return m.group(1), re.sub(r"\d+$", "", m.group(3))


def main():
    src, out, openlist, mn = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], int(sys.argv[4])
    used_grp = collections.defaultdict(list)
    used_mem = collections.defaultdict(list)
    for f in sys.argv[5:]:
        for line in Path(f).read_text().splitlines():
            q = line.split(" ")
            if len(q) < 3 or q[1] != "Theorem":
                continue
            n = norm(q[0])
            if not n.startswith("y_"):
                continue
            ax = {a for a in q[2].split(",") if a and not a.startswith("y_")}
            if any(a.startswith(("i_ct_l2v", "l1_lx_rtwa")) or a == "i_ct_l2" for a in ax):
                continue
            L, t = key(n)
            if L is None:
                continue
            used_grp[(L, t)].append(ax)
            used_mem[L].append(ax)
    out.mkdir(exist_ok=True)
    names = [l.strip() for l in open(openlist) if l.strip()]
    stats = collections.Counter()
    idx = []
    for n in names:
        p = src / f"{n}.p"
        if not p.exists():
            stats["missing"] += 1
            continue
        L, t = key(n)
        sets = used_grp.get((L, t), [])
        lvl = "group"
        if len(sets) < mn:
            sets, lvl = used_mem.get(L, []), "member"
        if not sets:
            keep = None
            lvl = "none"
        else:
            keep = set().union(*sets)
        stats[lvl] += 1
        lines = []
        nk = 0
        for line in p.read_text().splitlines(keepends=True):
            m = re.match(r"fof\(([A-Za-z0-9_]+),\s*([a-z_]+),", line)
            if not m or keep is None:
                lines.append(line)
                continue
            nm, role = m.group(1), m.group(2)
            if role == "conjecture" or nm.startswith(("d_", "lt_")) or nm in ("s_new", "s_undef") or nm in keep:
                lines.append(line)
                nk += 1
        if lines and lines[0].startswith("%"):
            lines[0] = lines[0].rstrip("\n") + f" [premises: learned from proved siblings ({lvl})]\n"
        (out / f"{n}.p").write_text("".join(lines))
        stats["kept_total"] += nk
        idx.append(n)
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print(dict(stats), "avg formulas kept:", round(stats["kept_total"] / max(1, len(idx)), 1))


if __name__ == "__main__":
    main()
