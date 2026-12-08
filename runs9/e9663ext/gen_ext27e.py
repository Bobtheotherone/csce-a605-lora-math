"""Equality remainders of typed sub-cases (soundness of the translation credit, 2026-12-02 07:45).
A typed sub-case y_<nm> says: no instance of pattern k in which every other element e is older than OR EQUAL to the
youngest t ((ct(e,t) | e = t) for all e).  Its x-problem (gen_ext27 t) proves only the STRICT version (ct(e,t) for
all e).  The remainder e_<nm> is the sub-case restricted to "some e equals t"; y_<nm> follows from x_<nm> (with the
t-problems it cites) and e_<nm>.  The e-problem is the y-problem's conjecture with the disjunction (e1 = t | ...)
added; it is written on the same base as the y-problem (copied from SRC_DIR/y_<nm>.p).
  python3 gen_ext27e.py SRC_DIR OUT_DIR NAMES_FILE        (names y_<nm> or <nm>)
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path
GRP = re.compile(r"\(ct\(([A-Za-z0-9_]+),([A-Za-z0-9_]+)\) \| \1 = \2\)")


def remainder(conj_line):
    ms = list(GRP.finditer(conj_line))
    if not ms:
        return None
    t = ms[0].group(2)
    assert all(m.group(2) == t for m in ms), "mixed youngest"
    dis = "(" + " | ".join(f"{m.group(1)} = {t}" for m in ms) + ")"
    end = ms[-1].end()
    return conj_line[:end] + " & " + dis + conj_line[end:]


def main():
    src, out = Path(sys.argv[1]), Path(sys.argv[2]); out.mkdir(exist_ok=True)
    names = [l.strip() for l in Path(sys.argv[3]).read_text().splitlines() if l.strip()]
    idx, miss = [], []
    for n in names:
        nm = n[2:] if n.startswith(("y_", "x_")) else n
        f = src / f"y_{nm}.p"
        if not f.exists():
            miss.append(nm); continue
        lines = f.read_text().splitlines()
        out_lines = []
        for ln in lines:
            if ln.startswith(f"fof(y_{nm}, conjecture,"):
                r = remainder(ln)
                if r is None: raise SystemExit(f"no typing in {nm}")
                ln = r.replace(f"fof(y_{nm}, conjecture,", f"fof(e_{nm}, conjecture,", 1)
            out_lines.append(ln)
        out_lines[0] = out_lines[0] + f"  [equality remainder of y_{nm}: some element equals the youngest; gen_ext27e.py]"
        (out / f"e_{nm}.p").write_text("\n".join(out_lines) + "\n")
        idx.append(f"e_{nm}")
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print(len(idx), "e-problems;", len(miss), "missing y-files", miss[:3])


if __name__ == "__main__":
    main()
