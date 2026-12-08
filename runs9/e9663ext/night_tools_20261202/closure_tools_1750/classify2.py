"""classify2.py: pre-image classification of generic cases against ALL known invariants, with the axiom list a
REDUCED-BASE proof needs (2026-12-02 ~13:35; agent-derived diagnostic, successor of classify_open.py).

Why: the open Q-cases of round g28q have Lq-instances as pre-images, yet failed at 60 s on the 250-axiom base; the same
case on 23 formulas (step model, definitions, Lq) was proved in 0.9 s. So a case whose pre-images are all excluded
should be proved on exactly the axioms that exclude them. classify_open.py also lacked the families uyy, Zcode, ZFrt,
rtwb, upb (pre.FAMS2 has 9 of 13), so some cases it called OPEN may be excluded already.

Known patterns (name -> axiom):
  pre.BASE_PATTERNS          statics, C1*, S1, K2, K3, P3, FV2, RR*, Xfv*, UfvMin, K2Score   (AX_OF below)
  <F>T.<k>                   every DNF conjunct of the 13 families WITHOUT extra literals, read from the g28d problem
                             files (they were generated from the base axioms i_st_<F>T)       -> i_st_<F>T
  aQb.<k>                    pre.family("aQb")                                                  -> i_st_aQb
  Lq_<v>                     the 12 variants of lq_variants.txt                                 -> i_st_Lq_<v>
Per case (conjecture ![..]: ~(p2-atoms & V = w & others != w [& extra literals]); extra literals are dropped, which
only strengthens the claim):
  no position ("now")  -> the case's own invariant (pre-state instance), via lem_p2old
  post-state age pruning (ct_noage2/rl/x at w) -> PRUNED (hint lemmas)
  else every pre-image gets its SMALLEST subsuming pattern; none -> OPEN.
TSV: case, n_pre, n_open, axioms, first_open
  python3 classify2.py G28D_DIR LQ_FILE OUT.tsv CASE.p ... | @LIST (a file of .p paths)
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
import time
from pathlib import Path

import pre
import injnorm as IN

AX_OF = {"nolfp": "i_nolfp", "noidem": "i_noidem", "nosemi": "i_nosemi", "noxxx": "i_noxxx", "noswap": "i_noswap",
         "fixfv": "i_noswap", "C1": "i_st_C1", "C1b": "i_st_C1b", "C1c": "i_st_C1c", "C1d": "i_st_C1d",
         "S1": "i_st_S1", "K2": "i_st_K2", "K3": "i_st_K3", "P3": "i_st_P3", "fv2cyc": "i_st_FV2",
         "Ufv_min": "i_st_UfvMin", "K2S_noZ": "i_st_K2Score",
         "RRrr": "i_st_RRrr", "RRru": "i_st_RRru", "RRur": "i_st_RRur", "RRuu": "i_st_RRuu",
         "Xfvr": "i_st_Xfvr", "Xfvu": "i_st_Xfvu"}


PND = "__PND"


def parse_case(txt, with_pend=False):
    """positive p2-atoms, the position variable, extra literals; with_pend: also the pending pairs of
    '~(?[UV]: p2(X,Y,UV))' literals (pending-core preservation cases), which are then not counted as extra"""
    m = re.search(r"conjecture, !\[[^\]]*\]: ~\((.*)\)\)\.\s*$", txt, re.S)
    lits = [x.strip() for x in m.group(1).split(" & ")]
    atoms, pos, extra, pend = [], None, [], []
    for L in lits:
        a = re.fullmatch(r"p2\((\w+),(\w+),(\w+)\)", L)
        u = re.fullmatch(r"~\(\?\[UV\]: p2\((\w+),(\w+),UV\)\)", L)
        if a:
            atoms.append(a.groups())
        elif u:
            pend.append(u.groups())
        elif re.fullmatch(r"\w+ = w", L):
            pos = L.split()[0]
        elif not re.fullmatch(r"\w+ != w", L):
            extra.append(L)
    if with_pend:
        return atoms, pos, extra, pend
    return atoms, pos, extra + [f"~(?[UV]: p2({x},{y},UV))" for x, y in pend]


def known(g28d, lqfile, F):
    out = {}                                    # name -> (atoms, axiom)
    for k, v in pre.BASE_PATTERNS.items():
        if k in AX_OF:
            r = pre.normalize(v)
            if r is not None:
                out[k] = (r, AX_OF[k], [])
    nfam = 0
    for f in sorted(Path(g28d).glob("d_st_*T_*__gnow.p")):
        m = re.fullmatch(r"d_st_(\w+T)_(\d+)__gnow", f.stem)
        atoms, _, extra = parse_case(f.read_text())
        if extra:
            continue
        r = pre.normalize(atoms)
        if r is not None:
            out[f"{m.group(1)}.{m.group(2)}"] = (r, f"i_st_{m.group(1)}", [])
            nfam += 1
    for i, c in enumerate(pre.family("aQb", F)):
        r = pre.normalize(c)
        if r is not None:
            out[f"aQb.{i}"] = (r, "i_st_aQb", [])
    lines = []
    for fpath in lqfile.split(","):          # comma-separated spec files ('NAME: x*y=z, ...' per line)
        lines += Path(fpath).read_text().splitlines()
    for line in lines:
        if ":" in line:
            n, body = line.split(":", 1)
            mm = re.fullmatch(r"\s*(\w+)\s*(?:\[([^\]]*)\])?\s*", n)
            n = mm.group(1)
            und = [tuple(q.split(".")) for q in (mm.group(2) or "").split(",") if q.strip()]
            atoms = []
            for a in body.split(","):
                lhs, z = a.strip().split("=")
                x, y = lhs.split("*")
                atoms.append((x.strip(), y.strip(), z.strip()))
            r = pre.normalize(atoms)
            if r is not None:
                out[n] = (r, f"i_st_{n}", und)
    print(f"# known patterns: {len(out)} ({nfam} family conjuncts)", file=sys.stderr)
    return out


def covers(entry, D, Dpend):
    """the known pattern maps into pre-image D; a pending pattern's pairs must land on pending pairs of D"""
    atoms, _, und = entry
    if und:
        acc = lambda e: all((e.get(x), e.get(y)) in Dpend for x, y in und)
        return pre.match(pre.pat_struct(D), list(atoms), accept=acc) is not None
    return pre.subsumes(atoms, D)


def preimages_pend(P, pos, pend, F):
    """pre-images of P at {pos} with the case's pending pairs tracked by marker atoms X*Y=__PND; returns a list of
    (D, Dpend). A marker that gets merged (pair defined) or lands on ($a,$b) (the current pair) makes that
    pre-image vacuous; pre.normalize already drops pre-images where $a*$b is defined."""
    marks = [(x, y, f"{PND}{i}") for i, (x, y) in enumerate(pend) if pos not in (x, y)]
    out = []
    for D in pre.preimage(pre.normalize(list(P) + marks) or (), {pos}, F) if marks else \
            [(d) for d in pre.preimage(pre.normalize(P) or (), {pos}, F)]:
        if marks:
            mk = [a for a in D if a[2].startswith(PND)]
            if len(mk) < len(marks):
                continue                    # a marker merged with a real product: the pair is defined
            rest = tuple(a for a in D if not a[2].startswith(PND))
            Dp = {(x, y) for x, y, _ in mk} | {(pre.PA, pre.PB)}
            out.append((rest, Dp))
        else:
            out.append((D, {(pre.PA, pre.PB)}))
    return out


def own_axiom(name):
    m = re.match(r"d_st_(\w+T)_\d+__", name)
    if m:
        return f"i_st_{m.group(1)}"
    m = re.match(r"q_st_(Lq_\w+?)__", name)
    if m:
        return f"i_st_{m.group(1)}"
    m = re.match(r"k_st_(\w+?)__g", name)            # cores of any round (K12, C3K12, ...)
    if m:
        return f"i_st_{m.group(1)}"
    m = re.match(r"m_st_(\w+?)__", name)
    return f"i_st_{m.group(1)}" if m else None


INJ = bool(__import__('os').environ.get('CLASSIFY_INJ'))


def main():
    g28d, lqfile, outp = sys.argv[1], sys.argv[2], sys.argv[3]
    files = []
    for a in sys.argv[4:]:
        files += Path(a[1:]).read_text().split() if a.startswith("@") else [a]
    F = pre.Fresh()
    K = known(g28d, lqfile, F)
    order = sorted(K, key=lambda n: len(K[n][0]))          # smallest pattern first
    t0 = time.time()
    tally = {"excluded": 0, "open": 0, "skipped": 0}
    out = open(outp, "w")
    out.write("case\tn_pre\tn_open\taxioms\tfirst_open\n")
    import os
    dumpf = open(os.environ["CLASSIFY_DUMP"], "w") if os.environ.get("CLASSIFY_DUMP") else None
    ext = lambda v: {"$a": "Aa", "$b": "Bb"}.get(v, v)
    for fp in files:
        nm = Path(fp).stem
        atoms, pos, extra, pend = parse_case(Path(fp).read_text(), with_pend=True)
        # case variables named Aa/Bb would collide with the dump names of the current pair ($a/$b -> Aa/Bb)
        # v5 (~17:00): FRESH names; fixed Aa0/Bb0 collided with cores that already contain Aa0/Bb0
        ren = {k: v for k, v in __import__("onestep").safe_ren({v for a in atoms for v in a} |
                                                                {v for q in pend for v in q}).items() if k in ("Aa", "Bb")}
        atoms = [tuple(ren.get(v, v) for v in a) for a in atoms]
        pend = [tuple(ren.get(v, v) for v in q) for q in pend]
        pos = ren.get(pos, pos)
        if pos is None:
            out.write(f"{nm}\t0\t0\t{own_axiom(nm)},lem_p2old\t\n")
            tally["excluded"] += 1
            continue
        if pos not in {v for a in atoms for v in a}:
            tally["skipped"] += 1
            continue
        P = pre.normalize(atoms)
        if P is None:
            out.write(f"{nm}\t0\t0\tSELF\t\n")
            tally["excluded"] += 1
            continue
        why = pre.age_pruned(P, {pos})
        if why:
            out.write(f"{nm}\t0\t0\tlem_n2_w,lem_rl_w,lem_x_w,lem_p2old\t\n")
            tally["excluded"] += 1
            continue
        axs, nopen, first = set(), 0, ""
        pres = preimages_pend(P, pos, pend, F)
        for i_, (D, Dp) in enumerate(pres):
            s = next((n for n in order if covers(K[n], D, Dp)), None)
            if s is None and INJ and Dp == {(pre.PA, pre.PB)}:
                # v4 (~16:50): injectivity of f_s (axiom i_inj) merges variables; may make the pending pair defined
                E = IN.inj_normalize(D)
                if E is None:
                    axs.add("i_inj")
                    continue
                s = next((n for n in order if covers(K[n], E, Dp)), None)
                if s:
                    axs.add("i_inj")
            if s:
                axs.add(K[s][1])
            else:
                nopen += 1
                if not first:
                    first = pre.show(D)
                if dumpf is not None and not extra:
                    # open pre-image as a closure target (same format as dump_open.py; extra pending pairs in col 4)
                    ex = sorted(q for q in Dp if q != (pre.PA, pre.PB))
                    spec = ", ".join(f"{ext(x)}*{ext(y)}={ext(z)}" for x, y, z in D)
                    col = ("\t" + ",".join(f"{ext(x)}.{ext(y)}" for x, y in ex)) if ex else ""
                    dumpf.write(f"{nm}#{i_}\t{len(D)}\t{spec}{col}\n")
        tally["excluded" if nopen == 0 else "open"] += 1
        out.write(f"{nm}\t{len(pres)}\t{nopen}\t{','.join(sorted(axs))}\t{first}\n")
        out.flush()
    out.close()
    if dumpf is not None:
        dumpf.close()
    print(f"{tally}  ({time.time()-t0:.0f}s)")


if __name__ == "__main__":
    main()
