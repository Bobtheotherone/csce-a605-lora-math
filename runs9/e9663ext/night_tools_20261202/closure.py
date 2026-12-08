"""Which members does the CORE need (transitively), and what is still open inside that closure?
  core = layer-2 / time-transfer / preservation obligations (names s_*, sr_*, t_sr_*, c_*, q_ct_yv, static_*)
  member L is proved if a sound direct proof q_L / L exists, or every one of its sub-cases y_L__* has a sound proof
  edges: a sound proof using l1_M or i_hist_M depends on member M
  python3 closure.py SUBCASE_INDEX OUT_DIR...   (SUBCASE_INDEX: g24/index.txt; OUT_DIRs as for ledger.py)
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, re, collections
from pathlib import Path
sys.argv = [sys.argv[0]] + sys.argv[1:]
WITHDRAWN = re.compile(r"^(l1_lx_up|i_hist_lx_up|l1_lx_rt|i_hist_lx_rt|l1_lm_W1|i_hist_lm_W1|l1_lm_samexb|i_hist_lm_samexb|l1_lm_W1dA|i_hist_lm_W1dA|l2_sr_rt|l2_sr_wcode|"
                       r"l2_sr_p2|i_ct_l2|i_st_PP\w*)$")
subs = [l.strip()[2:] for l in Path(sys.argv[1]).read_text().splitlines() if l.strip().startswith("y_")]
best = {}                                           # name -> set of member deps of a sound proof (smallest)
def items(d):
    """(name, status, used) from a directory of .out files or a usedax.sh summary file"""
    if Path(d).is_dir():
        for f in sorted(Path(d).glob("*.out")):
            txt = f.read_text(errors="replace")
            m = re.search(r"SZS status (\w+)", txt)
            yield f.stem, (m.group(1) if m else "NoStatus"), set(re.findall(r"file\('[^']*','([A-Za-z0-9_]+)'\)", txt))
    else:
        for line in Path(d).read_text().splitlines():
            p = line.split(" ")
            if len(p) >= 2: yield p[0], p[1], set(x for x in (p[2] if len(p) > 2 else "").split(",") if x)


for d in sys.argv[2:]:
    repaired_p2 = ("out20" in d or "out21" in d or "/g2" in d.split("out")[-1] or "ax_g2" in d)
    for stem, st, used in items(d):
        if st != "Theorem": continue
        if any(WITHDRAWN.match(u) and not (repaired_p2 and u == "l2_sr_p2") for u in used): continue
        deps = {re.sub(r"^(l1_|i_hist_)", "", u) for u in used if u.startswith(("l1_", "i_hist_"))}
        name = re.sub(r"^(g\d+[a-z]*_|ga\d+[a-z]*_)", "", stem)
        if name not in best or len(deps) < len(best[name]): best[name] = deps
members = sorted({s.split("__")[0] for s in subs} | {"lx_fww", "lm_M5", "lm_M1", "lm_ubirth", "lm_uyy", "lm_ww"})
mstat, mdeps, mopen = {}, {}, {}
for L in members:
    direct = [n for n in (f"q_{L}", L, f"{L}") if n in best]
    mine = [s for s in subs if s.split("__")[0] == L]
    if direct:
        mstat[L] = "direct"; mdeps[L] = best[direct[0]]; mopen[L] = []
        continue
    op = [s for s in mine if f"y_{s}" not in best]
    mopen[L] = op; mstat[L] = "proved" if mine and not op else f"open {len(op)}/{len(mine)}"
    mdeps[L] = set().union(*[best[f"y_{s}"] for s in mine if f"y_{s}" in best]) if mine else set()
core = {n: d for n, d in best.items() if re.match(r"^(s_|sr_|t_sr_|c_|q_ct_yv|static_)", n)}
need = set().union(*core.values()) if core else set()
clos, todo = set(), list(need)
while todo:
    m = todo.pop()
    if m in clos: continue
    clos.add(m); todo += [x for x in mdeps.get(m, ()) if x not in clos]
print("core obligations with a sound proof:", len(core), "; members they use:", sorted(need))
print("closure:", len(clos), "members")
for L in sorted(clos): print(f"  {L:12s} {mstat.get(L, 'NOT A MEMBER?'):18s} deps {sorted(mdeps.get(L, ()))}")
print("open sub-cases inside the closure:", sum(len(mopen.get(L, [])) for L in clos))
Path("/tmp/claude-1001/-home-<user>-Documents/35cffed7-2294-4883-996c-bef7da20816e/scratchpad/g9663/open_in_closure.txt").write_text(
    "\n".join(f"y_{s}" for L in sorted(clos) for s in mopen.get(L, [])) + "\n")
