"""Ledger of the GENERAL level-2 route (no lx_rtwa, no exact level-2 forms): which obligations does the proof of the
extension lemma need, starting from static_law, and which have a G-sound proof?
  obligations:  i_<inv>/i_ct_*/i_dchar*/i_st_*  -> c_<name> (preservation)     i_hist_M -> c_hist_M
                l1_M -> member M (direct proof, or every typed sub-case y_M__k of SUBCASE_INDEX)
                l2_sr_X -> s_sr_X (layer 2) or t_sr_X (time transfer)        i_ct_yv -> q_ct_yv
  G-sound: used axioms avoid the withdrawn statements, lx_rtwa, and the exact forms sr_p2u/sr_rtv/sr_wcodev (and
  the name l2_sr_p2, which is sr_p2 or sr_p2u depending on the round).
  Sub-case proofs (y_*) are accepted only from the sources named in YSRC (typing changed in round g24b).
  python3 gledger.py SUBCASE_INDEX SOURCE...     (SOURCE: a directory of .out files or a usedax.sh summary)
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, re, collections
from pathlib import Path
BAD = re.compile(r"^(l1_lx_up|i_hist_lx_up|l1_lx_rt|i_hist_lx_rt|l1_lx_rtwa|i_hist_lx_rtwa|l1_lm_W1|i_hist_lm_W1|"
                 r"l1_lm_samexb|i_hist_lm_samexb|l1_lm_W1dA|i_hist_lm_W1dA|l2_sr_rt|l2_sr_wcode|l2_sr_p2|"
                 r"l2_sr_p2u|l2_sr_rtv|l2_sr_wcodev|i_ct_l2|i_st_PP\w*)$")
YSRC = ("ax_g24b", "ax_g24g", "g24g", "ax_g26", "ax_g24x", "ax_g24y")
L2G = {"sr_rtg", "sr_up", "sr_fv", "sr_code", "sr_codew", "sr_wcodeg", "sr_p2g"}
DEFN = re.compile(r"^(d_\w+|lt_\w+|s_new|s_undef)$")
subs = [l.strip() for l in Path(sys.argv[1]).read_text().splitlines() if l.strip().startswith("y_")]
members_sub = collections.defaultdict(list)
for s in subs: members_sub[s[2:].split("__")[0]].append(s)


def items(d):
    p = Path(d)
    if p.is_dir():
        for f in sorted(p.glob("*.out")):
            if f.name.startswith("VOID_"): continue
            txt = f.read_text(errors="replace")
            m = re.search(r"SZS status (\w+)", txt)
            yield f.stem, (m.group(1) if m else "NoStatus"), set(re.findall(r"file\('[^']*','([A-Za-z0-9_]+)'\)", txt))
    else:
        for line in p.read_text().splitlines():
            q = line.split(" ")
            if len(q) >= 2: yield q[0], q[1], set(x for x in (q[2] if len(q) > 2 else "").split(",") if x)


def norm(stem):
    n = re.sub(r"^(g\d+[a-z]*|ga\d+[a-z]*)_", "", stem)
    n = re.sub(r"__(ga5m|ga6|g10c|g19|g20)_[VG]$", "", n)
    n = re.sub(r"_(used_lx_rt|uses_lx_rtwa)$", "", n)
    n = re.sub(r"__(hs|hx|rep_G|rep_V)$", "", n)
    if n.startswith("glue_"): n = "c_" + n[5:]
    if n.startswith("sr_"): n = "s_" + n
    return n


best, srcof = {}, {}
for d in sys.argv[2:]:
    for stem, st, used in items(d):
        if st != "Theorem": continue
        n = norm(stem)
        if n.startswith("y_") and not any(k in d for k in YSRC): continue
        if any(BAD.match(u) for u in used): continue
        deps = {u for u in used if u.startswith(("i_", "l1_", "l2_", "case_"))}
        if n not in best or len(deps) < len(best[n]): best[n], srcof[n] = deps, d


def obl(ax):
    """axiom name -> obligation name (None for definitions)"""
    if DEFN.match(ax): return None
    if ax == "i_ct_yv": return "q_ct_yv"
    if ax.startswith("case_"): return "h_" + ax[5:]
    if ax.startswith("i_hist_"): return "c_hist_" + ax[7:]
    if ax.startswith("i_"): return "c_" + ax[2:]
    if ax.startswith("l1_"): return "M:" + ax[3:]
    if ax.startswith("l2_"):
        x = ax[3:]
        return ("s_" if x in L2G else "t_") + x
    return "?" + ax


def status(o):
    """(state, deps) for an obligation"""
    if o.startswith("M:"):
        L = o[2:]
        for dn in (f"q_{L}", L):
            if dn in best: return "proved (direct)", best[dn]
        mine = members_sub.get(L, [])
        if not mine: return "OPEN (no proof, no sub-cases)", set()
        done = [s for s in mine if s in best]
        dep = set().union(*[best[s] for s in done]) if done else set()
        return ("proved (all %d sub-cases)" % len(mine) if len(done) == len(mine) else "OPEN %d/%d sub-cases" % (len(mine) - len(done), len(mine))), dep
    if o in best: return "proved", best[o]
    return "OPEN", set()


root = "static_law"
seen, order, todo = {}, [], [root]
while todo:
    o = todo.pop(0)
    if o in seen: continue
    st, deps = status(o)
    seen[o] = (st, deps); order.append(o)
    for a in sorted(deps):
        b = obl(a)
        if b and b not in seen: todo.append(b)
    if o.startswith("c_hist_"):                      # preserving hist(M) needs M itself at the current stage
        if "M:" + o[7:] not in seen: todo.append("M:" + o[7:])
nopen = [o for o in order if not seen[o][0].startswith("proved")]
print(f"G-route closure from {root}: {len(order)} obligations, {len(order) - len(nopen)} proved, {len(nopen)} open")
for o in order:
    st, deps = seen[o]
    print(f"  {o:22s} {st:28s} {srcof.get(o, srcof.get(o[2:], '')).split('/')[-1]:14s} {' '.join(sorted(obl(a) or '' for a in deps if obl(a)))[:150]}")
