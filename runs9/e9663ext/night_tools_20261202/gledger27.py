"""(gledger27: round g27 - i_ct_l2v is BAD (it is lx_rtwa in disguise); i_ct_l2g -> c_ct_l2g; a sub-case is also
covered by its translations: x_<nm> and every t_<nm><suffix> listed in the files named by env TIDX, comma-separated)
Ledger of the GENERAL level-2 route (no lx_rtwa, no exact level-2 forms): which obligations does the proof of the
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
                 r"l2_sr_p2u|l2_sr_rtv|l2_sr_wcodev|i_ct_l2|i_ct_l2v|i_st_PP\w*)$")
YSRC = ("ax_g24b", "ax_g24g", "g24g", "ax_g24x", "ax_g24y", "ax_g27", "g27")   # g26* translations lack the cross variant: not accepted
import os
TIDX_UNUSED = [l.strip() for f in os.environ.get("TIDX", "").split(",") if f for l in Path(f).read_text().splitlines() if l.strip()]
NO_CTS = bool(os.environ.get('NO_CTS'))
CTS_ALLOWED = set(Path(os.environ['CTS_ALLOWED']).read_text().split()) if os.environ.get('CTS_ALLOWED') else set()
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
    n = re.sub(r"^(g\d+[a-z0-9]*|ga\d+[a-z0-9]*)_", "", stem)
    n = re.sub(r"__(ga5m|ga6|g10c|g19|g20)_[VG]$", "", n)
    n = re.sub(r"_(used_lx_rt|uses_lx_rtwa)$", "", n)
    n = re.sub(r"__(hs|hx[0-9]*|cb|bl|noW2|rep_G|rep_V)$", "", n)
    if n.startswith("glue_"): n = "c_" + n[5:]
    if n.startswith("sr_"): n = "s_" + n
    return n


best, srcof, allp = {}, {}, {}
for d in sys.argv[2:]:
    for stem, st, used in items(d):
        if st != "Theorem": continue
        n = norm(stem)
        if n[:2] == "y_" and not any(k in d or k in stem for k in YSRC): continue
        if n[:2] in ("x_", "t_", "e_") and "__" in n and not any(k in d for k in ("g26", "g27")): continue
        if any(BAD.match(u) for u in used): continue
        # i_cts_L may only cite members already in the closure (env CTS_ALLOWED = file of member names, or NO_CTS=1):
        # a proof must not pull a new open member into the ledger to save one sub-case (2026-12-02 ~09:39 by the clock)
        if any(u.startswith('i_cts_') and (NO_CTS or u[6:] not in CTS_ALLOWED) for u in used): continue
        deps = {u for u in used if u.startswith(("i_", "l1_", "l2_", "case_", "lem_"))}
        allp.setdefault(n, []).append((deps, d))
        if n not in best or len(deps) < len(best[n]): best[n], srcof[n] = deps, d


for x in list(best):                                # translation credit: x_<nm> and the t-problems whose
    if x.startswith("x_"):                          # histories (i_histT<suffix>) the x-proof actually uses
        nm = x[2:]; hs = {u for u in best[x] if u.startswith("i_histT")}
        ts = ["t_" + nm + ("" if h == "i_histTr" else h[7:]) for h in hs]
        # x_ proves only the STRICT sub-case (g19.strict: every other variable strictly older than the youngest);
        # the branches where some variable EQUALS the youngest need the remainder e_<nm> (fix of 2026-12-02 07:45)
        if all(t in best for t in ts) and f"e_{nm}" in best and f"y_{nm}" not in best:
            best[f"y_{nm}"] = (best[x] - hs).union(*[best[t] for t in ts], best[f"e_{nm}"]); srcof[f"y_{nm}"] = "translations"


def obl(ax):
    """axiom name -> obligation name (None for definitions)"""
    if DEFN.match(ax): return None
    if ax == "i_ct_yv": return "q_ct_yv"
    if ax.startswith("case_"): return "h_" + ax[5:]
    if ax.startswith("lem_"): return ax[4:]                      # a proved obligation used as a lemma (lem_c_inj -> c_inj)
    if ax.startswith("i_hist_"): return "c_hist_" + ax[7:]
    # i_cts_L (round g27cs/g27cx, 2026-12-02): member L at every earlier time for every pair undefined then.
    # Preservation is meta-level (see NOTEBOOK 09:35): for the new element it is L for an arbitrary undefined pair
    # (the member proofs generalize over the pair); for older TT nothing changes. So it depends on L itself.
    if ax.startswith("i_cts_"): return "M:" + ax[6:]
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


def has_proof(a):
    o = obl(a)
    if o is None: return True
    if o.startswith("M:"):
        L = o[2:]
        if f"q_{L}" in best or L in best: return True
        mine = members_sub.get(L, [])
        return bool(mine) and all(x in best for x in mine)
    return o in best or o[2:] in best
for n, lst in allp.items():
    if n.startswith(("y_", "x_", "t_")) and "__" in n: continue
    deps, d = min(lst, key=lambda e: (sum(1 for a in e[0] if not has_proof(a)), len(e[0])))
    best[n], srcof[n] = deps, d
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
opn = []
for o in order:
    if o.startswith("M:") and not seen[o][0].startswith("proved"):
        opn += [s for s in members_sub.get(o[2:], []) if s not in best]
if os.environ.get("MEMBERSOUT"):
    Path(os.environ["MEMBERSOUT"]).write_text("\n".join(o[2:] for o in order if o.startswith("M:")) + "\n")
if os.environ.get("OPENOUT"):
    Path(os.environ["OPENOUT"]).write_text("\n".join(opn) + "\n")
# cycle check over lemma edges (lem_/case_): induction edges through members and hists are legitimate, these are not
lg = {o: sorted({obl(a) for a in seen[o][1] if a.startswith(("lem_", "case_"))}) for o in order}
state, cyc = {}, []
def dfs(o, path):
    state[o] = 1
    for b in lg.get(o, []):
        if state.get(b) == 1: cyc.append(path + [o, b])
        elif b not in state: dfs(b, path + [o])
    state[o] = 2
for o in order:
    if o not in state: dfs(o, [])
print("lemma-edge cycles:", cyc if cyc else "none")
