"""Premise repair: build a small problem from an OLD proof's used axioms, with withdrawn statements replaced by their
corrected versions, taken from a full CORRECTED problem file.
  python3 premsel.py FULL.p OLD_PROOF.out VARIANT(V|G) OUT.p [EXTRA_NAME ...]
Always kept: definitions (d_*), order (lt_*), step (s_*), the conjecture, all layer-2 lemmas of FULL (l2_sr_ without
T suffix families are few), lx_upb, lx_rtwb (V also lx_rtwa).  Exits 2 if a needed replacement is missing."""
import re, sys
from pathlib import Path
full, old, var, outp = sys.argv[1:5]
extra = sys.argv[5:]
st = {}
order = []
for line in Path(full).read_text().splitlines():
    m = re.match(r"fof\(([A-Za-z0-9_]+), (\w+),", line)
    if m: st[m.group(1)] = (m.group(2), line); order.append(m.group(1))
used = set(re.findall(r"file\('[^']*','([A-Za-z0-9_]+)'\)", Path(old).read_text(errors="replace")))
MAP = {"l2_sr_p2": {"V": ["l2_sr_p2u"], "G": ["l2_sr_p2g"]}, "l2_sr_rt": {"V": ["l2_sr_rtv"], "G": ["l2_sr_rtg"]},
       "l2_sr_wcode": {"V": ["l2_sr_wcodev"], "G": ["l2_sr_wcodeg"]},
       "l1_lx_up": {"V": ["l1_lx_upb"], "G": ["l1_lx_upb"]}, "i_hist_lx_up": {"V": ["i_hist_lx_upb"], "G": ["i_hist_lx_upb"]},
       "l1_lx_rt": {"V": ["l1_lx_rtwa", "l1_lx_rtwb"], "G": ["l1_lx_rtwb"]},
       "i_hist_lx_rt": {"V": ["i_hist_lx_rtwa", "i_hist_lx_rtwb"], "G": ["i_hist_lx_rtwb"]},
       "i_ct_l2": {"V": ["i_ct_l2v"], "G": ["i_ct_l2v"]}}
DROP = {"l1_lm_W1", "i_hist_lm_W1", "l1_lm_samexb", "i_hist_lm_samexb", "l1_lm_W1dA", "i_hist_lm_W1dA"}
want = set()
missing = []
for n in used:
    if n in DROP: continue
    for r in MAP.get(n, {}).get(var, [n]):
        if r in st: want.add(r)
        elif not re.match(r"(c_|y_|t_|x_|s_sr|q_|lm_)", r): missing.append(r)
always = [n for n in order if re.match(r"(d_|lt_|s_new|s_undef)", n) or (n.startswith("l2_sr_") and not re.search(r"T[ow]?$|To$|Tw$", n))]
always += ["l1_lx_upb", "l1_lx_rtwb"] + (["l1_lx_rtwa"] if var == "V" else [])
want |= {n for n in always if n in st} | {n for n in extra if n in st}
conj = [n for n in order if st[n][0] == "conjecture"]
keep = [n for n in order if n in want or n in conj]
Path(outp).write_text(f"% premise repair of {Path(old).name} (variant {var}) from {Path(full).name}; dropped {sorted(used & DROP)}\n" + "\n".join(st[n][1] for n in keep) + "\n")
print(Path(outp).name, len(keep), "statements; missing:", missing, "; dropped:", sorted(used & DROP))
sys.exit(2 if missing else 0)
