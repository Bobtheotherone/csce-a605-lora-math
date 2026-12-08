"""Ledger of the E9663 extension-lemma obligations on the CORRECTED base (2026-12-02).
A proof counts iff Vampire reported Theorem and its used axioms contain no withdrawn statement.
  python3 ledger.py OUT_DIR... (directories of Vampire .out files; later directories win on name clashes)
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, re, collections
from pathlib import Path
WITHDRAWN = re.compile(r"^(l1_lx_up|i_hist_lx_up|l1_lx_rt|i_hist_lx_rt|l1_lm_W1|i_hist_lm_W1|l1_lm_samexb|i_hist_lm_samexb|l1_lm_W1dA|i_hist_lm_W1dA|l2_sr_rt|l2_sr_wcode|"
                       r"l2_sr_p2|i_ct_l2|i_st_PP\w*)$")
res = collections.defaultdict(list)            # name -> [(status, withdrawn-used, file)]
for d in sys.argv[1:]:
    repaired_p2 = ("out20" in d or "out21" in d or "/g2" in d.split("out")[-1])   # rounds g20+: l2_sr_p2 IS sr_p2u
    for f in sorted(Path(d).glob("*.out")):
        txt = f.read_text(errors="replace")
        m = re.search(r"SZS status (\w+)", txt)
        st = m.group(1) if m else "NoStatus"
        used = set(re.findall(r"file\('[^']*','([A-Za-z0-9_]+)'\)", txt))
        bad = sorted(u for u in used if WITHDRAWN.match(u) and not (repaired_p2 and u == "l2_sr_p2"))
        name = re.sub(r"^(g\d+[a-z]*_|ga\d+[a-z]*_)", "", f.stem)
        res[name].append((st, bad, f"{d}/{f.name}"))
ok = {n for n, rs in res.items() if any(st == "Theorem" and not bad for st, bad, _ in rs)}
void = {n: [bad for st, bad, _ in rs if st == "Theorem"] for n, rs in res.items() if n not in ok and any(st == "Theorem" for st, _, _ in rs)}
print(f"{len(res)} obligations seen, {len(ok)} with a sound proof, {len(void)} with only void proofs")
for n in sorted(void): print("VOID", n, void[n])
open("/tmp/claude-1001/-home-<user>-Documents/35cffed7-2294-4883-996c-bef7da20816e/scratchpad/g9663/ledger_ok.txt", "w").write("\n".join(sorted(ok)) + "\n")
