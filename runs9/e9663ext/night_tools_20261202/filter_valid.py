"""Filter extra_members.tsv by a validation output (advmem2/advmem3 VIOL lines): a candidate is dropped when any form
whose name starts with the candidate's name (or maps to it, see ALIASES) was violated.
  python3 filter_valid.py VALIDATION_OUTPUT EXTRA_TSV OUT_TSV"""
import sys, re, collections
from pathlib import Path
ALIASES = {"lm_xUp": ["lm_xUp_u", "lm_xUp_v"], "lx_rtwa": ["lx_rtw_u", "lx_rtw_v"], "lx_rtwb": ["lx_rtw_nb"]}
viol = collections.Counter(); steps = adv = rt = 0
for l in Path(sys.argv[1]).read_text().splitlines():
    m = re.match(r"VIOL\s+(\d+)\s+(\S+)", l)
    if m: viol[m.group(2)] += int(m.group(1))
    m = re.match(r"seeds .*fresh steps (\d+), adverse pairs (\d+), rt-adverse (\d+)", l)
    if m: steps += int(m.group(1)); adv += int(m.group(2)); rt += int(m.group(3))
print(f"fresh steps {steps}, up-adverse pairs {adv}, rt-adverse triples {rt}")
print("violated forms:", dict(viol))
keep, drop = [], []
for line in Path(sys.argv[2]).read_text().splitlines():
    if not line.strip(): continue
    nm = line.split("\t", 1)[0]
    forms = ALIASES.get(nm, [nm])
    (drop if any(viol[f] for f in forms) else keep).append(line)
Path(sys.argv[3]).write_text("\n".join(keep) + "\n")
print("kept", len(keep), "dropped", [l.split("\t")[0] for l in drop])
