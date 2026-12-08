#!/bin/bash
# E23337 finite models of size 10 (agent-derived run script, 2026-12-02 ~19:55).  Reduced theory reduced_AB.p
# (machine-checked lemmas, REPORT.md of 2026-12-01); e = 0.  Case B: e idempotent.  Case A: no idempotent, no table
# entry y*x in {x, y} (Theorem F).  Cases A and B together cover every nontrivial model of size 10.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
T=runs9/night/E23337/reduced_AB.p; L="x = ((y*x)*x)*(z*(x*z))"
systemd-run --user --scope -p MemoryMax=16G -p MemorySwapMax=0 --quiet nice -n 19 timeout 30000 $PY -m p9.fmsat run $T --n 10 \
  --const e=0 --law "$L" --extra "m(e,e) = e" --forbid0 e_idem,zero_except0,self_except0 --workers 14 --prefix 4 \
  --budget 300000 --out runs9/fms/E23337_n10_B.jsonl > runs9/fms/E23337_n10_B.log 2>&1
systemd-run --user --scope -p MemoryMax=16G -p MemorySwapMax=0 --quiet nice -n 19 timeout 30000 $PY -m p9.fmsat run $T --n 10 \
  --const e=0 --law "$L" --extra "m(X,Y) != X;m(X,Y) != Y" --forbid0 self,zero --workers 14 --prefix 4 \
  --budget 300000 --out runs9/fms/E23337_n10_A.jsonl > runs9/fms/E23337_n10_A.log 2>&1
