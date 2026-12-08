#!/bin/bash
# E23337 n = 10: case B with reduced_AB.p, then CROSS-CHECKS of both cases with the plain theory (law + definitions
# only; cases split by Theorem F, machine-proved on 2026-12-01).  Agent-derived run script, 2026-12-02 19:50.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
L="x = ((y*x)*x)*(z*(x*z))"
run() { systemd-run --user --scope -p MemoryMax=16G -p MemorySwapMax=0 --quiet nice -n 19 timeout 30000 $PY -m p9.fmsat run "$@" > /dev/null 2>&1; }
run runs9/night/E23337/reduced_AB.p --n 10 --const e=0 --law "$L" --extra "m(e,e) = e" --forbid0 e_idem,zero_except0,self_except0 \
  --workers 14 --prefix 4 --budget 300000 --out runs9/fms/E23337_n10_B.jsonl
run runs9/fms/E23337_plain.p --n 10 --const e=0 --law "$L" --extra "m(X,Y) != X;m(X,Y) != Y" --forbid0 self,zero \
  --workers 14 --prefix 4 --budget 300000 --out runs9/fms/E23337_n10_A_plain.jsonl
run runs9/fms/E23337_plain.p --n 10 --const e=0 --law "$L" --extra "m(e,e) = e;m(X,X) != X | X = e;m(X,Y) != X | X = e;m(X,Y) != X | Y = e;m(X,Y) != Y | Y = e" \
  --forbid0 e_idem,self_except0 --workers 14 --prefix 4 --budget 300000 --out runs9/fms/E23337_n10_B_plain.jsonl
echo "$(date +%H:%M:%S) done" >> runs9/fms/e23337_n10_b.log
