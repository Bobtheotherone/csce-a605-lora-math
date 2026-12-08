#!/bin/bash
# chain_e17260.sh (2026-12-03 07:2x): E17260 smallest-model ladder with the FROZEN copy gen1sat_v2.py (sha256 83c86cbe...).
# Sound as a ladder: size n assumes "no model of size < n" (n <= 11: 12-02 ladders; gen1sat n = 11 re-decided 12-03 07:16
# with these lemmas, 602 s on 2 workers); each size must be UNSAT before the next starts.
# Units: no idempotent (ID) and the finite-model lemmas (G) no square in Im g, (NR) C_x, G_x disjoint, (SQ) squaring not
# onto (runs9/night/E17260/fm_d_wlog.p header; Twee c7, c9, c10, c11; Theorem R).  3 workers, scope 12G, nice 19.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
LOG=runs9/gen1/run_e17260.log
for n in 12 13; do
  echo "start $(date +%H:%M:%S) E17260 n=$n (v2 frozen, noidem + e17260)" >> $LOG
  systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 nice -n 19 $PY -u runs9/gen1/gen1sat_v2.py run \
    --law "x = (y*x)*(z*(x*(z*z)))" --n $n --noidem --e17260 --workers 3 --depth 8 --secs 3600 --memgb 3.5 \
    --out runs9/gen1/E17260.jsonl >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) E17260 n=$n" >> $LOG
  tail -n 3 $LOG | /usr/bin/grep -q '"status": "UNSAT"' || { echo "chain stops after n=$n (not UNSAT)" >> $LOG; break; }
done
