#!/bin/bash
# chain_e23337b.sh (2026-12-03 08:1x): E23337 ladder on the FROZEN gen1sat_v5.py (sha256 ca8f27e1...) with the
# PROJECTED law encoding (--proj).  n = 12 re-verified UNSAT with proj in 299.8 cube-s (plain v1: 8,678; 29x).
# n = 13, 14 fresh (the stopped v1 n = 13 log holds ~6 min of plain work: not resumed, for a clean certificate).
# 4 workers, scope 14G, nice 19.  Continues only while UNSAT.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
LOG=runs9/gen1/run_e23337.log
OUT=runs9/gen1/E23337.jsonl
for n in 13 14; do
  echo "start $(date +%H:%M:%S) E23337 n=$n (v5 frozen, proj + gen-nonidem + f23337, W=4)" >> $LOG
  systemd-run --user --scope -q -p MemoryMax=14G -p MemorySwapMax=0 nice -n 19 $PY -u runs9/gen1/gen1sat_v5.py run \
    --law "x = ((y*x)*x)*(z*(x*z))" --n $n --gen-nonidem --f23337 --proj --workers 4 --depth 8 --secs 3600 \
    --memgb 3.0 --out $OUT >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) E23337 n=$n" >> $LOG
  tail -n 3 $LOG | /usr/bin/grep -q '"status": "UNSAT"' || { echo "chain_e23337b stops after n=$n (not UNSAT)" >> $LOG; break; }
done
