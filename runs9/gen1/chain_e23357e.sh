#!/bin/bash
# chain_e23357e.sh (2026-12-03 14:2x): E23357 ladder n = 15 on the FROZEN gen1sat_v5.py (same flags as n = 14).
# Sound as a ladder: no model of size <= 14 (chain_e23357d, 10:2x).  8 workers, scope 24G, nice 19.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
LOG=runs9/gen1/run.log
OUT=runs9/gen1/E23357.jsonl
F="--noidem --noleftfix --norightfix --rownotsurj --gen-sqper --proj"
n=15
echo "start $(date +%H:%M:%S) E23357 n=$n (v5 frozen, proj + rownotsurj + gen-sqper, W=8)" >> $LOG
systemd-run --user --scope -q -p MemoryMax=24G -p MemorySwapMax=0 nice -n 19 $PY -u runs9/gen1/gen1sat_v5.py run \
  --law "x = ((y*x)*y)*(x*(y*z))" --n $n $F --workers 8 --depth 8 --secs 3600 --memgb 2.5 --out $OUT >> $LOG 2>&1
echo "EXIT $? $(date +%H:%M:%S) E23357 n=$n" >> $LOG
