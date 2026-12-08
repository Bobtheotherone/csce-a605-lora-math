#!/bin/bash
# chain_e17260c.sh (2026-12-03 08:2x): E17260 ladder on the FROZEN gen1sat_v5.py (sha256 ca8f27e1...) with the
# projected law encoding (--proj): on the 65 hardest n = 12 cubes 1.41x faster than plain (867.8 -> 616.8 s).
# n = 13 (the v3 run was stopped with 0 cubes closed; nothing to resume), then n = 14.  3 workers, scope 12G.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
LOG=runs9/gen1/run_e17260.log
OUT=runs9/gen1/E17260.jsonl
for n in 13 14; do
  echo "start $(date +%H:%M:%S) E17260 n=$n (v5 frozen, proj + noidem + e17260 + gen-sqper, W=3)" >> $LOG
  systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 nice -n 19 $PY -u runs9/gen1/gen1sat_v5.py run \
    --law "x = (y*x)*(z*(x*(z*z)))" --n $n --noidem --e17260 --gen-sqper --proj --workers 3 --depth 8 --secs 3600 \
    --memgb 3.5 --out $OUT >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) E17260 n=$n" >> $LOG
  tail -n 3 $LOG | /usr/bin/grep -q '"status": "UNSAT"' || { echo "chain_e17260c stops after n=$n (not UNSAT)" >> $LOG; break; }
done
