#!/bin/bash
# 2026-12-03 08:2x: re-verify E17260 n = 12 with the PROJECTED law encoding (v5 --proj; independent of the plain
# encoding behind the bound) and measure the proj gain at n = 12 (plain v3 n = 12: 2,806 cube-s, same lemmas).
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
LOG=runs9/gen1/xcheck12.log
echo "start $(date +%H:%M:%S) E17260proj" >> $LOG
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 nice -n 19 $PY -u runs9/gen1/gen1sat_v5.py run \
   --law "x = (y*x)*(z*(x*(z*z)))" --n 12 --noidem --e17260 --gen-sqper --proj --workers 2 --depth 8 --secs 3600 \
   --memgb 2.5 --out runs9/gen1/xcheck12_E17260proj.jsonl >> $LOG 2>&1
echo "EXIT $? $(date +%H:%M:%S) E17260proj" >> $LOG
