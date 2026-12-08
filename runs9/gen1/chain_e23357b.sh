#!/bin/bash
# chain_e23357b.sh (2026-12-03 07:0x): E23357 smallest-model ladder, n = 13, 14, 15, with a FROZEN copy of the tool
# (runs9/gen1/gen1sat_v1.py; the 06:55 crash-loop came from editing p9/gen1sat.py under a running chain).
# Sound as a ladder: n assumes "no model of size < n" (n <= 12: fmsat 12-02 and gen1sat 12-03 06:54); each size must
# be UNSAT before the next starts.  Lemmas: noidem, noleftfix, norightfix (Lemmas I, L), rownotsurj (no onto row).
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
LOG=runs9/gen1/run.log
for n in 13 14 15; do
  echo "start $(date +%H:%M:%S) E23357 n=$n (v1 frozen, rownotsurj)" >> $LOG
  systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 nice -n 19 $PY -u runs9/gen1/gen1sat_v1.py run \
    --law "x = ((y*x)*y)*(x*(y*z))" --n $n --noidem --noleftfix --norightfix --rownotsurj --workers 3 --depth 8 \
    --secs 3600 --memgb 3.5 --out runs9/gen1/E23357.jsonl >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) E23357 n=$n" >> $LOG
  tail -n 3 $LOG | /usr/bin/grep -q '"status": "UNSAT"' || { echo "chain stops after n=$n (not UNSAT)" >> $LOG; break; }
done
