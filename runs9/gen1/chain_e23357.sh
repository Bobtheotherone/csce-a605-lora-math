#!/bin/bash
# chain_e23357.sh (2026-12-03 06:5x): E23357 smallest-model ladder with p9.gen1sat (1-generated canonical SB).
# n = 12 is a timing + consistency check (fmsat already proved UNSAT); n = 13, 14 are new ground.  Sound as a ladder:
# size n assumes "no model of size < n" (<= 12 proved by fmsat 2026-12-02; each size here must be UNSAT before the
# next starts).  3 workers, scope 12G, nice 19.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
LOG=runs9/gen1/run.log
for n in 12 13 14; do
  echo "start $(date +%H:%M:%S) E23357 n=$n" >> $LOG
  systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 nice -n 19 $PY -u -m p9.gen1sat run \
    --law "x = ((y*x)*y)*(x*(y*z))" --n $n --noidem --noleftfix --norightfix --workers 3 --depth 8 --secs 1800 \
    --memgb 3.5 --out runs9/gen1/E23357.jsonl >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) E23357 n=$n" >> $LOG
  tail -n 3 $LOG | /usr/bin/grep -q '"status": "UNSAT"' || { echo "chain stops after n=$n (not UNSAT)" >> $LOG; break; }
done
