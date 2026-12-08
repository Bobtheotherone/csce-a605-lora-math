#!/bin/bash
# queue_e23357b.sh (05:3x): (1) E23357 col 6, n = 31..36 at 3600 s (600 s was below the measured cost curve:
# n = 29 444 s, n = 30 460 s, about 1.15x per step); (2) the mirror law E23653 in COLUMN mode, c = 6, n = 13..36
# (= E23357 with <= 6 ROWS; E23357 row mode is ~8x slower than col mode; E23653 col 5 n=20 86 s vs E23357 row 5
# n=20 196 s); n <= 12 is excluded by the general bound. 3 workers. Resumable on results.jsonl.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
LOG=runs9/fewcol/run_e23357.log
for spec in "E23357 col 6 31 36" "E23653 col 6 13 36"; do
  set -- $spec
  echo "start $(date +%H:%M:%S) $spec 3600s" >> $LOG
  timeout 30000 nice -n 19 $PY -W ignore -m p9.fewcol sweep $1 $2 $3 $4 $5 3600 3 runs9/fewcol/results.jsonl 7 >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) $spec" >> $LOG
done
