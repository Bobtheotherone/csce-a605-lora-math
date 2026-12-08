#!/bin/bash
# queue.sh: few-distinct-columns / few-distinct-rows families for E23337 and E17260 (p9/fewcol.py), 3 workers,
# 600 s per instance, resumable; n starts at 12 (both laws have no model of size <= 11).
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
LOG=runs9/fewcol/run.log
for spec in "E23337 col 5 12 25" "E17260 col 4 12 16" "E17260 row 4 12 16" "E23337 row 5 12 25" \
            "E17260 col 5 12 25" "E17260 row 5 12 25" "E23337 col 6 12 36" "E23337 row 6 12 36" \
            "E17260 col 6 12 36" "E17260 row 6 12 36"; do
  set -- $spec
  echo "start $(date +%H:%M:%S) $spec" >> $LOG
  timeout 21600 nice -n 19 $PY -W ignore -m p9.fewcol sweep $1 $2 $3 $4 $5 600 3 runs9/fewcol/results.jsonl 6 >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) $spec" >> $LOG
done
