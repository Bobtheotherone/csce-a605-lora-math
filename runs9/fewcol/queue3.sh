#!/bin/bash
# queue3.sh (06:1x): continuation of queue2.sh (stopped 06:11) with a 1800 s budget per instance (the machine is
# loaded ~1.2x, and E17260 col 6 had reached 574 s at n = 17 against a 600 s budget); sb2; resumable on
# runs9/fewcol/results.jsonl (decided instances are skipped). 3 workers.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
LOG=runs9/fewcol/run.log
for spec in "E17260 col 6 12 36" "E17260 row 6 12 36" "E23337 col 7 12 49" "E17260 col 7 12 49"; do
  set -- $spec
  echo "start $(date +%H:%M:%S) $spec sb2 1800s" >> $LOG
  timeout 43200 nice -n 19 $PY -W ignore -m p9.fewcol sweep $1 $2 $3 $4 $5 1800 3 runs9/fewcol/results.jsonl 6 sb2 >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) $spec" >> $LOG
done
