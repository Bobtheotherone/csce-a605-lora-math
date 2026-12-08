#!/bin/bash
# queue2.sh: as queue.sh, with the exact within-block symmetry break (sb2: 17-27x faster on E23337 case A at
# n = 16, 18); resumable on runs9/fewcol/results.jsonl (decided instances are skipped). 3 workers, 600 s.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
LOG=runs9/fewcol/run.log
for spec in "E23337 col 5 12 25" "E17260 col 4 12 16" "E17260 row 4 12 16" "E23337 row 5 12 25" \
            "E17260 col 5 12 25" "E17260 row 5 12 25" "E23337 col 6 12 36" "E23337 row 6 12 36" \
            "E17260 col 6 12 36" "E17260 row 6 12 36" "E23337 col 7 12 49" "E17260 col 7 12 49"; do
  set -- $spec
  echo "start $(date +%H:%M:%S) $spec sb2" >> $LOG
  timeout 21600 nice -n 19 $PY -W ignore -m p9.fewcol sweep $1 $2 $3 $4 $5 600 3 runs9/fewcol/results.jsonl 6 sb2 >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) $spec" >> $LOG
done
