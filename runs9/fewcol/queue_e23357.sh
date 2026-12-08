#!/bin/bash
# queue_e23357.sh: few-distinct-columns/rows families for E23357 (both sides open), 3 workers, 600 s per instance,
# n from 11 (no model of size <= 10), n <= c^2 by the lemma (x -> (column of x, column of x*(y0*z0)) is injective).
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
LOG=runs9/fewcol/run_e23357.log
for spec in "E23357 col 5 11 25" "E23357 row 5 11 25" "E23357 col 6 11 36" "E23357 row 6 11 36" \
            "E23357 col 7 11 49" "E23357 row 7 11 49"; do
  set -- $spec
  echo "start $(date +%H:%M:%S) $spec" >> $LOG
  timeout 21600 nice -n 19 $PY -W ignore -m p9.fewcol sweep $1 $2 $3 $4 $5 600 3 runs9/fewcol/results.jsonl 6 >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) $spec" >> $LOG
done
