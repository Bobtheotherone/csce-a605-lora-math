#!/bin/bash
# run_gapfill.sh (05:2x): one-orbit family on the groups p9.regstar missed, m = 24, 27, 32, 36, 40 (16, 18 too:
# orders 17, 19 are already excluded by the exhaustive bound, so they are a cross-check). 300 s per case, 3 workers.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
ulimit -v 16000000
echo "start $(date +%H:%M:%S)" >> runs9/regstar/log_gapfill.txt
timeout 14400 nice -n 19 $PY -W ignore runs9/regstar/gapfill.py 300 3 runs9/regstar/sweep_gapfill.jsonl 16 18 24 27 32 36 40 >> runs9/regstar/log_gapfill.txt 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> runs9/regstar/log_gapfill.txt
