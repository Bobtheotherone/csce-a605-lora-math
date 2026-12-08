#!/bin/bash
# run_onebig.sh (05:2x): one-orbit family, m = 43..63 (orders 44..64), complete group lists, Aut(A)-orbit cases,
# 600 s per case, 3 workers; m = 48 (47 nonabelian groups) last. Log log_onebig.txt, results sweep_onebig.jsonl.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
ulimit -v 18000000
echo "start $(date +%H:%M:%S)" >> runs9/regstar/log_onebig.txt
timeout 21600 nice -n 19 $PY -W ignore runs9/regstar/onebig.py run 600 3 runs9/regstar/sweep_onebig.jsonl 44 46 50 52 54 55 56 57 58 60 62 63 48 >> runs9/regstar/log_onebig.txt 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> runs9/regstar/log_onebig.txt
