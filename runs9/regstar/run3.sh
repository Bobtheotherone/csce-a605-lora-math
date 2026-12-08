#!/bin/bash
# run3.sh: two-orbit family, m = 16..18 (orders 33-37), 600 s per case (the 150 s budget was below the cost curve:
# median 14 s at m=15, 48 s at m=16, first OPEN at 151 s), resumable (UNSAT/SAT cases of sweep2_10_18.jsonl skipped)
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
echo "start $(date +%H:%M:%S) regstar2 psweep 16 18 600" >> runs9/regstar/log2_10_18.txt
ulimit -v 16000000
timeout 43200 nice -n 19 $PY -W ignore -m p9.regstar2 psweep 16 18 600 4 runs9/regstar/sweep2_10_18.jsonl >> runs9/regstar/log2_10_18.txt 2>&1
echo "EXIT $? $(date +%H:%M:%S) regstar2 psweep 16 18 600" >> runs9/regstar/log2_10_18.txt
