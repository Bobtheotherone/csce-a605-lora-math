#!/bin/bash
# run4.sh (05:0x): two-orbit sweep m = 16..18 over ONE representative per Aut(A) x swap orbit (p9.regstar2.psweep2),
# with the complete group lists (exact isomorphism test, 14 groups of order 16, 5 of order 18), 3600 s per case,
# 6 workers, resumable on the same results file; log log4_16_18.txt
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
ulimit -v 24000000
echo "start $(date +%H:%M:%S)" >> runs9/regstar/log4_16_18.txt
timeout 43200 nice -n 19 $PY -W ignore -m p9.regstar2 psweep2 16 18 3600 6 runs9/regstar/sweep2_10_18.jsonl >> runs9/regstar/log4_16_18.txt 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> runs9/regstar/log4_16_18.txt
