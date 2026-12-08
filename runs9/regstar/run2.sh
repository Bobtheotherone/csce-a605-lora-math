#!/bin/bash
# run2.sh: waits for the order-183 leaf refinement (psfstar refine) to exit, then runs the two-orbit sweep m = 10..18
# (orders 21..37) on 4 workers, 150 s per case, 3 GB per worker; log runs9/regstar/log2_10_18.txt
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
while ps -eo args | /usr/bin/grep -q "[p]sfstar refine 13 3"; do sleep 15; done   # [p]: the pattern cannot match this grep itself
echo "start $(date +%H:%M:%S) regstar2 psweep 10 18" >> runs9/regstar/log2_10_18.txt
ulimit -v 16000000
timeout 14400 nice -n 19 $PY -W ignore -m p9.regstar2 psweep 10 18 150 4 runs9/regstar/sweep2_10_18.jsonl >> runs9/regstar/log2_10_18.txt 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> runs9/regstar/log2_10_18.txt
