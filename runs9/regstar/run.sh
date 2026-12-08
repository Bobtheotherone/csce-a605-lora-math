#!/bin/bash
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
lo=$1; hi=$2
ulimit -v 4000000
timeout 3000 nice -n 19 $PY -W ignore -m p9.regstar sweep $lo $hi 300 runs9/regstar/sweep_${lo}_${hi}.jsonl > runs9/regstar/log_${lo}_${hi}.txt 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> runs9/regstar/log_${lo}_${hi}.txt
