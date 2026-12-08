#!/bin/bash
# run.sh LAW N0 N1 : p9.tisat2 range (600 s per f(0)-cube, OPEN cubes split on f(1) at 120 s), 8 GB, nice 19
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
ulimit -v 8000000
echo "start $(date +%H:%M:%S) $1 $2..$3" >> runs9/tisat2/run_$1.log
timeout 36000 nice -n 19 $PY -W ignore -m p9.tisat2 range $1 $2 $3 600 runs9/tisat2/results.jsonl 120 >> runs9/tisat2/run_$1.log 2>&1
echo "EXIT $? $(date +%H:%M:%S) $1" >> runs9/tisat2/run_$1.log
