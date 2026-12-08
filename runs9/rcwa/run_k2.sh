#!/bin/bash
# sequential GPU RCWA sweeps, K = 2, both targets, growing coefficient ranges (host memory capped; nice 19)
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
for R in "$@"; do
  for L in "x = y*((z*y)*(x*(x*y)))" "x = ((y*x)*y)*(x*(y*z))"; do
    echo "start $(date +%H:%M:%S) R=$R $L" >> runs9/rcwa/run_k2.log
    timeout 5400 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19 $PY -W ignore -m p9.gpu_rcwa "$L" 2 $R $R runs9/rcwa/targets.jsonl 5000 200 >> runs9/rcwa/run_k2.log 2>&1
    echo "EXIT $? $(date +%H:%M:%S)" >> runs9/rcwa/run_k2.log
  done
done
