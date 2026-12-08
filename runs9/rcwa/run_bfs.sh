#!/bin/bash
# sequential pruned GPU RCWA searches: run_bfs.sh "K R RG" ...  (both targets each; host memory capped; nice 19)
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
for spec in "$@"; do
  set -- $spec
  for L in "x = y*((z*y)*(x*(x*y)))" "x = ((y*x)*y)*(x*(y*z))"; do
    echo "start $(date +%H:%M:%S) K=$1 R=$2 RG=$3 $L" >> runs9/rcwa/run_bfs.log
    timeout 3600 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19 $PY -W ignore -m p9.gpu_rcwa_bfs "$L" $1 $2 $3 runs9/rcwa/bfs_targets.jsonl 300 >> runs9/rcwa/run_bfs.log 2>&1
    echo "EXIT $? $(date +%H:%M:%S)" >> runs9/rcwa/run_bfs.log
  done
done
