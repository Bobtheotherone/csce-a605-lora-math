#!/bin/bash
# run_bfs2.sh "LAWKEY K R RG LIMIT" ... : sequential pruned GPU RCWA searches with time limits (partial summaries)
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
for spec in "$@"; do
  set -- $spec
  case $1 in E9663) L="x = y*((z*y)*(x*(x*y)))";; E23357) L="x = ((y*x)*y)*(x*(y*z))";; esac
  echo "start $(date +%H:%M:%S) $1 K=$2 R=$3 RG=$4 limit=$5" >> runs9/rcwa/run_bfs.log
  timeout $(( $5 + 600 )) systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19 $PY -W ignore -m p9.gpu_rcwa_bfs "$L" $2 $3 $4 runs9/rcwa/bfs_targets.jsonl 300 $5 >> runs9/rcwa/run_bfs.log 2>&1
  echo "EXIT $? $(date +%H:%M:%S)" >> runs9/rcwa/run_bfs.log
done
