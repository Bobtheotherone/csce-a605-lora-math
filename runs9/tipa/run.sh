#!/bin/bash
# run.sh "LAW K NMIN NMAX" ... : finite piecewise-affine TI sweeps on the GPU (capped), one after another
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
for spec in "$@"; do
  set -- $spec
  echo "start $(date +%H:%M:%S) $spec" >> runs9/tipa/run.log
  timeout 5400 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19 $PY -W ignore -m p9.tipa $1 $2 $3 $4 runs9/tipa/results.jsonl >> runs9/tipa/run.log 2>&1
  echo "EXIT $? $(date +%H:%M:%S) $spec" >> runs9/tipa/run.log
done
