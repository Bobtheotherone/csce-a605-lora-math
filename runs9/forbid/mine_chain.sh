#!/bin/bash
# forbidden-configuration mining (v2: realizable and instance filters; Prover9, 10 s per candidate, 3 threads, each Prover9 capped at 2 GB, nice 19)
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
for L in E23357 E23337 E17260; do
  echo "start $(date +%H:%M:%S) $L" >> runs9/forbid/run.log
  systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 nice -n 19 $PY -u runs9/forbid/forbid_mine_v2.py $L runs9/forbid/mined.jsonl 10 3 4 4 >> runs9/forbid/run.log 2>&1
  echo "EXIT $? $(date +%H:%M:%S) $L" >> runs9/forbid/run.log
done
