#!/bin/bash
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/tc
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
for L in "E23357:x = ((y*x)*y)*(x*(y*z))" "E23337:x = ((y*x)*x)*(z*(x*z))" "E17260:x = (y*x)*(z*(x*(z*z)))"; do
  nm=${L%%:*}; law=${L#*:}
  systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 nice -n 19 $PY -u tcsub.py "$nm" "$law" 4 10 400 30 sub_$nm.jsonl >> sub_$nm.log 2>&1
  echo "EXIT $? $(date +%H:%M:%S)" >> sub_$nm.log
done
