#!/bin/bash
# runs9/tc/run_sweep6.sh: four single-relation sweeps (<= 6 leaves), one GPU process per law, memory-capped
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/tc
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
run() {
  systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 nice -n 19 $PY -u tcsweep.py "$1" "$2" 6 400 30 sweep6_$1.jsonl > sweep6_$1.log 2>&1
  echo "EXIT $? $(date +%H:%M:%S)" >> sweep6_$1.log
}
run E23357 "x = ((y*x)*y)*(x*(y*z))" &
run E23337 "x = ((y*x)*x)*(z*(x*z))" &
run E17260 "x = (y*x)*(z*(x*(z*z)))" &
run E20911 "x = (y*y)*(((z*x)*x)*z)" &
wait
