#!/bin/bash
# order-4 extra identities (<= 3 variables): Prover9 collapse filter, 4 workers (start after the Cayley sweep ends)
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/subfin
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
(ulimit -v 8000000; nice -n 19 $PY filter.py 4 3 4 filter_o4.jsonl > filter_o4.log 2>&1)
echo "EXIT $? $(date +%H:%M:%S)" >> filter_o4.log
