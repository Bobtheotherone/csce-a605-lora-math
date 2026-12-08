#!/bin/bash
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/cayley2o
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
systemd-run --user --scope -q -p MemoryMax=15G -p MemorySwapMax=0 nice -n 19 $PY -u run_c2o.py 8 31 900 3 results.jsonl E23357 >> run_c2o_1.log 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> run_c2o_1.log
