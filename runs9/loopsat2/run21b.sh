#!/bin/bash
# second order-21 instance (claims protect against running the same type twice); cheap types first, 3 workers
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
systemd-run --user --scope -q -p MemoryMax=14G -p MemorySwapMax=0 nice -n 19 $PY -u runs9/loopsat2/order_cubes2.py 21 900 2 runs9/loopsat2/n21.jsonl small 3 >> runs9/loopsat2/n21b.log 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> runs9/loopsat2/n21b.log
