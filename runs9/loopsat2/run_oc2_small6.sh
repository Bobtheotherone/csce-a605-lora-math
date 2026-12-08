#!/bin/bash
# order 21, resumable driver, "small" order (many-cycle types first), 6 workers (07:03 rebalance; PDEATHSIG workers), scope 24G, nice 19
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
echo "$(date +%H:%M:%S) oc2 small start (W=6)" >> runs9/loopsat2/n21.log
systemd-run --user --scope -q -p MemoryMax=24G -p MemorySwapMax=0 nice -n 19 $PY -u runs9/loopsat2/order_cubes2.py 21 900 2 runs9/loopsat2/n21.jsonl small 6 >> runs9/loopsat2/n21.log 2>&1
echo "$(date +%H:%M:%S) oc2 small EXIT $?" >> runs9/loopsat2/n21.log
