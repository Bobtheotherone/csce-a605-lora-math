#!/bin/bash
# order 21, resumable driver, "big" order (the 20-cycle and two-cycle types first), W workers (arg 1, default 6),
# scope 24G, nice 19. Claims keep it off the types the "small" instance runs.
W=${1:-6}
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
echo "$(date +%H:%M:%S) oc2 big start (W=$W)" >> runs9/loopsat2/n21.log
systemd-run --user --scope -q -p MemoryMax=24G -p MemorySwapMax=0 nice -n 19 $PY -u runs9/loopsat2/order_cubes2.py 21 900 2 runs9/loopsat2/n21.jsonl big $W >> runs9/loopsat2/n21.log 2>&1
echo "$(date +%H:%M:%S) oc2 big EXIT $?" >> runs9/loopsat2/n21.log
