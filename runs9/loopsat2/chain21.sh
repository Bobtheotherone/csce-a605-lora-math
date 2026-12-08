#!/bin/bash
# start E20911 order 21 when the order-20 cube driver (PID $1) has exited and order 20 is complete
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
while kill -0 "$1" 2>/dev/null; do sleep 20; done
n=$($PY -c "
import json
s = set()
for l in open('runs9/loopsat2/n20.jsonl'):
    r = json.loads(l)
    if r.get('status') == 'UNSAT': s.add(tuple(r['cycles']))
print(len(s))")
sat=$(grep -c '"status": "SAT"' runs9/loopsat2/n20.jsonl)
echo "$(date +%H:%M:%S) order 20 driver exited: $n of 10 types UNSAT, SAT records: $sat" >> runs9/loopsat2/n21.log
if [ "$n" = "10" ] && [ "$sat" = "0" ]; then
  echo "$(date +%H:%M:%S) starting order 21" >> runs9/loopsat2/n21.log
  exec systemd-run --user --scope -q -p MemoryMax=40G -p MemorySwapMax=0 nice -n 19 $PY runs9/loopsat2/order_cubes.py 21 900 2 runs9/loopsat2/n21.jsonl >> runs9/loopsat2/n21.log 2>&1
else
  echo "$(date +%H:%M:%S) NOT starting order 21 (order 20 incomplete or SAT) - needs attention" >> runs9/loopsat2/n21.log
fi
