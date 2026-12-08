#!/bin/bash
# runs9/tc/run_pow.sh: power-orbit relations f^i(g) = f^j(g), f in {s,l,r,q,p}, 0 <= i < j <= 24; two GPU processes
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/tc
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
run() {
  for L in "$@"; do
    nm=${L%%:*}; law=${L#*:}
    systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 nice -n 19 $PY -u tcpow.py "$nm" "$law" slrqp 24 400 30 pow_$nm.jsonl >> pow_$nm.log 2>&1
    echo "EXIT $? $(date +%H:%M:%S)" >> pow_$nm.log
  done
}
run "E23357:x = ((y*x)*y)*(x*(y*z))" "E17260:x = (y*x)*(z*(x*(z*z)))" &
run "E23337:x = ((y*x)*x)*(z*(x*z))" "E20911:x = (y*y)*(((z*x)*x)*z)" &
wait
