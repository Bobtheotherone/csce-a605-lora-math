#!/bin/bash
# E20911: does a homogeneous PL star-loop WITHOUT CIP exist?  fans containing lines 0 and 1, forced values at
# (+-1,0) and (+-1,+-1); every hit checked for E33273 (= CIP).  agent-derived run script, 2026-12-02
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab && . ../../labenv.sh
L="x = (y*y)*(((z*x)*x)*z)"; X="E33273=x = (y*(((z*x)*x)*z))*y"; F="1,0:1;-1,0:-1;1,1:0;-1,-1:0"
P="0,inf,1,-1,2,1/2,-2,-1/2,3,1/3,-3,-1/3"
run() { (ulimit -v 3000000; nice -n 19 timeout 14000 $PY -m p9.hpl sweep "$L" --must 0,1 --pool $P --fix "$F" --extra "$X" "$@" > /dev/null 2>>runs9/hpl/e20911_rich.err); }
for s in 0 1; do run --nlines 4 --vals wide --slice $s/2 --out runs9/hpl/E20911_r4.jsonl & done
for s in 0 1 2; do run --nlines 5 --vals wide --slice $s/3 --out runs9/hpl/E20911_r5.jsonl & done
for s in 0 1 2; do run --nlines 6 --vals std --slice $s/3 --out runs9/hpl/E20911_r6.jsonl & done
wait
echo "rich done $(date)" >> runs9/hpl/e20911_rich.done
