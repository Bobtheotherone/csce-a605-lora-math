#!/bin/bash
# E20911 6-line fans (lines 0 and 1 forced), value set 'mid' (9 values; 9^8 = 43M tuples per fan); agent-derived run script
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab && . ../../labenv.sh
L="x = (y*y)*(((z*x)*x)*z)"; X="E33273=x = (y*(((z*x)*x)*z))*y"; F="1,0:1;-1,0:-1;1,1:0;-1,-1:0"
P="0,inf,1,-1,2,1/2,-2,-1/2,3,1/3,-3,-1/3"
for s in 0 1 2; do (ulimit -v 3000000; nice -n 19 timeout 14000 $PY -m p9.hpl sweep "$L" --must 0,1 --pool $P --fix "$F" --extra "$X" --nlines 6 --vals mid --slice $s/3 --out runs9/hpl/E20911_r6.jsonl > /dev/null 2>>runs9/hpl/e20911_rich.err) & done
wait
echo "r6 done $(date)" >> runs9/hpl/e20911_rich.done
