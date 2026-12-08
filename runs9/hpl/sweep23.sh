#!/bin/bash
# hpl sweep, 2- and 3-line fans, wide values, five laws, two slices each (agent-derived run script, 2026-12-02)
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab && . ../../labenv.sh
declare -A LAW
LAW[E9663]="x = y*((z*y)*(x*(x*y)))"
LAW[E23357]="x = ((y*x)*y)*(x*(y*z))"
LAW[E20911]="x = (y*y)*(((z*x)*x)*z)"
LAW[E17260]="x = (y*x)*(z*(x*(z*z)))"
LAW[E23337]="x = ((y*x)*x)*(z*(x*z))"
for k in E9663 E23357 E20911 E17260 E23337; do
  for s in 0 1; do
    (ulimit -v 3000000; nice -n 19 timeout 7200 $PY -m p9.hpl sweep "${LAW[$k]}" --nlines 2 --vals wide --slice $s/2 --out runs9/hpl/${k}_n2.jsonl > /dev/null 2>runs9/hpl/${k}_n2_$s.err;
     nice -n 19 timeout 7200 $PY -m p9.hpl sweep "${LAW[$k]}" --nlines 3 --vals wide --slice $s/2 --out runs9/hpl/${k}_n3.jsonl > /dev/null 2>runs9/hpl/${k}_n3_$s.err) &
  done
done
wait
echo "sweep23 done $(date)" >> runs9/hpl/sweep23.done
