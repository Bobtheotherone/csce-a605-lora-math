#!/bin/bash
# launch_cl6.sh SLICE ... : closure2 v8 (limit reduction R1/R2, bank + one-step vetting, clean shared cores) on slice
# files cl6/sNN.txt, memory-capped (agent-derived, 2026-12-02 ~16:45)
cd ~/val/grow && export GALAB=/home/team/val/lab && mkdir -p cl6
for s in "$@"; do
  (setsid nohup bash -c "ulimit -v 3500000; nice -n 5 timeout 10800 python3 -u closure2.py cl6/$s.txt . 700 700 0 3000000 2 cl6/cl_$s" > cl6/cl_$s.stdout 2>&1 < /dev/null &)
done
sleep 2; ps -eo args | grep -c "^python3 -u closure2"
