#!/bin/bash
# after_e23337.sh (agent-derived, 2026-12-02): when the E23337 n=11 cross-checks are logged (or the ladder stopped),
# stop the E23337 ladder (its n=12 step is extrapolated at ~45 h, infeasible tonight) and start the non-cyclic
# group sweep on the freed cores.  Process tree found by exact argv match (not by a pattern on this script's argv).
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
L=runs9/fms/ladder_E23337.txt
until grep -q -E "n=11 case=Bplain|STOP" $L; do sleep 30; done
desc() { local p=$1; echo $p; for c in $(ps -o pid= --ppid $p); do desc $c; done; }
for p in $(ps -eo pid=,args= | awk '$2=="/bin/bash" && $3=="runs9/fms/ladder.sh" && $4=="E23337" {print $1}'); do
  pids=$(desc $p)
  kill $pids 2>/dev/null
  echo "$(date +%H:%M:%S) stopped E23337 ladder tree: $pids" >> runs9/semireg/after_e23337.log
done
echo "$(date +%H:%M:%S) E23337 ladder stopped after n=11 (n=12 infeasible tonight, ~x40 per size)" >> $L
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
systemd-run --user --scope -p MemoryMax=24G -p MemorySwapMax=0 --quiet nice -n 19 $PY runs9/semireg/sweep_groups.py 7 1200 \
  > runs9/semireg/sweep_groups.log 2>&1
echo "$(date +%H:%M:%S) sweep_groups finished" >> runs9/semireg/after_e23337.log
