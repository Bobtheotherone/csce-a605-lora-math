#!/bin/bash
# after_e23337b.sh (agent-derived, 2026-12-02): once the E23337 n=11 plain cross-checks are logged, stop the E23337
# ladder (n=12 extrapolates to ~45 h) and give its cores to sweep_adaptive (WORKERS 11 -> 18).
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
echo 18 > runs9/semireg/WORKERS
echo "$(date +%H:%M:%S) WORKERS -> 18" >> runs9/semireg/after_e23337.log
