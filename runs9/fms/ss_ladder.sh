#!/bin/bash
# ss_ladder.sh N0 N1 WORKERS : no-model ladder for starstar-loops (= finite E20911 models, same size); agent-derived 2026-12-02.
# theory runs9/fms/E20911_ss_pure.p (loop + both divisions + rho + starstar), canonical row 1 (FMSAT_ROW=1), e = 0.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
S=runs9/fms/ladder_E20911ss.txt
for n in $(seq $1 $2); do
  out=runs9/fms/E20911ss_n$n.jsonl; t0=$(date +%s)
  FMSAT_ROW=1 systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 --quiet nice -n 19 timeout 10800 \
    $PY -m p9.fmsat run runs9/fms/E20911_ss_pure.p --n $n --const e=0 --workers $3 --prefix 4 --budget 300000 \
    --stop_on_sat --out $out > /dev/null 2>&1
  rc=$?; last=$(tail -1 $out | cut -c1-140); found=$(grep -c '"FOUND"' $out); sat=$(grep -c '"status": "SAT"' $out)
  echo "$(date +%H:%M:%S) n=$n rc=$rc secs=$(( $(date +%s) - t0 )) sat=$sat found=$found last=$last" >> $S
  if [ "$sat" != "0" ]; then echo "SAT RECORD at n=$n" >> $S; exit 0; fi
  if ! echo "$last" | grep -q '"done"'; then echo "STOP at n=$n (not finished)" >> $S; exit 0; fi
done
