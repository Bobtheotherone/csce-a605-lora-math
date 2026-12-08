#!/bin/bash
# chain_e17260d.sh (2026-12-03 08:4x): E17260 ladder on the FROZEN gen1sat_v6.py (sha256 36fd501b...): projected law
# encoding (--proj) + the E17260 lemma block on the SAME image literals (--e17260p; random-table check 3,320 positive /
# 4,868 negative tables at n = 6-8, 0 disagreements; n = 11 2.2x; 7 hardest n = 12 cubes 1.52x).
# n = 13 resumes from the E17260 log (old lemma sets with e17260 are covered: same constraints), then n = 14.
# 3 workers, scope 12G, nice 19.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
LOG=runs9/gen1/run_e17260.log
OUT=runs9/gen1/E17260.jsonl
for n in 13 14; do
  R=""
  [ $n = 13 ] && R="--resume $OUT --resume-lemmas noidem,e17260,gen-sqper"
  echo "start $(date +%H:%M:%S) E17260 n=$n (v6 frozen, proj + e17260p + noidem + gen-sqper, W=3) $R" >> $LOG
  systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 nice -n 19 $PY -u runs9/gen1/gen1sat_v6.py run \
    --law "x = (y*x)*(z*(x*(z*z)))" --n $n --noidem --e17260p --gen-sqper --proj $R --workers 3 --depth 8 \
    --secs 3600 --memgb 3.5 --out $OUT >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) E17260 n=$n" >> $LOG
  tail -n 3 $LOG | /usr/bin/grep -q '"status": "UNSAT"' || { echo "chain_e17260d stops after n=$n (not UNSAT)" >> $LOG; break; }
done
