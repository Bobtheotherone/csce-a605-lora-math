#!/bin/bash
# chain_e23357d.sh (2026-12-03 08:1x): E23357 ladder on the FROZEN gen1sat_v5.py (sha256 ca8f27e1...) with the
# PROJECTED law encoding (--proj: O(n^4) clauses instead of O(n^5); equisatisfiable per cube; selftest 1,200,
# test_proj_shapes 2,135 tests / 786 with models, 0 mismatches; n = 11 4.4x, n = 12 ~11x over plain, same lemmas).
# n = 14 RESUMES from the 33 UNSAT cubes of the stopped v3 run (old lemma set is a subset; proj adds no constraint);
# n = 15 runs fresh.  6 workers, scope 20G, nice 19.  Continues only while UNSAT.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
LOG=runs9/gen1/run.log
OUT=runs9/gen1/E23357.jsonl
F="--noidem --noleftfix --norightfix --rownotsurj --gen-sqper --proj"
for n in 14 15; do
  R=""
  [ $n = 14 ] && R="--resume $OUT --resume-lemmas noidem,noleftfix,norightfix,rownotsurj,gen-sqper"
  echo "start $(date +%H:%M:%S) E23357 n=$n (v5 frozen, proj + rownotsurj + gen-sqper, W=6) $R" >> $LOG
  systemd-run --user --scope -q -p MemoryMax=20G -p MemorySwapMax=0 nice -n 19 $PY -u runs9/gen1/gen1sat_v5.py run \
    --law "x = ((y*x)*y)*(x*(y*z))" --n $n $F $R --workers 6 --depth 8 --secs 3600 --memgb 3.0 --out $OUT >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) E23357 n=$n" >> $LOG
  tail -n 3 $LOG | /usr/bin/grep -q '"status": "UNSAT"' || { echo "chain_d stops after n=$n (not UNSAT)" >> $LOG; break; }
done
