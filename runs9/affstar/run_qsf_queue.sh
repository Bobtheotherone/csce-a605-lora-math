#!/bin/bash
# run_qsf_queue.sh : after the projective (prime) queue has finished, the GF(q) projective semifield splits
# (orders 73, 91, 85), 7 workers, 120 s per leaf, 3300 s per target, resumable; log lines go to psf_runs.log
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
LOG=runs9/affstar/psf_runs.log
while ! /usr/bin/grep -q '^EXIT .* p=5 d=4 ms=3' $LOG; do sleep 20; done
ulimit -v 4500000
for spec in "8 3 2" "9 3 2" "4 4 3"; do
  set -- $spec
  OUT=runs9/affstar/qsf_q$1_d$2_ms$3.jsonl
  echo "start $(date +%H:%M:%S) q=$1 d=$2 ms=$3" >> $LOG
  timeout 3300 nice -n 19 $PY -W ignore -m p9.qsfstar split $1 $2 $3 120 7 $OUT >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) q=$1 d=$2 ms=$3" >> $LOG
done
