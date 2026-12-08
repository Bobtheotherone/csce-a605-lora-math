#!/bin/bash
# run_psf_resume.sh : after the GF(q) queue (its last item q=4 d=4), resume the order-121 split (p=3, d=5, ms=4):
# leaves not yet decided plus the OPEN ones, now 300 s per leaf (OPEN at 120 s before), 7 workers, up to 3 h; then
# the order-156 split (p=5, d=4, ms=3) the same way if it was cut by its time limit.  Log: psf_runs.log
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
LOG=runs9/affstar/psf_runs.log
while ! /usr/bin/grep -q '^EXIT .* q=4 d=4 ms=3' $LOG; do sleep 30; done
ulimit -v 4500000
for spec in "3 5 4" "5 4 3"; do
  set -- $spec
  OUT=runs9/affstar/psf_p$1_d$2_ms$3.jsonl
  echo "start $(date +%H:%M:%S) RESUME p=$1 d=$2 ms=$3 (300 s per leaf)" >> $LOG
  timeout 10800 nice -n 19 $PY -W ignore -m p9.psfstar split $1 $2 $3 300 7 $OUT >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) RESUME p=$1 d=$2 ms=$3" >> $LOG
done
