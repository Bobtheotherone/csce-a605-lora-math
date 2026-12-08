#!/bin/bash
# run_psf_queue.sh : waits until the order-127 semifield run has exited, then runs the projective semifield splits
# one after another (7 workers, 120 s per leaf, 3300 s per target), each resumable; log lines go to psf_runs.log
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
LOG=runs9/affstar/psf_runs.log
while ! /usr/bin/grep -q '^EXIT' runs9/affstar/sf_d7_ms6.log; do sleep 20; done
ulimit -v 4500000
for spec in "5 3 9" "3 4 4" "7 3 3" "11 3 2" "13 3 2" "3 5 4" "5 4 3"; do
  set -- $spec
  OUT=runs9/affstar/psf_p$1_d$2_ms$3.jsonl
  echo "start $(date +%H:%M:%S) p=$1 d=$2 ms=$3" >> $LOG
  timeout 3300 nice -n 19 $PY -W ignore -m p9.psfstar split $1 $2 $3 120 7 $OUT >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) p=$1 d=$2 ms=$3" >> $LOG
done
