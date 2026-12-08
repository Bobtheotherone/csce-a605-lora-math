#!/bin/bash
# run_split.sh D MAX_STEPS LEAF_SECS WORKERS : resumable affine ★★ split, capped (RLIMIT_AS 3 GB per worker, parent 3.5 GB)
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
D=$1; MS=$2; LS=$3; W=$4
OUT=runs9/affstar/split_d${D}_ms${MS}.jsonl
LOG=runs9/affstar/split_d${D}_ms${MS}.log
ulimit -v 4500000
echo "start $(date +%H:%M:%S) d=$D ms=$MS leaf_secs=$LS workers=$W" >> $LOG
timeout 3300 nice -n 19 $PY -W ignore -m p9.affstar split $D $MS $LS $W $OUT >> $LOG 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> $LOG
