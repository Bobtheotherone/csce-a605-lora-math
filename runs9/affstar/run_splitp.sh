#!/bin/bash
# run_splitp.sh P D MAX_STEPS LEAF_SECS WORKERS : resumable affine ★★ split over F_P (p9.affstarp), capped
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
P=$1; D=$2; MS=$3; LS=$4; W=$5
OUT=runs9/affstar/splitp_p${P}_d${D}_ms${MS}.jsonl
LOG=runs9/affstar/splitp_p${P}_d${D}_ms${MS}.log
ulimit -v 4500000
echo "start $(date +%H:%M:%S) p=$P d=$D ms=$MS leaf_secs=$LS workers=$W" >> $LOG
timeout 3300 nice -n 19 $PY -W ignore -m p9.affstarp split $P $D $MS $LS $W $OUT >> $LOG 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> $LOG
