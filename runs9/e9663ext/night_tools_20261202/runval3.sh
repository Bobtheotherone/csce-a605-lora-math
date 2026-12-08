#!/bin/bash
# runval3.sh TAG FORMS SECONDS NPROC PADV : NPROC member-validation processes, distinct seed lanes, 3.5 GB each, niced
TAG=$1; FORMS=$2; SECS=$3; N=$4; PADV=$5
cd ~/val && mkdir -p out
export PYTHONPATH=$HOME/val/lab:$HOME/val/lab/runs9/e9663ext:$HOME/val/scratch
for i in $(seq 0 $((N-1))); do
  ( ulimit -v 3500000; nice -n 10 timeout $((SECS+120)) python3 scratch/advmem3.py $FORMS $SECS $((5000000+100000*(i+1))) 1 $PADV > out/${TAG}_$i.txt 2>&1 ) &
done
wait
echo ALLDONE > out/${TAG}_ALLDONE
