#!/bin/bash
# run_gcd.sh "LAW K R C" ... : translation-invariant RCWA searches with the gcd slope lemma (gcd(a_r, K) > 1)
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. ../../labenv.sh
for spec in "$@"; do
  set -- $spec
  echo "start $(date +%H:%M:%S) $spec gcd" >> runs9/tirwca/run.log
  timeout 3300 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19 $PY -W ignore -m p9.tirwca $1 $2 $3 $4 runs9/tirwca/results.jsonl gcd >> runs9/tirwca/run.log 2>&1
  echo "EXIT $? $(date +%H:%M:%S) $spec gcd" >> runs9/tirwca/run.log
done
