#!/bin/bash
# E20911 non-CIP hunt on the GPU (agent-derived run script, 2026-12-02 19:36). Information only: a non-CIP hit would
# show that starstar does not imply CIP equationally.  Fans must contain lines 0 and 1; forced values as in r4-r6.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
P="0,inf,1,-1,2,1/2,-2,-1/2,3,1/3,-3,-1/3"; FX="1,0:1;-1,0:-1;1,1:0;-1,-1:0"; X="E33273=x = (y*(((z*x)*x)*z))*y"
for spec in "6 std r6std" "7 mid r7mid" "4 wide r4wide_free"; do
  set -- $spec
  if [ "$3" = "r4wide_free" ]; then FIX=""; else FIX="$FX"; fi
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 --quiet nice -n 5 timeout 20000 $PY -m p9.gpu_hpl sweep \
    "x = (y*y)*(((z*x)*x)*z)" --nlines $1 --vals $2 --must 0,1 --pool "$P" --fix "$FIX" --extra "$X" \
    --out runs9/hpl/E20911_$3_gpu.jsonl > /dev/null 2>> runs9/hpl/gpu_e20911_big.err
  echo "$(date +%H:%M:%S) $3 done" >> runs9/hpl/gpu_e20911_big.log
done
