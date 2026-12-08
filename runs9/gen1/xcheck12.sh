#!/bin/bash
# 2026-12-03 08:2x: re-verify the n = 12 bounds of E23357 and E23337 with the PROJECTED law encoding (v5 --proj), an
# encoding independent of the one that produced them, and measure the gain at n = 12 (plain E23337 n = 12: 8,678
# cube-s; E23357 n = 12 with the same lemma set measured by the plain run below).
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
LOG=runs9/gen1/xcheck12.log
run() {  # name law flags...
  local name=$1 law=$2; shift 2
  echo "start $(date +%H:%M:%S) $name" >> $LOG
  systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 nice -n 19 $PY -u runs9/gen1/gen1sat_v5.py run \
     --law "$law" --n 12 "$@" --workers 2 --depth 8 --secs 3600 --memgb 2.5 --out runs9/gen1/xcheck12_$name.jsonl >> $LOG 2>&1
  echo "EXIT $? $(date +%H:%M:%S) $name" >> $LOG
}
run E23337proj "x = ((y*x)*x)*(z*(x*z))" --gen-nonidem --f23337 --proj &
run E23357proj "x = ((y*x)*y)*(x*(y*z))" --noidem --noleftfix --norightfix --rownotsurj --gen-sqper --proj &
run E23357plain "x = ((y*x)*y)*(x*(y*z))" --noidem --noleftfix --norightfix --rownotsurj --gen-sqper &
wait
echo "xcheck12 done $(date +%H:%M:%S)" >> $LOG
