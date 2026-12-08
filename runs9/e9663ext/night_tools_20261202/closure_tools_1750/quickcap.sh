#!/bin/bash
# quickcap.sh DIR SECS PAR LISTFILE MEM_MB TAG: like ~/night/quicklist.sh (Vampire casc, PAR at a time) but every
# worker runs under ulimit -v (MEM_MB + 300 MB) as the VM rule requires (agent-derived tool, 2026-12-02 ~15:20).
# Results: DIR/quick_results_TAG.txt ("NAME SZS status ..."), outputs NAME.out; "ALLDONE" at the end.
. ~/atp/env.sh
D=$1; T=$2; P=$3; L=$4; M=${5:-1500}; TAG=${6:-cap}
cd "$D" || exit 1
R=quick_results_$TAG.txt
export T M R
xargs -P "$P" -I{} bash -c 'b=$(basename {} .p); ulimit -v $(( (M + 300) * 1024 )); nice -n 5 timeout $((T+10)) vampire --mode casc --cores 1 -m $M -t ${T}s $b.p > $b.out 2>&1; echo "$b $(grep -m1 -o "SZS status [A-Za-z]*" $b.out)" >> $R' < "$L"
echo ALLDONE >> "$R"
