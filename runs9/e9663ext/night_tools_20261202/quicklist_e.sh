#!/bin/bash
# quicklist_e.sh DIR SECS PAR LISTFILE [MEM_MB] [TAG]: E prover (--auto) on the problems named in LISTFILE, PAR at a
# time; results DIR/quick_results_TAG.txt (outputs NAME.eout).  Agent-derived tool, 2026-12-02 (clock ~09:37).
. ~/atp/env.sh
D=$1; T=$2; P=$3; L=$4; M=${5:-3000}; TAG=${6:-E}
cd "$D" || exit 1
R=quick_results_$TAG.txt
xargs -P "$P" -I{} bash -c 'b=$(basename {} .p); nice -n 5 timeout '"$((T+10))"' eprover --auto --cpu-limit='"$T"' --memory-limit='"$M"' -s --proof-object {}.p > $b.eout 2>&1; echo "$b $(grep -m1 -o "SZS status [A-Za-z]*" $b.eout)" >> '"$R" < "$L"
echo ALLDONE >> "$R"
