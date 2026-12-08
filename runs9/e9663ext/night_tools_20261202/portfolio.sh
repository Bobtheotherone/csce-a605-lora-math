#!/bin/bash
# portfolio.sh DIR PAR LISTFILE SECS_EACH [TAG]: for each problem, the strategies of ~/night/strats.txt in order
# (vampire --decode, SECS_EACH each, 3 GB) until one proves it.  Results DIR/quick_results_TAG.txt:
# "NAME SZS status Theorem <strategy-index>" or "NAME SZS status GaveUp".  Output of the success: DIR/NAME.pout
# Agent-derived tool, 2026-12-02 (clock ~09:40).  Human-written (rule A1): Claude, lab agent.
D=$1; P=$2; L=$3; T=$4; TAG=${5:-PF}
cd "$D" || exit 1
export T TAG
xargs -P "$P" -I{} bash -c '. ~/atp/env.sh; b=$(basename {} .p); i=0; while read -r s; do i=$((i+1)); nice -n 5 timeout $((T+5)) vampire --decode "$s" -t ${T}s -m 3000 $b.p > $b.pout.tmp 2>&1; if grep -q "SZS status Theorem" $b.pout.tmp; then mv $b.pout.tmp $b.pout; echo "$b SZS status Theorem $i" >> quick_results_$TAG.txt; exit 0; fi; done < ~/night/strats.txt; rm -f $b.pout.tmp; echo "$b SZS status GaveUp" >> quick_results_$TAG.txt' < "$L"
echo ALLDONE >> quick_results_$TAG.txt
