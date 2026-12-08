#!/bin/bash
# passes.sh DIR PAR LISTFILE SECS STRATS_FILE TAG [SKIPFILE...]
# One pass per strategy (vampire --decode, SECS each, 3 GB, PAR workers) over the problems of LISTFILE that are not yet
# proved: proved = listed as "NAME SZS status Theorem" in DIR/quick_results_TAG.txt or in any SKIPFILE (other runs).
# Successes: DIR/NAME.pout and "NAME SZS status Theorem <pass>" in DIR/quick_results_TAG.txt; failures are logged in
# DIR/passlog_TAG.txt.  "ALLDONE" at the end.  Unlike portfolio.sh, every strategy sees every open problem before the
# next strategy starts, so cheap wins arrive first across the whole list.
# Agent-derived tool, 2026-12-02 (clock ~10:00).  Human-written (rule A1): Claude, lab agent.
D=$1; P=$2; L=$3; T=$4; SF=$5; TAG=$6; shift 6
cd "$D" || exit 1
touch quick_results_$TAG.txt passlog_$TAG.txt
export T TAG
i=0
while read -r s; do
  i=$((i+1)); export S="$s" I=$i
  cat quick_results_$TAG.txt "$@" 2>/dev/null | grep "status Theorem" | cut -d" " -f1 | sort -u > .proved_$TAG.txt
  grep -vxF -f .proved_$TAG.txt "$L" > .todo_$TAG.txt
  echo "pass $i: $(wc -l < .todo_$TAG.txt) open, strategy $s" >> passlog_$TAG.txt
  xargs -P "$P" -I{} bash -c '. ~/atp/env.sh; b={}; nice -n 5 timeout $((T+5)) vampire --decode "$S" -t ${T}s -m 3000 $b.p > $b.pout.tmp 2>&1; if grep -q "SZS status Theorem" $b.pout.tmp; then mv $b.pout.tmp $b.pout; echo "$b SZS status Theorem $I" >> quick_results_$TAG.txt; else rm -f $b.pout.tmp; echo "$b GaveUp $I" >> passlog_$TAG.txt; fi' < .todo_$TAG.txt
done < "$SF"
echo ALLDONE >> quick_results_$TAG.txt
