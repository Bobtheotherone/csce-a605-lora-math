#!/bin/bash
# z3one.sh NAME (cwd = problem dir): z3 on NAME.p (SMT-LIB via tptp2smt.py); if unsat, Vampire re-proves NAME.p restricted
# to z3's unsat core (core/NAME.p).  Appends "NAME z3:<result> [vampire:<SZS status>]" to z3_results.txt.
# Agent-derived tool, 2026-12-02 (clock ~09:30).  Human-written (rule A1): Claude, lab agent.
. ~/atp/env.sh
b=$1; T=${Z3T:-10}; VT=${VT:-60}
python3 ~/night/tptp2smt.py "$b.p" > "z3/$b.smt2" 2> "z3/$b.err" || { echo "$b z3:convert-error" >> z3_results.txt; exit 0; }
nice -n 5 timeout $((T+15)) z3 -T:$T -memory:3000 "z3/$b.smt2" > "z3/$b.z3" 2>&1
r=$(head -1 "z3/$b.z3")
if [ "$r" = "unsat" ]; then
  names=$(sed -n 2p "z3/$b.z3" | tr -d '()' | sed 's/ax_//g')
  python3 ~/night/corefile.py "$b.p" "core/$b.p" $names > /dev/null
  nice -n 5 timeout $((VT+10)) vampire --mode casc --cores 1 -m 3000 -t ${VT}s "core/$b.p" > "core/$b.out" 2>&1
  echo "$b z3:unsat vampire:$(grep -m1 -o 'SZS status [A-Za-z]*' "core/$b.out" | sed 's/SZS status //')" >> z3_results.txt
else
  echo "$b z3:${r:-none}" >> z3_results.txt
fi
