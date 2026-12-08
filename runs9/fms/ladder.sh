#!/bin/bash
# ladder.sh LAW_KEY N0 N1 WORKERS : finite-model ladder with p9.fmsat (agent-derived run script, 2026-12-02 ~19:52).
# For n = N0..N1 runs every case of the law; stops at the first case that does not finish (timeout) or finds a model.
# Summary lines go to runs9/fms/ladder_<LAW>.txt ; full cube logs to runs9/fms/<LAW>_n<n>_<case>.jsonl.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
K=$1; N0=$2; N1=$3; W=$4; TO=${5:-7200}
S=runs9/fms/ladder_$K.txt
case $K in
  E23337) L="x = ((y*x)*x)*(z*(x*z))"
    CASES=("A|runs9/night/E23337/reduced_AB.p|e=0|m(X,Y) != X;m(X,Y) != Y|self,zero"
           "B|runs9/night/E23337/reduced_AB.p|e=0|m(e,e) = e|e_idem,zero_except0,self_except0"
           "Aplain|runs9/fms/E23337_plain.p|e=0|m(X,Y) != X;m(X,Y) != Y|self,zero"
           "Bplain|runs9/fms/E23337_plain.p|e=0|m(e,e) = e;m(X,X) != X | X = e;m(X,Y) != X | X = e;m(X,Y) != X | Y = e;m(X,Y) != Y | Y = e|e_idem,self_except0") ;;
  E17260) L="x = (y*x)*(z*(x*(z*z)))"
    # fm_d_wlog.p uses the deletion lemma for a LEAST-size model: valid when climbing sizes from 12 (<= 11 excluded)
    CASES=("D|runs9/night/E17260/fm_d_wlog.p||m(X,X) != X|"
           "Aplain|runs9/night/E17260/fm_a_plain.p||m(X,X) != X|") ;;
  E23357) L="x = ((y*x)*y)*(x*(y*z))"
    CASES=("R|runs9/fms/E23357_red.p||m(X,Y) != Y|self,zero") ;;
esac
for n in $(seq $N0 $N1); do
  for c in "${CASES[@]}"; do
    IFS='|' read -r name th cst ext fb <<< "$c"
    out=runs9/fms/${K}_n${n}_${name}.jsonl
    t0=$(date +%s)
    systemd-run --user --scope -p MemoryMax=20G -p MemorySwapMax=0 --quiet nice -n 19 timeout $TO $PY -m p9.fmsat run $th \
      --n $n --const "$cst" --law "$L" --extra "$ext" --forbid0 "$fb" --workers $W --prefix 4 --budget 300000 \
      --stop_on_sat --out $out > /dev/null 2>&1
    rc=$?; dt=$(( $(date +%s) - t0 ))
    last=$(tail -1 $out | cut -c1-160)
    found=$(grep -c '"FOUND"' $out)
    echo "$(date +%H:%M:%S) $K n=$n case=$name rc=$rc secs=$dt found=$found last=$last" >> $S
    if [ "$found" != "0" ]; then echo "MODEL FOUND" >> $S; exit 0; fi
    if ! echo "$last" | grep -q '"done"'; then echo "STOP: case $name n=$n did not finish" >> $S; exit 0; fi
  done
done
