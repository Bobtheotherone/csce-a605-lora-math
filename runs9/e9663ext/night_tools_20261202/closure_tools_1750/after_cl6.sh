#!/bin/bash
# after_cl6.sh STEP: the decisive round-2 measurement on the full cl6 pool (agent-derived, 2026-12-02 ~17:50).
#   collect : copy every VM's own cl6 cores (cl_s*, cl_c*, cl_lq) here (cl6_final/vm1, vm2) and integrate them
#             (dedupe + implied, prefix C6) -> c6_spec.txt / c6_map.txt; pool spec = clean_spec4 + c6 -> pool_spec.txt
#   val     : on both VMs, valcores.py on the C6 cores (fresh streamed states, 8 + 4 capped processes, 1500 s)
#   req     : on VM1, houdini_req.py in 12 slices over pool_spec (KNOWN = lq_variants + pool_spec)
# Each step is run by hand after the previous one has been checked (no blind chaining).
SP=/tmp/claude-1001/-home-<user>-Documents/35cffed7-2294-4883-996c-bef7da20816e/scratchpad/g9663
SSHO="-i $HOME/.ssh/lean_gce_ed25519 -o BatchMode=yes -o ConnectTimeout=20 -o ControlMaster=auto -o ControlPath=$HOME/.ssh/cm-%r@%h-%p -o ControlPersist=3600"
H1=$(cat /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/lean_remote/host.txt); H2=team@<vm2-ip>
cd $SP || exit 1
case "$1" in
collect)
  mkdir -p cl6_final/vm1 cl6_final/vm2
  timeout 120 scp -q $SSHO "$H1:val/grow/cl6/cl_[sc]*.cores" "$H1:val/grow/cl6/cl_lq.cores" cl6_final/vm1/ 2>/dev/null
  timeout 120 scp -q $SSHO "$H2:val/grow/cl6/cl_[sc]*.cores" cl6_final/vm2/ 2>/dev/null
  ls cl6_final/vm1 cl6_final/vm2 | wc -l
  cat cl6_final/vm*/*.cores | wc -l
  (ulimit -v 2500000; timeout 280 nice -n 19 python3 integrate.py --prefix C6 c6_spec.txt c6_map.txt cl6_final/vm1/*.cores cl6_final/vm2/*.cores | tail -2)
  cat clean_spec4.txt c6_spec.txt > pool_spec.txt
  wc -l c6_spec.txt pool_spec.txt
  ;;
val)
  for h in $H1 $H2; do scp -q $SSHO c6_spec.txt hard_states.txt $h:val/grow/; done
  timeout 60 ssh $SSHO $H1 'cd ~/val/grow && mkdir -p vc6 && export GALAB=/home/team/val/lab && for i in 0 1 2 3 4 5 6 7; do (setsid nohup bash -c "ulimit -v 3000000; nice -n 5 timeout 1700 python3 valcores.py 1500 $((8100000 + i * 100000)) c6_spec.txt vc6/vc_$i.txt" > vc6/vc_$i.stdout 2>&1 < /dev/null &); done; sleep 2; ps -eo args | grep -c "^python3 valcores"'
  timeout 60 ssh $SSHO $H2 'cd ~/val/grow && mkdir -p vc6 && export GALAB=/home/team/val/lab && for i in 8 9 10 11 12 13; do (setsid nohup bash -c "ulimit -v 3500000; nice -n 5 timeout 1700 python3 valcores.py 1500 $((8100000 + i * 100000)) c6_spec.txt vc6/vc_$i.txt" > vc6/vc_$i.stdout 2>&1 < /dev/null &); done; sleep 2; ps -eo args | grep -c "^python3 valcores"'
  ;;
req)
  scp -q $SSHO pool_spec.txt houdini_req.py houdini_merge.py $H1:val/grow/
  timeout 60 ssh $SSHO $H1 'cd ~/val/grow && mkdir -p hreq && export GALAB=/home/team/val/lab && for i in 0 1 2 3 4 5 6 7 8 9 10 11; do (setsid nohup bash -c "ulimit -v 1500000; nice -n 5 timeout 5400 python3 houdini_req.py g28d_now lq_variants.txt,pool_spec.txt pool_spec.txt $i 12 hreq/r$i.json" > hreq/r$i.stdout 2>&1 < /dev/null &); done; sleep 2; ps -eo args | grep -c "^python3 houdini_req"'
  ;;
*)
  echo "usage: after_cl6.sh collect|val|req"
  ;;
esac
