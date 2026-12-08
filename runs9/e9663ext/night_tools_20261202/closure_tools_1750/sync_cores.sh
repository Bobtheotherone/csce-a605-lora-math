#!/bin/bash
# sync_cores.sh DIR MINUTES: every 10 min, copy each VM's own closure cores (DIR/cl_s*.cores) to the other VM as
# DIR/cl_xvmN_sNN.cores (atomic: temp name, then mv), so both VMs' processes share all cores.
# v2 (~17:45): also the c* and lq slices (v1 copied only cl_s*.cores).
# Agent-derived tool, 2026-12-02 ~15:25.
D=$1; MIN=$2
SSHO="-i $HOME/.ssh/lean_gce_ed25519 -o BatchMode=yes -o ConnectTimeout=20 -o ControlMaster=auto -o ControlPath=$HOME/.ssh/cm-%r@%h-%p -o ControlPersist=3600"
H1=$(cat /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/lean_remote/host.txt); H2=team@<vm2-ip>
L=/tmp/claude-1001/-home-<user>-Documents/35cffed7-2294-4883-996c-bef7da20816e/scratchpad/g9663/sync_$D
mkdir -p $L/vm1 $L/vm2
end=$(( $(date +%s) + MIN * 60 ))
while [ $(date +%s) -lt $end ]; do
  sleep 600
  timeout 120 scp -q $SSHO "$H1:val/grow/$D/cl_[sc]*.cores" "$H1:val/grow/$D/cl_lq.cores" $L/vm1/ 2>/dev/null
  timeout 120 scp -q $SSHO "$H2:val/grow/$D/cl_[sc]*.cores" "$H2:val/grow/$D/cl_lq.cores" $L/vm2/ 2>/dev/null
  for pair in "vm1 $H2" "vm2 $H1"; do
    set -- $pair; src=$1; dst=$2
    ls $L/$src/*.cores >/dev/null 2>&1 || continue
    timeout 60 ssh $SSHO $dst "mkdir -p ~/val/grow/$D/tmp_sync" && timeout 120 scp -q $SSHO $L/$src/*.cores $dst:val/grow/$D/tmp_sync/ && \
      timeout 60 ssh $SSHO $dst "cd ~/val/grow/$D && for f in tmp_sync/cl_*.cores; do b=\$(basename \$f .cores); mv \$f cl_x${src}_\${b#cl_}.cores; done"
  done
  echo "$(date +%H:%M) synced: vm1 $(cat $L/vm1/*.cores 2>/dev/null | wc -l) cores, vm2 $(cat $L/vm2/*.cores 2>/dev/null | wc -l) cores" >> $L/sync.log
done
