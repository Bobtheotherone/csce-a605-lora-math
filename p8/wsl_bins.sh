#!/bin/bash
# Phase 8: working copies of the prover binaries on the WSL-native disk (starting a 10 MB binary from /mnt/d goes
# through the 9p file bridge on every run).  Nothing is installed: the copies live in ~/p8bin.
set -e
EXT=/mnt/d/Claude/Project_LoRA/lab/external
mkdir -p ~/p8bin
cp -u $EXT/twee/twee-2.6.1-linux-amd64/twee ~/p8bin/twee
cp -u $EXT/vampire_linux/vampire ~/p8bin/vampire
cp -u $EXT/prover9/usr/bin/prover9 ~/p8bin/prover9
cp -u $EXT/prover9/usr/lib/x86_64-linux-gnu/libladr.so.4* ~/p8bin/
ls -la ~/p8bin
cd /tmp
printf 'fof(law,axiom,![X,Y]:(X=m(m(Y,X),X))).\nfof(goal,conjecture,![X,Y]:(X=Y)).\n' > p8t1.p
t() { local s=$(date +%s%N); "$@" > /dev/null 2>&1 || true; local e=$(date +%s%N); echo "$(( (e - s) / 1000000 )) ms  $1"; }
for i in 1 2; do
  t $EXT/twee/twee-2.6.1-linux-amd64/twee --max-time 1 --quiet p8t1.p
  t ~/p8bin/twee --max-time 1 --quiet p8t1.p
  t $EXT/vampire_linux/vampire -t 1 p8t1.p
  t ~/p8bin/vampire -t 1 p8t1.p
done
echo "home=$HOME"
