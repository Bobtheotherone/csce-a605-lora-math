#!/bin/bash
# run Prover9 on the given .in files, N at a time (agent-derived run script, 2026-12-02)
N=$1; shift
P9=/home/<user>/Documents/LoRA_project/LoRA/venv/lib/python3.14/site-packages/pyprover9/executables/prover9-linux-elf-64
printf "%s\n" "$@" | xargs -P $N -I{} bash -c 'n=$(basename {} .in); ulimit -v 3500000; nice -n 19 timeout 100000 '"$P9"' -f {} > $n.out 2>&1; st=$(grep -E -o "^THEOREM PROVED|^SEARCH FAILED|exit \(max_seconds\)|exit \(max_megs\)|exit \(sos_empty\)" $n.out | tail -1); echo "$(date +%H:%M:%S) $n: ${st:-?} $(grep -o "User_CPU=[0-9.]*" $n.out | tail -1)" >> status4.txt'
