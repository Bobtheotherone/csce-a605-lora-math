#!/bin/bash
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/cayley
for n in E23337 E23357; do (ulimit -v 5000000; nice -n 19 /home/<user>/Documents/LoRA_project/LoRA/venv/lib/python3.14/site-packages/pyprover9/executables/prover9-linux-elf-64 -f sqbij_$n.in > sqbij_$n.out 2>&1) & done
wait
