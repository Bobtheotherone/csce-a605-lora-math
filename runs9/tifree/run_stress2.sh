#!/bin/bash
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/tifree
ulimit -v 3500000
for cfg in "level 0" "random 23"; do set -- $cfg; timeout 2400 nice -n 19 /home/<user>/Documents/LoRA_project/LoRA/venv/bin/python ti9663_stress.py $1 $2 25000 stress_$1_$2.json >> stress2.log 2>&1; done
echo "EXIT $(date +%T)" >> stress2.log
