#!/bin/bash
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/tifree
ulimit -v 3500000
cfg="$1"; seed="$2"
timeout 3000 nice -n 19 /home/<user>/Documents/LoRA_project/LoRA/venv/bin/python ti9663_stress.py $cfg $seed 35000 stress_${cfg}_${seed}.json >> stress3_${cfg}_${seed}.log 2>&1
echo "EXIT $(date +%T)" >> stress3_${cfg}_${seed}.log
