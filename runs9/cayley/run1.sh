#!/bin/bash
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/cayley
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
$PY -u run_cayley.py 14 63 900 6 results.jsonl E23357,E23337 > run1.log 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> run1.log
