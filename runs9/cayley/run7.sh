#!/bin/bash
# v6, E23357 FIRST (open everywhere; fast with the symmetry chain), then E23337 (orders 48-63 mostly time out at 900 s)
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/cayley
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
nice -n 19 $PY -u run_cayley6.py 14 63 900 6 results.jsonl E23357,E23337 >> run7.log 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> run7.log
