#!/bin/bash
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/cayley
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
nice -n 19 $PY -u run_cayley2.py 14 63 900 6 results.jsonl E23337,E23357 >> run2.log 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> run2.log
