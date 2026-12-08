#!/bin/bash
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
/home/<user>/Documents/LoRA_project/LoRA/venv/bin/python -u runs9/subfin/ladder.py 40 3600 3 > runs9/subfin/ladder.out 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> runs9/subfin/ladder.log
