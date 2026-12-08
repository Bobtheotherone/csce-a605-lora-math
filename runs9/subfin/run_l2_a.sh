#!/bin/bash
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
/home/<user>/Documents/LoRA_project/LoRA/venv/bin/python -u runs9/subfin/ladder2.py a 14 40 7200 2 > runs9/subfin/ladder2_a.out 2>&1
echo "EXIT $? $(date +%H:%M:%S)" >> runs9/subfin/ladder2_a.log
