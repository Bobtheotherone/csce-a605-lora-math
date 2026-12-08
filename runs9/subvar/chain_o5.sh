#!/bin/bash
# order-5 extra identities: plain completion (all), then Prover9 ordered completion on the unorientable/limit ones.
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab
. /home/<user>/Documents/LoRA_project/LoRA/labenv.sh
echo "start $(date +%H:%M:%S)"
timeout 1200 $PY runs9/subvar/sweep.py runs9/subvar/sweep_o5.jsonl 5 4 0.6 4 E9663 E36487 E23357 E23653 CTRL-trivial
echo "kb stage done $(date +%H:%M:%S)"
timeout 3000 $PY runs9/subvar/p9run.py runs9/subvar/sweep_o5.jsonl runs9/subvar/p9_o5.jsonl 2 3
echo "p9 stage done $(date +%H:%M:%S)"
