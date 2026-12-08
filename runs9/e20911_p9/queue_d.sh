#!/bin/bash
cd /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e20911_p9
until [ $(wc -l < status.txt) -ge 36 ]; do sleep 5; done
./run1.sh 12 D_CIPd_lpo_auto.in D_CIPd_lpo_w40.in D_CIPd_lpo_w28.in D_CIPd_kbo_auto.in D_CIPd_kbo_w40.in D_CIPd_kbo_w28.in D_CIPm_lpo_auto.in D_CIPm_lpo_w40.in D_CIPm_lpo_w28.in D_CIPm_kbo_auto.in D_CIPm_kbo_w40.in D_CIPm_kbo_w28.in D_PA_lpo_auto.in D_PA_lpo_w40.in D_PA_lpo_w28.in D_PA_kbo_auto.in D_PA_kbo_w40.in D_PA_kbo_w28.in D_LA_lpo_auto.in D_LA_lpo_w40.in D_LA_lpo_w28.in D_LA_kbo_auto.in D_LA_kbo_w40.in D_LA_kbo_w28.in D_RAUT_lpo_auto.in D_RAUT_lpo_w40.in D_RAUT_lpo_w28.in D_RAUT_kbo_auto.in D_RAUT_kbo_w40.in D_RAUT_kbo_w28.in 
