#!/bin/bash
# chain_s1b.sh: wait for VM1's S1 pass to finish, then S1 on VM2's share (S1B), then S2-S4 passes on everything open.
# Agent-derived, 2026-12-02 (clock ~10:00).  Human-written (rule A1): Claude, lab agent.
cd ~/night
while ! grep -q ALLDONE g27px/quick_results_S1.txt 2>/dev/null; do sleep 20; done
./passes.sh /home/team/night/g27px 16 /home/team/night/g27px/s1_vm2.txt 5 /home/team/night/strats_s1.txt S1B /home/team/night/vm2_proved_snap.txt
cat g27px/s1_vm1.txt g27px/s1_vm2.txt > g27px/all_open_s.txt
./passes.sh /home/team/night/g27px 16 /home/team/night/g27px/all_open_s.txt 5 /home/team/night/strats_s234.txt P234 /home/team/night/vm2_proved_snap.txt /home/team/night/g27px/quick_results_S1.txt /home/team/night/g27px/quick_results_S1B.txt /home/team/night/g27cx/quick_results_CX1.txt
