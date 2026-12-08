#!/bin/bash
# z3sweep.sh DIR PAR LISTFILE [Z3T] [VT]: z3one.sh over the names in LISTFILE, PAR at a time; ALLDONE at the end.
# Agent-derived tool, 2026-12-02 (clock ~09:30).  Human-written (rule A1): Claude, lab agent.
D=$1; P=$2; L=$3; export Z3T=${4:-10}; export VT=${5:-60}
cd "$D" || exit 1
mkdir -p z3 core
xargs -P "$P" -I{} bash ~/night/z3one.sh {} < "$L"
echo ALLDONE >> z3_results.txt
