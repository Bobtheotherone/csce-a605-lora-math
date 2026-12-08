#!/bin/bash
# usedaxp.sh DIR : like usedax.sh, for the portfolio outputs (*.pout) of portfolio.sh / portfolio2.sh.
# Agent-derived tool, 2026-12-02 (clock ~09:49).  Human-written (rule A1): Claude, lab agent.
cd "$1" || exit 1
for f in *.pout; do
  [ -f "$f" ] || continue
  n=${f%.pout}
  s=$(grep -m1 -o "SZS status [A-Za-z]*" "$f" | cut -d" " -f3)
  u=$(grep -o "file('[^']*','[A-Za-z0-9_]*')" "$f" | sed "s/.*','//; s/')//" | sort -u | tr '\n' ',')
  echo "$n ${s:-NoStatus} $u"
done
