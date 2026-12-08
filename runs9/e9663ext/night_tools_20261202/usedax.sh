#!/bin/bash
# usedax.sh DIR : one line per Vampire output in DIR: NAME STATUS used-axiom-names (comma separated)
cd "$1" || exit 1
for f in *.out; do
  n=${f%.out}
  s=$(grep -m1 -o "SZS status [A-Za-z]*" "$f" | cut -d" " -f3)
  u=$(grep -o "file('[^']*','[A-Za-z0-9_]*')" "$f" | sed "s/.*','//; s/')//" | sort -u | tr '\n' ',')
  echo "$n ${s:-NoStatus} $u"
done
