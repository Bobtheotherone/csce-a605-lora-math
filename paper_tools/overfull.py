"""List overfull/underfull boxes of the paper build with the source file they occur in (from main.log)."""
import re
import sys
from pathlib import Path

log = (Path(__file__).resolve().parents[2] / "paper_v2" / "latex" / "main.log").read_text(encoding="utf-8", errors="replace")
cur = None
for m in re.finditer(r"\(\.?/?([\w./-]+\.tex)|Overfull \\[hv]box \(([\d.]+)pt too [a-z]+\)[^\n]*", log):
    if m.group(1):
        cur = m.group(1)
    else:
        line = re.search(r"lines? (\d+)", m.group(0))
        print(cur, m.group(2), "pt", "line", line.group(1) if line else "?")
sys.exit(0)
