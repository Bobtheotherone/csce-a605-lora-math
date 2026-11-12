"""Quarantined index of the Trace-Tree repository (user's rule of 2026-11-12: the repository is never opened except
through a script that, after a hit, reports only whether that law is settled in Trace-Tree's results).
Standard library only; run with the isolated interpreter:
  python -I tools/tt_index.py external/_quarantine_trace_tree external/_quarantine_trace_tree_index.json
The index stays next to the quarantined folder and is read only by tools/tt_check.py; the agent never opens it.
It holds, per text file: the path, the 4-6 digit numbers in its name and in each of its lines (with the line reduced
to lower-case words, digits and law-shaped text removed), and equation-shaped substrings with at least five
operations. This script PRINTS only how many files it scanned."""
import json
import os
import re
import sys

root, out = sys.argv[1], sys.argv[2]
OP = "◇"
NUM = re.compile(r"(?<![0-9])([1-9][0-9]{3,5})(?![0-9])")
EQ = re.compile(r"(?<![A-Za-z\\])([a-z(][a-z() " + OP + r"]*?)\s*=\s*([a-z(][a-z() " + OP + r"]*[a-z)])")
WORD = re.compile(r"[a-z][a-z_\-]{2,}")
files, n_bytes = [], 0
for d, dirs, names in os.walk(root):
    dirs[:] = [x for x in dirs if x != ".git"]
    for n in names:
        p = os.path.join(d, n)
        try:
            if os.path.getsize(p) > 30_000_000:
                continue
            raw = open(p, "rb").read()
        except OSError:
            continue
        if b"\x00" in raw[:4096]:
            continue
        n_bytes += len(raw)
        text = raw.decode("utf-8", "replace")
        norm = text
        for a in ("\\op", "\\diamond", "\\circ", "∘", "·", "⋄", "*"):
            norm = norm.replace(a, " " + OP + " ")
        for a in ("$", "{", "}", "\\,", "\\;", "\\!", "\\left", "\\right", '"', "'", "`"):
            norm = norm.replace(a, " ")
        eqs = set()
        for m in EQ.finditer(norm):
            s = re.sub(r"\s+", " ", (m.group(1) + " = " + m.group(2)).strip())
            if s.count(OP) >= 5 and not re.search(r"[a-z]{2}", s):
                while s.count(")") > s.count("(") and s.endswith(")"):
                    s = s[:-1].rstrip()
                if s.count("(") == s.count(")"):
                    eqs.add(s)
        lines = {}
        for line in text.splitlines():
            ns = NUM.findall(line)
            if not ns or len(ns) > 6:
                continue
            sig = " ".join(sorted(set(WORD.findall(EQ.sub(" ", line.lower())))))[:300]
            for x in ns:
                lines.setdefault(x, [])
                if len(lines[x]) < 8:
                    lines[x].append(sig)
        rel = os.path.relpath(p, root).replace("\\", "/")
        files.append({"path": rel, "name_numbers": NUM.findall(rel.rsplit("/", 1)[-1]), "dir": rel.rsplit("/", 1)[0] if "/" in rel else "",
                      "numbers_all": sorted(set(NUM.findall(text)))[:20000], "lines": lines, "equations": sorted(eqs)[:20000]})
json.dump({"files": files}, open(out, "w", encoding="utf-8"))
print("indexed", len(files), "text files,", round(n_bytes / 1e6, 1), "MB of text; nothing else is printed")
