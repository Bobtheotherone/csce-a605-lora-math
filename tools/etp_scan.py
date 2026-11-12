"""Phase 7, Stage 0 (amendment S0-A2): which law TEXTS were public in the Equational Theories Project repository at a
given commit. Standard library only; run with the isolated interpreter (the clone is untrusted data):
  python -I tools/etp_scan.py external/equational_theories <commit> runs7s0/etp_<commit>.json [numbers.json]
Reads blobs through `git show`, never the working tree. Stores ONLY equation-shaped substrings with at least five
operations, the paths they occur in, and whether such a file mentions "Austin". It stores no surrounding text, so
no proof, model or construction reaches the output. Exhaustive listings (more than 2,000 equations in one file) are
recorded by path and count only: being a line of a complete enumeration says nothing about a law's status.
If a JSON list of equation numbers is given, it also records in which Austin-mentioning files each number occurs."""
import json
import re
import subprocess
import sys

repo, commit, out = sys.argv[1], sys.argv[2], sys.argv[3]
numbers = json.load(open(sys.argv[4])) if len(sys.argv) > 4 else []


def git(*a):
    return subprocess.run(["git", "-C", repo, *a], capture_output=True).stdout.decode("utf-8", "replace")


OP = "◇"
ctime = git("log", "-1", "--format=%ci", commit).strip()
with_op = {l.split(":", 1)[1] for l in git("grep", "-l", "-I", "-e", OP, "-e", "\\\\op", commit, "--", ".").splitlines() if ":" in l}
austin = {l.split(":", 1)[1] for l in git("grep", "-l", "-I", "-i", "-e", "austin", commit, "--", ".").splitlines() if ":" in l}
EQ = re.compile(r"(?<![A-Za-z\\])([a-z(][a-z() " + OP + r"]*?)\s*=\s*([a-z(][a-z() " + OP + r"]*[a-z)])")
eqs, enum, numhits = {}, {}, {str(n): [] for n in numbers}
for path in sorted(with_op | austin):
    if path.endswith((".svg", ".png", ".pdf", ".olean")):
        continue
    text = git("show", f"{commit}:{path}")
    if path in austin:
        for n in numbers:
            if re.search(r"(?<![0-9])" + str(n) + r"(?![0-9])", text):
                numhits[str(n)].append(path)
    if path not in with_op:
        continue
    norm = text
    for a in ("\\op", "\\diamond", "\\circ", "∘", "*"):
        norm = norm.replace(a, " " + OP + " ")
    for a in ("$", "{", "}", "\\,", "\\;", "\\!", "\\left", "\\right"):
        norm = norm.replace(a, " ")
    found = set()
    for m in EQ.finditer(norm):
        s = re.sub(r"\s+", " ", (m.group(1) + " = " + m.group(2)).strip())
        if s.count(OP) < 5 or re.search(r"[a-z]{2}", s):
            continue
        while s.count(")") > s.count("(") and s.endswith(")"):
            s = s[:-1].rstrip()
        if s.count("(") == s.count(")"):
            found.add(s)
    if len(found) > 2000:
        enum[path] = len(found)
        continue
    for s in found:
        e = eqs.setdefault(s, {"files": [], "austin": False})
        e["files"].append(path)
        e["austin"] = e["austin"] or path in austin
res = {"repo": "github.com/teorth/equational_theories", "commit": commit, "commit_time": ctime, "files_with_operator": len(with_op),
       "austin_files": sorted(austin), "enumeration_files": enum,
       "equations": [{"eq": k, **v} for k, v in sorted(eqs.items())], "numbers_in_austin_files": numhits}
json.dump(res, open(out, "w", encoding="utf-8"), indent=0)
print(commit, ctime, "| files with the operator:", len(with_op), "| Austin-mentioning files:", len(austin),
      "| enumerations (path: equations):", enum, "| equations with >= 5 operations outside enumerations:", len(eqs),
      "| of them in an Austin-mentioning file:", sum(1 for v in eqs.values() if v["austin"]),
      "| numbers found in Austin files:", sum(1 for v in numhits.values() if v), "of", len(numbers))
