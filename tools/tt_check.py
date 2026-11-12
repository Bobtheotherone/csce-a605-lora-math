"""After a hit: is this law settled in Trace-Tree's results?  (User's rule of 2026-11-12.)
Reads ONLY the quarantined index written by tools/tt_index.py and prints, per queried law, one verdict:
  settled      - found in something the script recognises as Trace-Tree results
  listed       - the law (number or text) occurs in the repository, but not in recognised results
  not found    - neither its number(s) nor its text (up to renaming and duality) occurs anywhere
  undetermined - the script could not recognise any results structure in the repository
Nothing else from the repository is printed. The script was written without looking at the repository, so it
recognises results by structure, calibrated on what the lab already knows from the published paper: the 32 laws
Trace-Tree classified (record5.TT_NEW_28 + TT_KNOWN_4) must come out as settled.
  python -m tools.tt_check --selftest
  python -m tools.tt_check --ids E9663,H0012          (ids of the frozen open list)
A results structure is any of: (a) a file whose order-five numbers include >= 29 of those 32 but fewer than 125 of
the 130 listed order-five laws; (b) a folder whose FILE NAMES do the same; (c) a file whose law texts do the same
(>= 14 of the 16 known classes, fewer than 62 of the 65 classes); (d) inside a file that lists (almost) all 130
laws: a line whose words equal the commonest wording of the 32 known lines, provided some other law's line in that
file is worded differently."""
from __future__ import annotations

import argparse
import collections
import json
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import class_key, parse_law

INDEX = Path("external") / "_quarantine_trace_tree_index.json"
key = lambda law: str(class_key(law))


class TT:
    def __init__(self):
        self.files = json.loads(INDEX.read_text(encoding="utf-8"))["files"]
        listed = {**record5.KNOWN_AUSTIN_10, **record5.CANDIDATE_96, **record5.UNKNOWN_FINITE_24}
        self.n130 = {str(k) for k in listed}
        self.num_key = {str(k): key(parse_law(v)) for k, v in listed.items()}
        self.key_nums = collections.defaultdict(set)
        for n, k in self.num_key.items():
            self.key_nums[k].add(n)
        self.pos = {str(k) for k in record5.TT_NEW_28 + record5.TT_KNOWN_4}
        self.pos_keys = {self.num_key[n] for n in self.pos}
        self.all_keys = set(self.num_key.values())
        self.settled_nums, self.settled_keys, self.present_nums, self.present_keys = set(), set(), set(), set()
        self.structures = 0
        by_dir = collections.defaultdict(set)
        for f in self.files:
            S = set(f["numbers_all"]) & self.n130
            self.present_nums |= S | (set(f["name_numbers"]) & self.n130)
            by_dir[f["dir"]] |= set(f["name_numbers"]) & self.n130
            K = set()
            for e in f["equations"]:
                try:
                    L = parse_law(e.replace("◇", "*"))
                    if isinstance(L[0], int) and not isinstance(L[1], int):
                        K.add(key(L))
                except Exception:
                    pass
            self.present_keys |= K
            if len(S & self.pos) >= 29 and len(S) < 125:                      # (a) a results list by number
                self.settled_nums |= S
                self.structures += 1
            if len(K & self.pos_keys) >= 14 and len(K & self.all_keys) < 62:   # (c) a results list by law text
                self.settled_keys |= K
                self.structures += 1
            if len(S) >= 125:                                                 # (d) a complete table with a status wording
                sig = {n: tuple(f["lines"].get(n, [])[:1]) for n in S}
                common = collections.Counter(sig[n] for n in self.pos if n in sig and sig[n]).most_common(1)
                if common and common[0][1] >= 24 and any(sig[n] and sig[n] != common[0][0] for n in S):
                    self.settled_nums |= {n for n in S if sig[n] == common[0][0]}
                    self.structures += 1
        for d, S in by_dir.items():                                           # (b) a folder of per-law result files
            if len(S & self.pos) >= 29 and len(S) < 125:
                self.settled_nums |= S
                self.structures += 1

    def verdict(self, law_text) -> str:
        k = key(parse_law(law_text))
        nums = self.key_nums.get(k, set())
        if not self.structures:
            return "undetermined"
        if (nums & self.settled_nums) or k in self.settled_keys:
            return "settled"
        if (nums & self.present_nums) or k in self.present_keys:
            return "listed"
        return "not found"


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--ids", default=None)
    a = ap.parse_args(argv)
    tt = TT()
    if a.selftest:
        v = collections.Counter(tt.verdict(record5.CANDIDATE_96[k]) for k in record5.TT_NEW_28 + record5.TT_KNOWN_4)
        print("self-test on the 32 laws the published paper classifies:", dict(v))
        print("control (a law that is in no list): ", tt.verdict("x = ((y*(z*(w*(u*(v*x)))))*y)*((z*w)*(u*v))"))
        print("results structures recognised:", "yes" if tt.structures else "no")
        return
    ol = {e["id"]: e for e in json.loads(Path("research/hunt_open_list.json").read_text())["entries"]}
    for i in a.ids.split(","):
        print(json.dumps({"id": i, "trace_tree": tt.verdict(ol[i]["law"])}))


if __name__ == "__main__":
    main()
