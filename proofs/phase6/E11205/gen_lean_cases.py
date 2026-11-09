"""Export (a, b, python_op(a,b)) cases and build a Lean file that re-evaluates them with the
Lean-defined (and proved-correct) `op`.  Links the Python test oracle to the verified definition."""
import os, random
import tt
from tt import op
from run_adv import build_pool, cshape

HERE = os.path.dirname(os.path.abspath(__file__))


def enc(t):
    return str(t) if type(t) is not tuple else "P" + enc(t[0]) + enc(t[1])


cases = []
U6 = tt.trees_upto(6, 2)
for b in U6:
    if cshape(b):
        cases.append((b[0][0], b))
nexc8 = 0
for b in tt.trees_upto(8, 2):
    if cshape(b) and tt.c_outputs(b[0][0], b):
        cases.append((b[0][0], b))
        nexc8 += 1
for seed in (1, 2, 3):
    pool, exc = build_pool(seed)
    for y in pool:
        for a in tt.subtrees(y)[:15]:
            cases.append((a, y))
rng = random.Random(5)
U3 = tt.trees_upto(3, 3)
for _ in range(3000):
    cases.append((rng.choice(U3), rng.choice(U3)))
lines = []
nexc = 0
for a, b in cases:
    r = op(a, b)
    nexc += tt.is_exc(a, b, r)
    lines.append(f"{enc(a)};{enc(b)};{enc(r)}")
path = os.path.join(HERE, "lean_cases.txt")
with open(path, "w", newline="\n") as f:
    f.write("\n".join(lines) + "\n")
print(f"wrote {len(lines)} cases ({nexc} exceptional) to {path}")

main = open(os.path.join(HERE, "E11205_TraceTree.lean"), encoding="utf-8").read()
check = r'''

/-! ## Cross-check: Lean `op` vs the Python oracle on exported cases (not part of the proof) -/
partial def parseT : List Char → Option (Tree × List Char)
  | 'P' :: rest =>
    match parseT rest with
    | some (l, r1) =>
      match parseT r1 with
      | some (r, r2) => some (Tree.pair l r, r2)
      | none => none
    | none => none
  | c :: rest => if c.isDigit then some (Tree.atom (c.toNat - '0'.toNat), rest) else none
  | [] => none

def parseFull (s : String) : Option Tree :=
  match parseT s.toList with
  | some (t, []) => some t
  | _ => none

def checkLine (s : String) : Bool :=
  match s.splitOn ";" with
  | [sa, sb, sr] =>
    match parseFull sa, parseFull sb, parseFull sr with
    | some a, some b, some r => op a b == r
    | _, _, _ => false
  | _ => false

def isExcLine (s : String) : Bool :=
  match s.splitOn ";" with
  | [sa, sb, sr] =>
    match parseFull sa, parseFull sb, parseFull sr with
    | some a, some b, some r => r != Tree.pair a b
    | _, _, _ => false
  | _ => false

#eval show IO Unit from do
  let s ← IO.FS.readFile "CASES_PATH"
  let ls := (s.splitOn "\n").filter (fun l => l != "")
  let bad := ls.filter (fun l => !checkLine l)
  let nexc := ls.filter isExcLine
  IO.println s!"Lean op vs Python op: {ls.length} cases ({nexc.length} exceptional), {bad.length} mismatches"
  for l in bad.take 5 do IO.println l
'''.replace("CASES_PATH", path.replace("\\", "\\\\"))
out = os.path.join(HERE, "E11205_evalcheck.lean")
with open(out, "w", encoding="utf-8", newline="\n") as f:
    f.write(main + check)
print("wrote", out)
