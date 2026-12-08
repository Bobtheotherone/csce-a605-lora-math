import sys, json, collections
sys.path.insert(0, ".")
import g23357 as GG
k = int(sys.argv[1]); seed = None if sys.argv[2] == "-" else int(sys.argv[2])
g, r = GG.run(k, seed=seed, secs=float(sys.argv[3]))
print(json.dumps({x: r[x] for x in ("status", "k", "elements", "products", "secs")}))
T = g.T
def mul(a, b): return T.get((a, b))
cnt = collections.Counter()
other = []
for (p, q), v in T.items():
    if g.kind[(p, q)] != "forced":
        continue
    if q in g.born and g.born[q][0] == v:
        cnt["R1"] += 1
        continue
    # R2: p = (q*v)*q  and v = (w*q)*w for some w
    a = mul(q, v)
    if a is not None and mul(a, q) == p:
        ws = [w for (w, a2) in g.col[q].items() if mul(a2, w) == v] if True else []
        # w with (w*q)*w = v : col[q] maps w -> w*q
        ws = [w for w, wq in g.col[q].items() if mul(wq, w) == v]
        cnt["R2" if ws else "R2-shape, no w"] += 1
        if not ws: other.append((p, q, v))
        continue
    cnt["other"] += 1
    other.append((p, q, v))
print(dict(cnt))
def desc(e):
    return f"{e}=[{g.born[e][0]}*{g.born[e][1]}]" if e in g.born else f"{e}=gen"
for (p, q, v) in other[:15]:
    print(f"  {desc(p)} * {desc(q)} = {desc(v)}")
