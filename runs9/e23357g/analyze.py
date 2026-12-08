import sys, json, collections
sys.path.insert(0, ".")
import g23357 as GG
k = int(sys.argv[1])
g, r = GG.run(k)
print(json.dumps({x: r[x] for x in ("status", "k", "elements", "products")}))
def desc(e):
    if e in g.born:
        a, b = g.born[e]
        return f"{e}=[{a}*{b}]"
    return f"{e}=gen"
cnt = collections.Counter()
other = []
for (p, q), v in g.T.items():
    if g.kind[(p, q)] != "forced":
        continue
    if q in g.born and g.born[q][0] == v:
        cnt["R1: q fresh, v = first(born q)"] += 1
    else:
        cnt["other"] += 1
        other.append((p, q, v))
print(dict(cnt))
for (p, q, v) in other[:12]:
    print(f"  {desc(p)} * {desc(q)} = {v}   born(v)={g.born.get(v)}")
