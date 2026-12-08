"""deepdrive.py: stress the E23357 greedy with instances whose variables are drawn from ALL elements created so far
(the level schedule only uses the first k elements).  Mix: uniform / recent-biased / 'shaped' choices that set
x = (w*y)*w (the R2 trigger) or z with y*z fresh.  Reports conflicts and classifies every forced product."""
import sys, json, random, collections, time
sys.path.insert(0, ".")
import g23357 as GG

def classify(g):
    T = g.T
    cnt = collections.Counter(); other = []
    for (p, q), v in T.items():
        if g.kind[(p, q)] == "fresh":
            continue
        if g.kind[(p, q)] == "decode":
            cnt["decode"] += 1
        if q in g.born and g.born[q][0] == v:
            cnt["R1"] += 1; continue
        a = T.get((q, v))
        if a is not None and T.get((a, q)) == p:
            ws = [w for w, wq in g.col[q].items() if T.get((wq, w)) == v]
            cnt["R2" if ws else "R2shape-no-w"] += 1
            if not ws: other.append((p, q, v))
            continue
        cnt["other"] += 1; other.append((p, q, v))
    return cnt, other

def main():
    k0, ndrive, seed, secs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    rnd = random.Random(seed)
    g, r = GG.run(k0)
    t0 = time.time(); done = 0; status = "no conflict"
    try:
        while done < ndrive and time.time() - t0 < secs:
            n = g.n
            mode = rnd.random()
            pick = (lambda: rnd.randrange(n)) if mode < 0.4 else (lambda: n - 1 - min(n - 1, int(rnd.expovariate(1 / 50))))
            x, y, z = pick(), pick(), pick()
            if mode > 0.8:                    # R2 trigger: x = (w*y)*w
                w = pick()
                x = g.step(g.step(w, y), w)
            g.drive(x, y, z)
            done += 1
    except GG.Conflict as e:
        status = f"CONFLICT after {done} drives: {e}"
    cnt, other = classify(g)
    print(json.dumps({"seed": seed, "status": status, "drives": done, "elements": g.n, "products": len(g.T),
                      "classes": dict(cnt), "secs": round(time.time() - t0, 1)}))
    for (p, q, v) in other[:8]:
        d = lambda e: f"{e}=[{g.born[e][0]}*{g.born[e][1]}]" if e in g.born else f"{e}=gen"
        print("   other:", d(p), "*", d(q), "=", d(v))

if __name__ == "__main__":
    main()
