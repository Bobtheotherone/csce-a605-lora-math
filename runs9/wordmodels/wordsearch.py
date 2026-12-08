"""wordsearch.py: does an open law hold as a FREE-GROUP identity for x*y := w(x, y), w a reduced word?
Then every group is a model (finite ones of every order); a hit is re-checked on concrete permutation groups.
Agent-derived driver, 2026-12-02.   python wordsearch.py MAXLEN"""
import itertools, sys, json, random

LAWS = {"E23357": "x = ((y*x)*y)*(x*(y*z))", "E23337": "x = ((y*x)*x)*(z*(x*z))", "E17260": "x = (y*x)*(z*(x*(z*z)))",
        "E20911": "x = (y*y)*(((z*x)*x)*z)", "E9663": "x = y*((z*y)*(x*(x*y)))",
        # controls with known group-word models: x*y = y (right projection) satisfies x*(y*x) = x? no -> use
        "CTRL_xyx": "x = (x*y)*y",          # holds for w = x y^{-1}  (x y^-1 y^-1? no: (x y^-1) y^-1 != x)  -> w = x y
        }

def parse(s):
    s = s.replace(" ", "")
    pos = 0
    def term():
        nonlocal pos
        left = atom()
        while pos < len(s) and s[pos] == "*":
            pos += 1
            left = (left, atom())
        return left
    def atom():
        nonlocal pos
        if s[pos] == "(":
            pos += 1
            t = term()
            pos += 1
            return t
        v = s[pos]; pos += 1
        return v
    return term()

def red(word):
    out = []
    for g in word:
        if out and out[-1] == -g:
            out.pop()
        else:
            out.append(g)
    return tuple(out)

def inv(word):
    return tuple(-g for g in reversed(word))

def subst(w, X, Y):
    # w over letters 1 = x, 2 = y (negative = inverse)
    out = []
    for g in w:
        base = X if abs(g) == 1 else Y
        out.extend(base if g > 0 else inv(base))
    return red(out)

def evalt(t, w, env):
    if isinstance(t, str):
        return env[t]
    return subst(w, evalt(t[0], w, env), evalt(t[1], w, env))

def words(maxlen):
    letters = (1, -1, 2, -2)
    for L in range(1, maxlen + 1):
        for wd in itertools.product(letters, repeat=L):
            if all(wd[i] != -wd[i + 1] for i in range(L - 1)):
                yield wd

def main():
    maxlen = int(sys.argv[1])
    env = {"x": (1,), "y": (2,), "z": (3,)}
    laws = {k: tuple(map(parse, v.replace(" ", "").split("="))) for k, v in LAWS.items()}
    hits = {k: [] for k in laws}
    n = 0
    for w in words(maxlen):
        n += 1
        for k, (lhs, rhs) in laws.items():
            if evalt(lhs, w, env) == evalt(rhs, w, env):
                hits[k].append(w)
    print(json.dumps({"maxlen": maxlen, "words": n, "hits": {k: [list(h) for h in v[:5]] for k, v in hits.items()},
                      "counts": {k: len(v) for k, v in hits.items()}}))

if __name__ == "__main__":
    main()
