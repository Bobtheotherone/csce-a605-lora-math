"""p9.qexpand: expand a folded finite-collapse derivation (with definitions) into the pure magma format of
p8.fintheory (law / chain / fir), when that is feasible.

Works on the stored JSON certificate alone (no prover state).  Every defined symbol is replaced by its defining term;
a step on a folded term becomes one step at each corresponding position of the expanded term; a step that cites a
definition, or a line that becomes  t = t  after expansion, disappears.  The result is then checked by
p8.fintheory.check and p9.fincheck.check, and p8.fintheory.lean_file applies to it.

Expansion can be astronomically large (measured 2026-12-01: up to 10^23 symbols for one term), so the size of
every expanded term is computed first, without building it, and expand() returns None above the limit.
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

from p9.qcheck import MUL, T, sub


def _mag(t):
    if isinstance(t, int):
        return t
    if t[0] != MUL:
        raise ValueError("not a pure magma term")
    return [_mag(t[1]), _mag(t[2])]


def _vpos(t, v, path=()):
    if isinstance(t, int):
        if t == v:
            yield path
        return
    for i in range(1, len(t)):
        yield from _vpos(t[i], v, path + (i - 1,))


def _put(t, pos, u):
    if not pos:
        return u
    i = pos[0] + 1
    return t[:i] + (_put(t[i], pos[1:], u),) + t[i + 1:]


class Expander:
    def __init__(self, fd):
        self.rows = fd["eqs"]
        self.final = fd["final"]["id"]
        self.eqs = {r["id"]: (T(r["l"]), T(r["r"]), r["just"]) for r in self.rows}
        self.defs = {}                    # symbol -> (argument variables, body)
        for r in self.rows:
            if r["just"]["rule"] == "def":
                l, rr, _ = self.eqs[r["id"]]
                self.defs[l[0]] = (l[1:], rr)
        self._ebody = {}
        self._info = {}

    # sizes without building
    def info(self, sym):
        """(constant part, occurrences of each argument) of the expanded body of sym."""
        if sym not in self._info:
            args, body = self.defs[sym]
            k = len(args)
            idx = {v: i for i, v in enumerate(args)}

            def walk(u):                  # returns (constant size, occurrence vector)
                if isinstance(u, int):
                    occ = [0] * k
                    occ[idx[u]] = 1
                    return 0, occ
                if u[0] == MUL:
                    c1, o1 = walk(u[1])
                    c2, o2 = walk(u[2])
                    return 1 + c1 + c2, [a + b for a, b in zip(o1, o2)]
                c0, o0 = self.info(u[0])
                tot, occ = c0, [0] * k
                for m, a in zip(o0, u[1:]):
                    ca, oa = walk(a)
                    tot += m * ca
                    occ = [x + m * y for x, y in zip(occ, oa)]
                return tot, occ
            self._info[sym] = walk(body)
        return self._info[sym]

    def esize(self, t) -> int:
        if isinstance(t, int):
            return 1
        if t[0] == MUL:
            return 1 + self.esize(t[1]) + self.esize(t[2])
        c, occ = self.info(t[0])
        return c + sum(m * self.esize(a) for m, a in zip(occ, t[1:]))

    def max_term(self) -> int:
        m = 0
        for l, r, j in self.eqs.values():
            if j["rule"] == "def":
                continue
            m = max(m, self.esize(l), self.esize(r))
            if j["rule"] == "chain":
                for st in j["steps"]:
                    for _, u in st[3]:
                        m = max(m, self.esize(T(u)))
        return m

    # expansion
    def ebody(self, sym):
        if sym not in self._ebody:
            self._ebody[sym] = self.ex(self.defs[sym][1])
        return self._ebody[sym]

    def ex(self, t):
        if isinstance(t, int):
            return t
        if t[0] == MUL:
            return (MUL, self.ex(t[1]), self.ex(t[2]))
        args, _ = self.defs[t[0]]
        return sub(self.ebody(t[0]), {v: self.ex(a) for v, a in zip(args, t[1:])})

    def locs(self, t, pos):
        if not pos:
            return [()]
        i, rest = pos[0], tuple(pos[1:])
        if t[0] == MUL:
            return [(i,) + q for q in self.locs(t[i + 1], rest)]
        args, _ = self.defs[t[0]]
        inner = self.locs(t[i + 1], rest)
        return [p + q for p in _vpos(self.ebody(t[0]), args[i]) for q in inner]

    def run(self):
        out, newid, trivial = [], {}, set()
        for row in self.rows:
            i = row["id"]
            l, r, j = self.eqs[i]
            if j["rule"] == "def":
                continue
            L, R = self.ex(l), self.ex(r)
            if j["rule"] == "law":
                just = {"rule": "law"}
            elif j["rule"] == "fir":
                just = {"rule": "fir", "parent": newid[j["parent"]], "var": j["var"], "c": j["c"],
                        "g": _mag(self.ex(T(j["g"]))), "f": _mag(self.ex(T(j["f"])))}
            else:
                cur = T(j["start"])
                steps = []
                for ref, d, pos, sb in j["steps"]:
                    s = {int(k): T(v) for k, v in sb}
                    A, B, rj_ = self.eqs[ref]
                    if d == "b":
                        A, B = B, A
                    if rj_["rule"] != "def" and ref not in trivial:
                        es = [[k, _mag(self.ex(v))] for k, v in sorted(s.items())]
                        for q in self.locs(cur, tuple(pos)):
                            steps.append([newid[ref], d, list(q), es])
                    cur = _put(cur, tuple(pos), sub(B, s))
                if L == R:
                    trivial.add(i)
                    continue
                just = {"rule": "chain", "start": _mag(self.ex(T(j["start"]))), "steps": steps}
            newid[i] = len(out)
            out.append({"id": newid[i], "l": _mag(L), "r": _mag(R), "just": just})
        return {"eqs": out, "final": {"kind": "collapse", "id": newid[self.final]}, "version": "qexpand-1"}


def expand(fd, max_term=3000):
    """The derivation in A4's format, or None when some expanded term would exceed max_term symbols."""
    e = Expander(fd)
    if e.max_term() > max_term:
        return None
    return e.run()


def max_term(fd) -> int:
    return Expander(fd).max_term()
