"""Instrumented eager closure (subclass of ti9663_eager.Eager; rules=() gives the LAZY closure with the same hooks).
Per fresh letter l (one cascade) counts every NEW fact that does not contain l ("OLD" fact):
  point (forced point), col (column element, real or virtual), m (new m_x), and the completions an OLD column
  element or OLD m has at the moment it is added.  Cascade lemma L1-eager = no OLD point, no OLD new col/m.
Also counts drive() definitions that were not already forced (should be 0)."""
import collections
from ti9663 import mul, inv
import ti9663_eager as TE

w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"


def hasl(t, l):
    return any(abs(a) == l for a in t)


class Inst(TE.Eager):
    def __init__(self, rules=("R2",)):
        super().__init__(rules)
        self.cur = None
        self.cnt = collections.Counter()
        self.ex = collections.defaultdict(list)

    def note(self, key, msg):
        self.cnt[key] += 1
        if len(self.ex[key]) < 4:
            self.ex[key].append(msg)

    def define(self, t, v, why):
        l = self.cur
        if l is not None and why[0] != "fresh" and not hasl(t, l):
            self.note("OLD point " + ("defined" if t in self.F else "undef"),
                      "l=g%d %s -> %s why=%s" % (l, w(t)[:60], w(v)[:40], str(why)[:90]))
        if why[0] == "drive" and t not in self.F:
            self.note("drive define not forced", "%s -> %s" % (w(t)[:60], w(v)[:40]))
        super().define(t, v, why)

    def add_col(self, d, tag):
        l = self.cur
        if l is not None and d not in self.Col and not hasl(d, l):
            virt = isinstance(tag, tuple) and len(tag) == 2 and tag[0] == "virt"
            comp = sum(1 for m in self.M if mul(inv(d), m) in self.F)
            self.note("OLD col %s NEW%s" % ("virt" if virt else "real", " +comp" if comp else ""),
                      "l=g%d d=%s tag=%s comp=%d" % (l, w(d)[:60], str(tag)[:60], comp))
        super().add_col(d, tag)

    def add_m(self, x):
        l = self.cur
        a = self.F.get(inv(x))
        if l is not None and a is not None and a in self.F:
            m = mul(x, self.F[a])
            if m not in self.M and not hasl(m, l):
                comp = sum(1 for d in self.Col if mul(inv(d), m) in self.F)
                self.note("OLD m NEW%s" % (" +comp" if comp else ""),
                          "l=g%d m=%s x=%s comp=%d" % (l, w(m)[:60], w(x)[:40], comp))
        super().add_m(x)

    def val(self, t):
        if t not in self.F:
            self.cur = self.ngen + 1
            TE.Eager.define(self, t, self.fresh(), ("fresh",))
            self.propagate()
            self.cur = None
        return self.F[t]
