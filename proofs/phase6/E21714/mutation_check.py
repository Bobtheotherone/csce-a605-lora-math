"""Sensitivity check: the harness must report failures for deliberately wrong models."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from e21714_test import Magma, enumerate_trees, law_block, new_counters


class MutP(Magma):      # P(x,u) only via u=<x,_>  (drops the C-route of  exists z. S(x,z,u))
    def pB(self, x, u):
        return self.isn[u] and self.L[u] == x


class MutS(Magma):      # S(y,x,w) only via w=<y,x>  (drops the C disjunct of S)
    def sB(self, a, b, o):
        return self.isn[o] and self.L[o] == a and self.R[o] == b


for name, cls in [("correct", Magma), ("mutP", MutP), ("mutS", MutS)]:
    M = cls(2)
    T3 = enumerate_trees(M, 3)
    C, f = new_counters(), []
    law_block(M, T3, T3, T3, C, f)
    print(name, C, [tuple(M.show(v) for v in t) for t in f[:2]])
