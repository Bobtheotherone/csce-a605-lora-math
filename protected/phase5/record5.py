"""Phase 5 novelty record R0 (snapshot 2026-11-09 ~01:50 local), transcribed from public pages read that night.

Sources (read with a web-fetch agent; equations re-confirmed on a second fetch and cross-checked below by duality):
  [BP20] ETP blueprint ch. 20 "order-5 Austin laws",
         https://teorth.github.io/equational_theories/blueprint/order-5-austin-laws.html (no date shown on the page):
         Table 20.1 (10 Austin laws), Table 20.2 (96 laws: trivial finite models, unknown infinite models),
         Table 20.3 (24 laws: unknown whether they admit nontrivial finite models).
  [TT]   Trace-Tree Magmas v3, arXiv 2609.05690 (22 Sep 2026): Table 7 = 32 certified Austin identities among the 96
         (rows 1-28 new by trace search, rows 29-32 ALPS-known); 65 "no candidate", 3 "memory limit" (E-numbers of the
         68 not given); E17260/E28740 infinite models certified, finite side open; Twee (complete) gives 18 trusted
         counter-satisfiable classes on the 130 order-5 laws and Canonical-4187 -- WHICH laws is not listed in the paper.
  [ALPS] arXiv 2608.15979 (17 Aug 2026): E12857/E33436 resolved as Austin (Vampire/Twee saturation).
  [ETP]  arXiv 2512.07087 v2 (16 Dec 2025): E677 => E255 for finite magmas is the only open implication of order <= 4
         (dual E2910 => E47); E1518 does-not-imply E47: smallest models have size 15 (known, so NOT an open entry);
         E854 does-not-imply E10: an 11-element witness (minimality not stated).
Equation numbers E10 and E47 are not on the pages read; they are reconstructed from the ETP numbering pattern
(E8..E22 = x = a*(b*c), E23 = x = (x*x)*x as stated) and flagged as such.
"""
from __future__ import annotations

SNAPSHOT = "2026-11-09T01:50 local; pages read 2026-11-09"

# Table 20.1 (Austin laws, known before)
KNOWN_AUSTIN_10 = {
    4916: "x = y*(x*(x*(y*(z*z))))",
    41082: "x = ((((y*y)*z)*x)*x)*z",
    15535: "x = y*(((x*(z*z))*y)*y)",
    30591: "x = (y*(y*((z*z)*x)))*y",
    17522: "x = (y*z)*(x*(z*(z*z)))",
    28770: "x = (((y*y)*y)*x)*(y*z)",
    20034: "x = (y*y)*((z*(x*x))*z)",
    25964: "x = (y*((x*x)*y))*(z*z)",
    22455: "x = (y*(x*x))*((y*z)*y)",
    22818: "x = (y*(z*y))*((x*x)*y)",
}

# Table 20.2 (96 laws)
CANDIDATE_96 = {
    4952: "x = y*(x*(y*(y*(z*y))))", 41252: "x = ((((y*z)*y)*y)*x)*y",
    4957: "x = y*(x*(y*(z*(x*z))))", 40914: "x = ((((y*x)*y)*z)*x)*z",
    5012: "x = y*(x*(z*(z*(y*z))))", 41253: "x = ((((y*z)*y)*y)*x)*z",
    5066: "x = y*(y*(x*(y*(z*y))))", 41239: "x = ((((y*z)*y)*x)*y)*y",
    5093: "x = y*(y*(y*(x*(z*y))))", 41179: "x = ((((y*z)*x)*y)*y)*y",
    5107: "x = y*(y*(y*(z*(x*y))))", 40951: "x = ((((y*x)*z)*y)*y)*y",
    5141: "x = y*(y*(z*(y*(x*y))))", 40917: "x = ((((y*x)*y)*z)*y)*y",
    5295: "x = y*(z*(y*(y*(x*y))))", 40909: "x = ((((y*x)*y)*y)*z)*y",
    5833: "x = y*(x*(y*((z*x)*y)))", 40070: "x = (((y*(x*z))*y)*x)*y",
    5834: "x = y*(x*(y*((z*x)*z)))", 40037: "x = (((y*(x*y))*z)*x)*z",
    5837: "x = y*(x*(y*((z*y)*y)))", 40221: "x = (((y*(y*z))*y)*x)*y",
    5947: "x = y*(y*(x*((z*x)*y)))", 40057: "x = (((y*(x*z))*x)*y)*y",
    5951: "x = y*(y*(x*((z*y)*y)))", 40208: "x = (((y*(y*z))*x)*y)*y",
    6820: "x = y*(y*((x*y)*(z*y)))", 39485: "x = (((y*z)*(y*x))*y)*y",
    6878: "x = y*(y*((z*x)*(x*y)))", 39126: "x = (((y*x)*(x*z))*y)*y",
    6895: "x = y*(y*((z*y)*(x*y)))", 39163: "x = (((y*x)*(y*z))*y)*y",
    6912: "x = y*(y*((z*z)*(x*y)))", 39214: "x = (((y*x)*(z*z))*y)*y",
    7587: "x = y*(x*((y*(z*x))*y))", 38316: "x = ((y*((x*z)*y))*x)*y",
    7701: "x = y*(y*((x*(z*x))*y))", 38303: "x = ((y*((x*z)*x))*y)*y",
    7755: "x = y*(y*((z*(x*x))*y))", 38249: "x = ((y*((x*x)*z))*y)*y",
    7763: "x = y*(y*((z*(x*z))*y))", 38565: "x = ((y*((z*x)*z))*y)*y",
    8485: "x = y*(x*(((z*x)*y)*y))", 37519: "x = ((y*(y*(x*z)))*x)*y",
    9337: "x = y*((x*y)*(y*(z*y)))", 36867: "x = (((y*z)*y)*(y*x))*y",
    9345: "x = y*((x*y)*(z*(y*y)))", 36713: "x = (((y*y)*z)*(y*x))*y",
    9384: "x = y*((x*z)*(y*(z*z)))", 36714: "x = (((y*y)*z)*(y*x))*z",
    9603: "x = y*((z*x)*(y*(x*y)))", 36514: "x = (((y*x)*y)*(x*z))*y",
    9663: "x = y*((z*y)*(x*(x*y)))", 36487: "x = (((y*x)*x)*(y*z))*y",
    9667: "x = y*((z*y)*(x*(y*y)))", 36638: "x = (((y*y)*x)*(y*z))*y",
    9680: "x = y*((z*y)*(y*(x*y)))", 36524: "x = (((y*x)*y)*(y*z))*y",
    10218: "x = y*((x*y)*((z*x)*y))", 35685: "x = ((y*(x*z))*(y*x))*y",
    10222: "x = y*((x*y)*((z*y)*y))", 35836: "x = ((y*(y*z))*(y*x))*y",
    11081: "x = y*((x*(y*x))*(z*y))", 35036: "x = ((y*z)*((x*y)*x))*y",
    11082: "x = y*((x*(y*x))*(z*z))", 34889: "x = ((y*y)*((x*z)*x))*z",
    11116: "x = y*((x*(z*x))*(y*y))", 34888: "x = ((y*y)*((x*z)*x))*y",
    11205: "x = y*((y*(x*y))*(z*y))", 35100: "x = ((y*z)*((y*x)*y))*y",
    11280: "x = y*((y*(z*y))*(x*y))", 34778: "x = ((y*x)*((y*z)*y))*y",
    12073: "x = y*(((y*x)*x)*(z*z))", 33998: "x = ((y*y)*(x*(x*z)))*z",
    12087: "x = y*(((y*x)*z)*(x*z))", 33884: "x = ((y*x)*(y*(x*z)))*z",
    12234: "x = y*(((z*x)*y)*(x*y))", 33883: "x = ((y*x)*(y*(x*z)))*y",
    12857: "x = y*((x*(y*(z*z)))*y)", 33436: "x = (y*(((z*z)*y)*x))*y",
    12883: "x = y*((x*(z*(y*x)))*y)", 33020: "x = (y*(((x*y)*z)*x))*y",
    13764: "x = y*((x*((z*y)*y))*y)", 32294: "x = (y*((y*(y*z))*x))*y",
    13849: "x = y*((y*((x*z)*z))*z)", 32281: "x = (y*((y*(y*x))*z))*z",
    13992: "x = y*((z*((x*y)*y))*y)", 32280: "x = (y*((y*(y*x))*z))*y",
    18137: "x = (y*x)*(z*((x*z)*z))", 27863: "x = ((y*(y*x))*y)*(x*z)",
    18212: "x = (y*y)*(x*((x*z)*z))", 27859: "x = ((y*(y*x))*x)*(z*z)",
    19966: "x = (y*y)*((x*(x*z))*z)", 26105: "x = (y*((y*x)*x))*(z*z)",
    22619: "x = (y*(y*x))*((z*z)*z)", 22634: "x = (y*(y*y))*((x*z)*z)",
}

# Trace-Tree Table 7: the 32 certified Austin identities = CALIBRATION set (pseudo-open; never in training)
TT_NEW_28 = [4952, 41252, 40914, 4957, 5012, 41253, 5066, 41239, 5141, 40917, 5295, 40909, 38303, 7701,
             7755, 38249, 9345, 36713, 9384, 36714, 9680, 36524, 9667, 36638, 35036, 11081, 11116, 34888]
TT_KNOWN_4 = [19966, 26105, 22619, 22634]
CALIBRATION_32 = TT_NEW_28 + TT_KNOWN_4

# ALPS-resolved pair (Austin, by saturation) -- known, so excluded from the open set
ALPS_RESOLVED = [12857, 33436]

# Table 20.3 (24 laws; finite-model status unknown)
UNKNOWN_FINITE_24 = {
    12294: "x = y*(((z*y)*x)*(x*y))", 33856: "x = ((y*x)*(x*(y*z)))*y",
    13102: "x = y*((z*(x*(x*z)))*y)", 33273: "x = (y*(((z*x)*x)*z))*y",
    17260: "x = (y*x)*(z*(x*(z*z)))", 28740: "x = (((y*y)*x)*y)*(x*z)",
    17286: "x = (y*x)*(z*(z*(x*z)))", 28626: "x = (((y*x)*y)*y)*(x*z)",
    20911: "x = (y*y)*(((z*x)*x)*z)", 25087: "x = (y*(x*(x*y)))*(z*z)",
    21714: "x = (y*(y*x))*(x*(x*z))", 24200: "x = ((y*x)*x)*((x*z)*z)",
    21864: "x = (y*(z*x))*(x*(x*y))", 24199: "x = ((y*x)*x)*((x*z)*y)",
    21865: "x = (y*(z*x))*(x*(x*z))", 24197: "x = ((y*x)*x)*((x*y)*z)",
    21866: "x = (y*(z*x))*(x*(x*w))", 24201: "x = ((y*x)*x)*((x*z)*w)",
    22446: "x = (y*(x*x))*((x*z)*z)", 22591: "x = (y*(y*x))*((x*x)*z)",
    23337: "x = ((y*x)*x)*(z*(x*z))", 23354: "x = ((y*x)*y)*(x*(x*z))",
    23357: "x = ((y*x)*y)*(x*(y*z))", 23653: "x = ((y*z)*x)*(z*(x*z))",
}
# E17260/E28740: infinite models certified by [TT]; the finite side is open.
TT_INFINITE_KNOWN = [17260, 28740]

# Finite-side observation entries (laws; settlement predicates are in observe5)
E677 = "x = y*(x*((y*x)*y))"
E255 = "x = ((x*x)*x)*x"
E854 = "x = x*((y*z)*(x*z))"
E10_RECONSTRUCTED = "x = x*(y*x)"


def open_96():
    """The open part of Table 20.2: minus the 32 calibration laws and the ALPS-resolved pair (62 laws)."""
    skip = set(CALIBRATION_32) | set(ALPS_RESOLVED)
    return {k: v for k, v in CANDIDATE_96.items() if k not in skip}


def all_order5_listed():
    d = dict(KNOWN_AUSTIN_10)
    d.update(CANDIDATE_96)
    d.update(UNKNOWN_FINITE_24)
    return d
