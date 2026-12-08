# Measurements by the main session (written while you work; scripts in runs9/greedy9663/)

All with the interleaved order of p9/greedy9663.py, k = 28..30, shuffled seeds; brute-force verification OK in each run.

1. Cascade after a fresh birth w = a*b (cascade.py, cascade2.py): depth <= 2 in terms of NEW products.
   level 1: products old*w (y*w := x_y for y in Y_w)           - always new  (27,201 at k=30)
   level 2: products w*old (w*u := y)                          - always new  (2,741)
   level 3: requirements old*old (u*u' := x'')                 - ALWAYS already defined with the same value (2,610 / 2,037);
            never new, never a conflict. No product between two old elements is ever forced.
   The decode branch of step() never fires: every code is decoded at the moment it becomes a code (decode-completeness).
2. Level 2 is "diagonal" (level3.py, 2,336 of 2,336): w*u = y is forced exactly when u is born as (x_y, y*x_y), x_y = y*w.
   This is lemma E2 of the first E9663 report: for any d with y*d = x, the law instance (X,Y,Z) = (y,d,y) is complete once
   u = x*(y*x) exists and gives d*u = y. Here d = w.
3. Level 3 explained (level3.py, 2,037 of 2,037): when w*u = y is forced at level 2, y was ALREADY in M*u through an older
   witness r (r*u = y defined before w's birth). In 631 cases r is born with the same right factor as w (another code of
   the same b); in 1,406 cases r's birth differs (e.g. x_y itself was born as (y, r), so y*r = x_y and E2 applies to r).
   Consequence: level 2 never adds a new member to any set M*u, hence creates no new codes for old elements, hence level 3
   is vacuous. The invariant to prove is presumably of the form "if u = x*(y*x) exists and y*w = x is about to be forced,
   some older d has y*d = x" - check whether it can fail for structures where u was born in the square phase.
