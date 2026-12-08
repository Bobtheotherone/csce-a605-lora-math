# Wave 2 (night of 2026-12-01): additions to runs9/night/CONTEXT.md (read that first; its RULES still bind)

## What wave 1 established (all checked by an independent skeptic unless marked)
- E20911/E25087: see runs9/night/E20911deep/REPORT.md. Finite models <-> finite loops with (★) <-> finite loops P with
  R_{λz} = L_z^{-2} (P form). Finite E20911 models satisfy E33273 (hence are trivial by the black box) iff the ★-loop has
  the crossed inverse property iff it is right alternative iff P is left alternative. Twee/Vampire/E (20-90 min) proved
  NONE of CIP, RA, LA, ρ-automorphism, nor that the derived loop c/ρ(z) is again a ★-loop. SAT (p9/loopsat.py, all
  cycle types of λ): NO finite model of order <= 18; orders 19-24 running. Minimal unsatisfiable cores grow with the
  order (9, 14, 24, 46, 73 instances of ★ at orders 11..15): no local argument. Structured families excluded by hand
  (agent): affine/ring-circle loops when p >= 2d+1; any abelian automorphism group regular on P\{e} (summation argument).
- E23357/E23653: runs9/night/E23357/REPORT.md (skeptic: all claims confirmed). Idempotent => trivial; a left translation
  with a fixed point => trivial (so x*y != y, x*y != x); (y*x)*y independent of y => trivial; no affine model in any
  characteristic; least finite model is quasiprimal with no proper subalgebra. Model search: p9/magsat.py on the VM
  (sizes 10-14, running).
- E23337/E23354: runs9/night/E23337/REPORT.md. Theorem M (smallest counterexample: at most one idempotent; case A / B);
  Conjecture (Q): u_{k+1} |> u_k cycles force equality. Model search cases A/B running.
- E17260/E28740: runs9/night/E17260/ (agent's final report pending at the time of writing).
- E9663 infinite side: runs9/night/E9663inf/REPORT.md (skeptic: all confirmed): any nontrivial model is rigid and free-like.

## Method notes
- "Shift trick" (periodic point of a definable map in a finite model -> automorphism f of M^k with F(c) = f(c)): sound, but
  useless when F is onto in every model (then M^Z with the shift satisfies the axioms whenever the law has any nontrivial
  model). It can only help with maps that have no bi-infinite orbits in infinite models (e.g. squaring in free-like
  models). A sweep of 90 problems (runs9/shift) found nothing so far.
- The published E13102 proof is in runs9/night/E13102_finite_PROOF.md and E13102_root_PROOF.md (full text, local copies).
- New tools: p9/magsat.py (SAT model finder with squaring-orbit symmetry breaking and sound pruning; selftest passed),
  p9/loopsat.py (E20911 loop form). Use them on the VM only (see their docstrings); a second VM night2 exists but is
  reserved for the main session.

## E20911: equivalent forms of the gap (main session 22:30; MACHINE-CHECKED by Twee: runs9/e20911/reform/r1..r4, all Unsatisfiable within seconds)
In a finite E20911 model (quasigroup, x*x = e, m*e = m, L := L_e, h := L^{-1}, law ⟺ ((z*x)*x)*z = h(x)):
- ALWAYS: R_x² = D_{h(x)} where D_c(z) := c/z (right division); i.e. (z*x)*x = h(x)/z.
- E33273 holds ⟺ (y*w)*y = e*w for all y,w (T_y := R_y∘L_y equals L_e for every y)
              ⟺ R_x² = R_{h²(x)} for all x (the set of right translations is closed under squaring)
              ⟺ c/z = z*h(c) for all c,z ⟺ z*h(c*z) = c ⟺ c*z = e*(z\c).
  (Proof sketch: (1) gives R_z(R_x²(z)) = h(x); if R_x² = R_{h²x} this reads T_z(h²x) = h(x) = L(h²x), so T_z = L; the
  converse by right cancellation.)  So E33273-ness is a statement about how the quasigroup relates to its PARASTROPHES
  (conjugates (M,/), (M,\), ...): E33273 models are "L-twisted semisymmetric" ((y*w)*y = L(w); plain semisymmetric is
  (y*w)*y = w), and the "derived loop triality" M -> M' -> M'' of the E20911deep report is probably the parastrophe
  action (S3 on the six conjugates). Literature to recall: semisymmetric quasigroups (x(yx) = y) are exactly those fixed by
  the cyclic parastrophe; Mendelsohn quasigroups; quasigroups isotopic to their parastrophes.
