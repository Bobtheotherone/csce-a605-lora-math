# verify_E9663inf — independent check of agent E9663inf's claims (E9663: x = y*((z*y)*(x*(x*y))))

Night of 2026-12-01. Skeptic pass. Outcome: no claim refuted; the target itself is NOT settled (agent says so too).

## Machine-proved claims (all are "law + extra hypothesis |- a = b"; no axiom is claimed sound, so no soundness issue)
For each: TPTP file read (law is E9663 exactly; hypothesis and goal state what is claimed), Twee output read (its echoed
"input problem" matches the file; RESULT: Unsatisfiable), proof re-derived by hand, and re-run with Vampire 5.1.2.
| claim | file (runs9/night/E9663inf) | Twee out (runs9/vmrun) | my Vampire rerun (runs9/vmrun) | hand check |
| N8 one left fixed point  | n8_leftfix.p   | E9663inf_n8.twee.out    | verify_E9663inf_n8.vampire.out  Unsat | lemmas 3-8 of the Twee proof give u = e, then N7 |
| N7 one idempotent        | t10_idemelt.p  | E9663inf_t10.twee.out   | verify_E9663inf_t10.vampire.out Unsat | agent's 5-step hand proof is correct |
| N6 S3 (code indep. of z) | s3_q.p         | E9663inf_s3.twee.out    | verify_E9663inf_s3.vampire.out  Unsat | lemmas 3-9 checked: (x*y)*y = y, then N8 |
| N9 one b*(a*b) = a       | n17_semisym1.p | E9663inf_n17b.twee.out  | verify_E9663inf_n17.vampire.out Unsat | E2 at (b,a) gives d*a = a, then N8 |
| N14 medial               | s_medial.p     | E9663inf_med.twee.out   | verify_E9663inf_med.vampire.out Unsat | proof checked: idempotent, then N3 |
| N15 x*(x*y) = y*(y*x)    | s_ffsym.p      | E9663inf_ffsym.twee.out | verify_E9663inf_ffsym.vampire.out Unsat | L_y L_c L_y^2 = id => z*y indep. of z |
| N16 x*(y*x) = x*x        | s_xyx_xx.p     | E9663inf_xyxxx.twee.out | (not rerun)                      | 6-line proof checked completely |

## Hand-derived claims: every step rechecked; in addition machine cross-checks (Twee, all Unsatisfiable)
 N1 (agent's n1_leftcanc.p, never run by the agent) -> runs9/vmrun/verify_E9663inf_n1.twee.out
 N2 (agent's n2_ronto.p)                             -> verify_E9663inf_n2.twee.out
 N3 (agent's n3b_fix.p)                              -> verify_E9663inf_n3b.twee.out
 N5 right-cancellative (my x_rcanc.p)                -> verify_E9663inf_x_rcanc.twee.out
 commutative (x_comm.p)                              -> verify_E9663inf_x_comm.twee.out
 right identity (x_rid.p)                            -> verify_E9663inf_x_rid.twee.out
 N13 commuting left translations (x_lcomm.p)         -> verify_E9663inf_x_lcomm.twee.out
 N11 (x_n11.p), N12 (x_n12.p)                        -> verify_E9663inf_x_n11.twee.out, verify_E9663inf_x_n12.twee.out
 E2, E3, "c*(c*z) = c has a solution", N4 (linear / A(x)B(y)), homogeneous reduction: algebra rechecked by hand, correct.

ONE FLAWED STEP (conclusion still true): for "right identity e" the agent writes "e*(z*x) = x makes every L_z
one-to-one".  The law at y = e gives e*(z*(x*x)) = x, not e*(z*x) = x.  Correct argument: e*e = e is an idempotent, so
N7 applies (or: x := e gives e*z = e for all z, so L_e is constant and onto).  Machine: verify_E9663inf_x_rid.twee.out.

Minor wording: N6 shows that S3 cannot hold as an identity in a nontrivial model, i.e. the code depends on z for SOME
(x,y), not necessarily for every (x,y).  "Necessarily phi is onto, not one-to-one, ..." is meant for nontrivial models.

## Upgrade of one "conjecture" claim to machine-proved
The six identities that only the agent's local engine collapsed are now certified by Twee 2.6.1 on the VM
(files in this folder, outputs runs9/vmrun/verify_E9663inf_<name>.twee.out, all RESULT: Unsatisfiable):
 x_ld.p left distributive; x_rd.p right distributive; x_xyy.p (x*y)*y = x*y; x_xxy.p (x*x)*y = x*y;
 x_xyy2.p x*(y*y) = x*y; x_xyx.p (x*y)*x = y*x.

## Not checked (stated as conjectures by the agent; uncertified local Python)
 Z-ansatz searches (zsearch.py has an internal 100 s / node cap, so "exhaustive" depends on the cap not being hit; not
 rerun: too heavy for the local rules), the 71-rule structure statistics, designA.py.  The negative prover results were
 confirmed by reading the outputs: triv (Twee no RESULT, Vampire "SZS status Timeout" 1200 s), fix (same), sandwich
 (Vampire Timeout 400 s), t4, n10b, n12b, n16, n19, defdk (no RESULT line).
