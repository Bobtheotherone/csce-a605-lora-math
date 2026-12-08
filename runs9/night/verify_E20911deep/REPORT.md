# verify_E20911deep — independent check of the claims of agent E20911deep (night 2026-12-01)

Role: skeptic. Nothing was refuted. All files of mine are in runs9/night/verify_E20911deep/, prover outputs in
runs9/vmrun/verify_E20911deep_*.  The finite side of E20911 / E25087 remains OPEN (the agent did not claim otherwise).

## 1. Reduction (claim 1) — re-derived by hand AND machine-checked
Hand: every step of REPORT sec. 1 re-derived (h_z bijective and independent of z; squares = one right identity e;
R_z onto hence bijective; z -> c/z = R_x^2(z) bijective hence L_w onto; loop x o y = x*(e\y); law <=> (star)).
No unjustified use of injectivity found; each "onto => one-to-one" is applied to a self-map of the finite carrier.
Machine (Twee, all "RESULT: Unsatisfiable"; each added axiom is sound in finite models, reason in the file):
 * red1a.p  law + "h_z onto" (Skolem g)            |- a*a = b*b               -> verify_E20911deep_red1a.twee.out
 * red1b.p  same                                    |- a*(b*b) = a             -> ..._red1b.twee.out
 * red2.p   + right division (R_y onto => injective) |- a*((a/x)/x) = c, x=(d*d)*c  (L_a onto)  -> ..._red2.twee.out
 * red3.p   + left division (L_a onto => injective)  |- (star) for x o y = x*(e\y)   -> ..._red3.twee.out
 * c1_cip_ra.p / c1_ra_cip.p: (star)+CIP |- right alternative; (star)+RA |- CIP        -> ..._c1_cip_ra / _c1_ra_cip
 * c1_cip_aut.p / c1_cip_la.p: (star)+CIP |- rho automorphism, left alternative        -> ..._c1_cip_aut / _c1_cip_la
So CIP + (star) gives (CIP),(SQ),(AUT) with B=rho, theta=lam^2, as claimed.

## 2. P-form (claims 2, 3)
Hand: derived loop a.c := c/rho(a) is a loop in any loop (same e, rho, lam); R^P_{s(u)} = R_u^2 from (star); (starstar)
follows; converse M: x o y = lam(y)\x; CIP <=> P=M <=> P left alternative checked.
Machine: M_to_P.p ((star) |- (starstar) for the derived product) -> verify_E20911deep_MtoP.twee.out Unsatisfiable;
         P_to_M.p ((starstar) |- (star) for x o y = lam(y)\x)   -> verify_E20911deep_PtoM.twee.out Unsatisfiable;
         the agent's reduced_theory_check.p output (E20911deep_redchk.twee.out) read: proof of the law, Unsatisfiable.

## 3. Size bound <= 13 (claim 4) — now with an explicit SZS Unsatisfiable
The agent's output only shows "TRYING [1..14]" + time limit. I added a domain-closure axiom (at most 13 elements):
 * fmbP_le13.p (P-form: loop with divisions, starstar, a != e, |domain| <= 13), Vampire FMB:
   verify_E20911deep_Ple13.vfmb.out: sizes 1..13 tried, "SZS status Unsatisfiable", 96 s.
 * fmb_loop_le13.p (the agent's M-form file + domain closure): see the final answer for its status.
Together with sec. 1-2: no nontrivial model of E20911 / E25087 with <= 13 elements.

## 4. Affine family (claims 6, 7)
Hand part re-derived: biadditivity of beta(z,w)=(chi_z-1)(w), circle loop, formulas for lam(1+tn), (P1) and (P2), degrees
(t*g, deg g <= 2d-1 resp. 2d), g(0) = 2(nm-mn) resp. -n. Correct.
Generators gen_ring2_sat.py / gen_ringp_sat.py read line by line; conditions (3),(4),(5) are necessary for a starstar circle
loop; regenerated files are byte-identical to ring2sat_4.p and ringpsat_3_3.p.  Semantic test check_enc.py: random t and c,
unit propagation of the CNF, number of falsified unit clauses == number of violated scalar equations computed directly
(3 seeds each: 187/187, 168/168, 176/176 for F_2^4; 250/250, 254/254, 262/262 for F_3^3).
Outputs E20911deep_r2sat4.vfmb.out and E20911deep_rp33.vfmb.out say SZS Unsatisfiable (fetched from the VM; my re-runs:
see final answer).

## 5. Regular / semiregular automorphism groups (claims 8, 9, 10)
Summation argument re-derived (l = S mod A'); abelian case and ord(l) >= 4 correct (own derivation of "lam has no cycle of
length <= 3": z.lam(z) = rho(z) from starstar at x = rho(z)).  check_groups.py recomputes the admissible l: none for D7, D9,
D11, Z3xS3, GenDih(3^2), F20 and the |A'|=2 groups of order 16; 2 each for D8, SD16, Q16; 4 for D10, Dic5; 6 for F21.
Generators gen_reg.py, gen_semireg_fo.py read; regenerated files byte-identical to reg_D8/SD16/Q16/Dic5/D10/F21.p,
semiregfo_15_q7.p, semiregfo_16_q5.p, cyc_11.p.  All re-run under my tags: verify_E20911deep_regD8, _regSD16, _regQ16,
_regDic5, _regD10, _regF21, _sr15q7, _sr16q5 (.vfmb.out): all SZS Unsatisfiable.

## 6. Remarks
 * Six output files named in the claim (regfo_D8/SD16/Q16, rp33, sanpos, r2sat3) were not on the workstation; they existed
   on the VM and are now fetched into runs9/vmrun/.
 * "settled": the agent claims NO settlement; that is accurate. Nothing here decides whether (star) forces CIP in finite loops.

## 7. Final statuses of my re-runs (all jobs finished)
 * fmb_loop_le13.p -> runs9/vmrun/verify_E20911deep_le13.vfmb.out : sizes 1..13 tried, SZS Unsatisfiable (651 s).
 * fmbP_le13.p     -> runs9/vmrun/verify_E20911deep_Ple13.vfmb.out : SZS Unsatisfiable (96 s).
 * ring2sat_4.p    -> verify_E20911deep_r2sat4.vfmb.out : Unsatisfiable (238 s);  ringpsat_3_3.p -> verify_E20911deep_rp33.vfmb.out : Unsatisfiable (8 s).
 * reg_D8, reg_SD16, reg_Q16, reg_Dic5, reg_D10, reg_F21, semiregfo_15_q7, semiregfo_16_q5: all Unsatisfiable under my tags.
VERDICT: every machine-proved and hand-derived claim of E20911deep is confirmed; the two conjecture items stay conjectures.
The problem itself (are all finite E20911 models trivial?) is NOT settled.
