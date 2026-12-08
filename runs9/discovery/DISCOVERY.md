# New Austin laws among the laws ALPS could not screen

Written 2026-12-01 10:48:32 by `python -m p9.discovery` from stored, re-checked certificates. Symbolic results; no language model took part in any of them.

## What is claimed, and what is not

- **52 magma laws of order 6, 7 and 8 are candidate Austin laws**: each has a nontrivial infinite model and a machine-checked derivation that every finite model has one element. ALPS (arXiv 2608.15979, release of 2026-08-16) lists all of them with status OPEN: its screening could neither find a finite model nor prove there is none.
- 92 more ALPS-OPEN laws are proved to have no nontrivial finite model; no model of them is known here.
- 148 further ALPS-OPEN laws are settled the other way: a nontrivial finite model was found on the workstation (linear, matrices: 41, linear, prime field: 107), each checked by table lookups over all assignments (list: `finite_models.json`). With the 407 the lab had, 555 of the 1,702 ALPS-OPEN classes have a finite model.
- **Status of the evidence.** "Checker-accepted" throughout: every finite-collapse derivation is accepted by at least two checkers that share no code with the prover that found it (the derivations with named inverses by three: positional replay, congruence closure, and z3 on every chain line). **Nothing here is Lean-verified yet**: the Lean files are written but there is no Lean on this workstation. The kernel-checked models of tier 1 were checked on the laptop.
- **Adversarial checks, by methods that share nothing with the provers.** No magma of size 2, 3 or 4 satisfies any law that has a finite-collapse derivation (exhaustive enumeration at 2 and 3; z3 on all ground instances at 4); at size 5, z3 answers unsat for 136 of 141 and times out on 5; the complete search of the linear family finds no model for any of them. On 699 control laws that DO have finite models, neither prover version produced a proof.
- **Novelty.** `p8.recordcheck` (class keys against the lab's stored public lists) and a web check of 2026-12-01 found no public statement about any ALPS-OPEN law. Where the verdict is IMPLIED, the candidate is a substitution instance of a law with a public model, so its MODEL half is one line from the public record; its finite half is not. The final record check on the day of a claim is still to be made.

## The candidates

Tier 1: kernel-checked term model and an own derivation. Tier 2: clause model accepted by both clause checkers, functional, exact evaluator passing; own derivation. Tier 3: weaker on one half (see the note).

| tier | id | order | law | finite half | infinite half | record | proof |
|---|---|---|---|---|---|---|---|
| 1 | O0095 | 8 | `x = ((((y*y)*(x*x))*(y*y))*(x*z))*y` | named-inverse derivation (73 lines) | kernel-checked term model + clause model (shared mask) | none found | [proofs/O0095.md](proofs/O0095.md) |
| 1 | O0443 | 8 | `x = (((y*y)*x)*((y*y)*(x*(z*x))))*y` | named-inverse derivation (56 lines) | kernel-checked term model + clause model (shared mask) | none found | [proofs/O0443.md](proofs/O0443.md) |
| 1 | O0447 | 6 | `x = (((y*y)*x)*y)*((y*x)*z)` | named-inverse derivation (25 lines) | kernel-checked term model + clause model (plain mask) | none found | [proofs/O0447.md](proofs/O0447.md) |
| 1 | O0456 | 6 | `x = (((y*y)*y)*x)*((y*x)*z)` | A4 derivation (32 lines); named-inverse derivation (40 lines) | kernel-checked term model | none found | [proofs/O0456.md](proofs/O0456.md) |
| 1 | O0673 | 7 | `x = ((y*(x*x))*((y*y)*(x*z)))*y` | A4 derivation (24 lines) | kernel-checked term model + clause model (dropped premise) | none found | [proofs/O0673.md](proofs/O0673.md) |
| 1 | O0972 | 8 | `x = (y*(x*x))*((y*((z*y)*(w*x)))*y)` | A4 derivation (29 lines); named-inverse derivation (15 lines) | kernel-checked term model + clause model (ledger v2, wcheck only) | model half IMPLIED | [proofs/O0972.md](proofs/O0972.md) |
| 2 | O0029 | 7 | `x = (((((y*z)*y)*x)*z)*(z*x))*z` | named-inverse derivation (40 lines) | clause model (plain mask) | none found | [proofs/O0029.md](proofs/O0029.md) |
| 2 | O0059 | 8 | `x = ((((y*z)*y)*((x*x)*w))*(y*x))*y` | named-inverse derivation (18 lines) | clause model (plain mask) | none found | [proofs/O0059.md](proofs/O0059.md) |
| 2 | O0061 | 8 | `x = ((((y*x)*((x*(y*z))*w))*x)*y)*y` | named-inverse derivation (195 lines) | clause model (plain mask) | none found | [proofs/O0061.md](proofs/O0061.md) |
| 2 | O0093 | 8 | `x = ((((y*y)*(x*(z*w)))*(x*y))*x)*y` | named-inverse derivation (30 lines) | clause model (dropped premise) | none found | [proofs/O0093.md](proofs/O0093.md) |
| 2 | O0099 | 7 | `x = ((((y*y)*(x*z))*x)*(x*y))*y` | named-inverse derivation (40 lines) | clause model (dropped premise) | none found | [proofs/O0099.md](proofs/O0099.md) |
| 2 | O0106 | 8 | `x = ((((y*y)*(y*z))*(x*y))*(x*x))*y` | named-inverse derivation (172 lines) | clause model (dropped premise) | none found | [proofs/O0106.md](proofs/O0106.md) |
| 2 | O0107 | 7 | `x = ((((y*y)*(y*z))*(x*y))*x)*y` | named-inverse derivation (44 lines) | clause model (dropped premise) | none found | [proofs/O0107.md](proofs/O0107.md) |
| 2 | O0133 | 8 | `x = ((((y*z)*((y*x)*(y*w)))*y)*x)*y` | A4 derivation (18 lines); named-inverse derivation (22 lines) | clause model (dropped premise) | none found | [proofs/O0133.md](proofs/O0133.md) |
| 2 | O0234 | 7 | `x = (((y*((y*(x*y))*z))*y)*x)*y` | named-inverse derivation (54 lines) | clause model (dropped premise) | none found | [proofs/O0234.md](proofs/O0234.md) |
| 2 | O0244 | 7 | `x = (((y*((y*z)*x))*y)*(y*x))*y` | named-inverse derivation (74 lines) | clause model (dropped premise) | model half IMPLIED | [proofs/O0244.md](proofs/O0244.md) |
| 2 | O0528 | 7 | `x = ((y*(((x*x)*(x*z))*z))*y)*y` | named-inverse derivation (168 lines) | clause model (dropped premise) | none found | [proofs/O0528.md](proofs/O0528.md) |
| 2 | O0554 | 8 | `x = ((y*((x*(x*z))*((x*x)*z)))*y)*y` | named-inverse derivation (128 lines) | clause model (dropped premise) | none found | [proofs/O0554.md](proofs/O0554.md) |
| 2 | O0617 | 8 | `x = ((y*((y*y)*((x*y)*(z*w))))*x)*y` | named-inverse derivation (30 lines) | clause model (dropped premise) | none found | [proofs/O0617.md](proofs/O0617.md) |
| 2 | O0769 | 8 | `x = ((y*(z*x))*((x*(y*y))*x))*(y*y)` | named-inverse derivation (68 lines) | clause model (program of another law (instance closure)) | none found | [proofs/O0769.md](proofs/O0769.md) |
| 2 | O0840 | 8 | `x = ((y*y)*((((x*y)*x)*(y*z))*x))*y` | named-inverse derivation (35 lines) | clause model (dropped premise) | none found | [proofs/O0840.md](proofs/O0840.md) |
| 2 | O0892 | 7 | `x = (y*(((y*(z*x))*(y*z))*x))*y` | named-inverse derivation (146 lines) | clause model (plain mask) | none found | [proofs/O0892.md](proofs/O0892.md) |
| 2 | O0903 | 7 | `x = (y*(((y*z)*(y*(z*y)))*x))*y` | named-inverse derivation (129 lines) | clause model (plain mask) | none found | [proofs/O0903.md](proofs/O0903.md) |
| 2 | O0915 | 8 | `x = (y*((x*y)*x))*((y*(z*x))*(y*y))` | A4 derivation (20 lines); named-inverse derivation (31 lines) | clause model (dropped premise) | none found | [proofs/O0915.md](proofs/O0915.md) |
| 2 | O0921 | 8 | `x = (y*((y*((y*(y*z))*z))*(x*x)))*y` | named-inverse derivation (54 lines) | clause model (dropped premise) | none found | [proofs/O0921.md](proofs/O0921.md) |
| 2 | O1126 | 6 | `x = (y*z)*(x*(y*(z*(x*z))))` | named-inverse derivation (161 lines) | clause model (plain mask) | none found | [proofs/O1126.md](proofs/O1126.md) |
| 2 | O1152 | 7 | `x = (y*z)*(x*(z*((y*z)*(x*z))))` | named-inverse derivation (156 lines) | clause model (ledger v2) | none found | [proofs/O1152.md](proofs/O1152.md) |
| 2 | O1340 | 8 | `x = y*((x*(y*x))*((z*(x*(y*x)))*y))` | named-inverse derivation (127 lines) | clause model (dropped premise) | model half IMPLIED | [proofs/O1340.md](proofs/O1340.md) |
| 2 | O1387 | 7 | `x = y*((x*y)*(x*(y*((z*y)*y))))` | named-inverse derivation (45 lines) | clause model (ledger v2) | none found | [proofs/O1387.md](proofs/O1387.md) |
| 2 | O1537 | 8 | `x = y*(x*((y*x)*((z*x)*((x*y)*y))))` | named-inverse derivation (43 lines) | clause model (plain mask) | none found | [proofs/O1537.md](proofs/O1537.md) |
| 2 | O1538 | 7 | `x = y*(x*((y*x)*((z*x)*(y*y))))` | named-inverse derivation (33 lines) | clause model (dropped premise) | none found | [proofs/O1538.md](proofs/O1538.md) |
| 2 | O1539 | 8 | `x = y*(x*((y*x)*(y*((x*(z*x))*y))))` | named-inverse derivation (83 lines) | clause model (dropped premise) | none found | [proofs/O1539.md](proofs/O1539.md) |
| 2 | O1549 | 7 | `x = y*(x*((z*y)*((z*x)*(y*y))))` | named-inverse derivation (188 lines) | clause model (ledger v2) | none found | [proofs/O1549.md](proofs/O1549.md) |
| 2 | O1555 | 8 | `x = y*(x*(y*((((z*x)*(w*z))*x)*y)))` | named-inverse derivation (37 lines) | clause model (ledger v2) | model half IMPLIED | [proofs/O1555.md](proofs/O1555.md) |
| 2 | O1589 | 7 | `x = y*(x*(y*((y*z)*(x*(z*y)))))` | named-inverse derivation (280 lines) | clause model (plain mask) | none found | [proofs/O1589.md](proofs/O1589.md) |
| 2 | O1593 | 8 | `x = y*(x*(y*((z*x)*((x*(w*y))*y))))` | named-inverse derivation (68 lines) | clause model (D3 program) | none found | [proofs/O1593.md](proofs/O1593.md) |
| 2 | O1614 | 7 | `x = y*(x*(y*(y*((x*(z*x))*y))))` | named-inverse derivation (188 lines) | clause model (ledger v2) | model half IMPLIED | [proofs/O1614.md](proofs/O1614.md) |
| 2 | O1615 | 8 | `x = y*(x*(y*(y*((x*(z*y))*(w*y)))))` | named-inverse derivation (20 lines) | clause model (plain mask) | none found | [proofs/O1615.md](proofs/O1615.md) |
| 2 | O1619 | 7 | `x = y*(x*(y*(y*((z*(z*x))*y))))` | named-inverse derivation (183 lines) | clause model (ledger v2) | model half IMPLIED | [proofs/O1619.md](proofs/O1619.md) |
| 2 | O1621 | 7 | `x = y*(x*(y*(z*(x*((y*z)*y)))))` | named-inverse derivation (177 lines) | clause model (plain mask) | none found | [proofs/O1621.md](proofs/O1621.md) |
| 2 | O1665 | 8 | `x = y*(y*((y*x)*((z*(x*x))*(x*y))))` | named-inverse derivation (186 lines) | clause model (plain mask) | none found | [proofs/O1665.md](proofs/O1665.md) |
| 2 | O1673 | 6 | `x = y*(y*((z*(y*x))*(x*y)))` | named-inverse derivation (52 lines) | clause model (plain mask) | none found | [proofs/O1673.md](proofs/O1673.md) |
| 2 | O1700 | 7 | `x = y*(y*(x*((z*y)*((y*x)*y))))` | named-inverse derivation (62 lines) | clause model (dropped premise) | none found | [proofs/O1700.md](proofs/O1700.md) |
| 3 | O0030 | 7 | `x = ((((y*((x*z)*z))*x)*y)*y)*y` | named-inverse derivation (143 lines) | none in the lab; public: instance of ETP order-5 E5093 (claimed, unrefereed: ETP Table 20.2: fi | model half IMPLIED | [proofs/O0030.md](proofs/O0030.md) |
| 3 | O0074 | 7 | `x = ((((y*x)*(y*(z*w)))*y)*x)*y` | implies H0079 | clause model (ledger v2) | none found | [proofs/O0074.md](proofs/O0074.md) |
| 3 | O0197 | 8 | `x = (((y*((((x*y)*y)*y)*z))*x)*y)*y` | named-inverse derivation (30 lines) | clause model (plain mask, evaluator undecided) | none found | [proofs/O0197.md](proofs/O0197.md) |
| 3 | O0642 | 7 | `x = ((y*(x*((y*z)*x)))*(y*x))*y` | named-inverse derivation (225 lines) | none in the lab; public: instance of ETP order-5 E10218 (claimed, unrefereed: ETP Table 20.2: f | model half IMPLIED | [proofs/O0642.md](proofs/O0642.md) |
| 3 | O1306 | 8 | `x = y*((x*((y*z)*x))*(y*((y*x)*y)))` | implies H0418 | clause model (D3 program) | none found | [proofs/O1306.md](proofs/O1306.md) |
| 3 | O1376 | 7 | `x = y*((x*y)*(((x*(z*y))*y)*y))` | named-inverse derivation (40 lines) | none in the lab; public: instance of ETP order-5 E10222 (claimed, unrefereed: ETP Table 20.2: f | model half IMPLIED | [proofs/O1376.md](proofs/O1376.md) |
| 3 | O1541 | 8 | `x = y*(x*((y*z)*(y*((x*(y*z))*y))))` | named-inverse derivation (43 lines) | clause model (shared mask, wcheck only) | none found | [proofs/O1541.md](proofs/O1541.md) |
| 3 | O1553 | 8 | `x = y*(x*(y*((((x*z)*(w*z))*x)*y)))` | named-inverse derivation (89 lines) | clause model (ledger v2, wcheck only) | model half IMPLIED | [proofs/O1553.md](proofs/O1553.md) |
| 3 | O1554 | 8 | `x = y*(x*(y*((((y*z)*(w*z))*x)*y)))` | named-inverse derivation (89 lines) | clause model (ledger v2, wcheck only) | model half IMPLIED | [proofs/O1554.md](proofs/O1554.md) |

## Laws proved finitely collapsing, no model known here

| id | order | law | finite half | record |
|---|---|---|---|---|
| O0037 | 7 | `x = ((((y*(x*y))*z)*x)*(z*x))*z` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0038 | 8 | `x = ((((y*(x*z))*(x*z))*y)*x)*(y*w)` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0045 | 6 | `x = ((((y*(x*z))*y)*z)*x)*z` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0066 | 7 | `x = ((((y*x)*(x*z))*(y*z))*x)*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0068 | 7 | `x = ((((y*x)*(x*z))*x)*y)*(y*w)` | implies H2653; named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0143 | 8 | `x = ((((y*z)*(x*z))*(x*x))*(y*x))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0172 | 8 | `x = ((((y*z)*y)*x)*(y*w))*(y*(x*z))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0212 | 8 | `x = (((y*((x*(y*z))*(y*w)))*x)*y)*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0213 | 8 | `x = (((y*((x*(y*z))*(w*w)))*x)*y)*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0251 | 8 | `x = (((y*(x*(x*z)))*x)*y)*((y*w)*y)` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0255 | 8 | `x = (((y*(x*(z*w)))*((x*w)*y))*x)*y` | implies H1577; implies H3233; named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0256 | 8 | `x = (((y*(x*(z*w)))*(x*(y*w)))*x)*y` | implies H3428; implies H3501; named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0257 | 8 | `x = (((y*(x*(z*w)))*(x*(y*z)))*x)*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0259 | 8 | `x = (((y*(x*(z*y)))*((x*y)*y))*x)*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0264 | 8 | `x = (((y*(x*y))*(x*z))*(y*(y*x)))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0272 | 7 | `x = (((y*(x*z))*((x*y)*y))*x)*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0274 | 7 | `x = (((y*(x*z))*(x*(x*z)))*y)*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0278 | 8 | `x = (((y*(x*z))*x)*(x*y))*((y*w)*y)` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0279 | 8 | `x = (((y*(x*z))*x)*(y*x))*((y*w)*y)` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0359 | 7 | `x = (((y*x)*((x*x)*z))*y)*(y*y)` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0377 | 7 | `x = (((y*x)*(x*z))*(x*y))*(y*y)` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0389 | 8 | `x = (((y*x)*(y*z))*(((x*y)*y)*x))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0455 | 7 | `x = (((y*y)*y)*x)*((y*x)*(z*y))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0529 | 8 | `x = ((y*(((x*x)*z)*(x*w)))*(x*y))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0530 | 8 | `x = ((y*(((x*x)*z)*(x*x)))*(x*y))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0541 | 8 | `x = ((y*(((y*x)*(x*x))*z))*(x*y))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0549 | 8 | `x = ((y*((x*((z*x)*w))*x))*(x*y))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0566 | 8 | `x = ((y*((x*(z*w))*(x*y)))*(y*x))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0568 | 7 | `x = ((y*((x*(z*w))*x))*(x*y))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0579 | 8 | `x = ((y*((x*x)*x))*(x*(y*(z*x))))*y` | implies H3735; implies H3970; named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0580 | 8 | `x = ((y*((x*x)*x))*(x*(y*(z*y))))*y` | implies H3735; implies H3970; named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0590 | 8 | `x = ((y*((x*y)*((x*y)*(z*w))))*x)*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0599 | 7 | `x = ((y*((x*z)*(x*y)))*(y*x))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0634 | 8 | `x = ((y*(z*x))*(y*((x*w)*(w*z))))*w` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0658 | 7 | `x = ((y*(x*(y*z)))*(y*(y*x)))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0674 | 7 | `x = ((y*(x*x))*(x*(y*(z*w))))*y` | implies H1451, H2329; named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0675 | 8 | `x = ((y*(x*y))*((x*((z*w)*w))*x))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0690 | 7 | `x = ((y*(x*z))*(y*(y*x)))*(y*y)` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0693 | 8 | `x = ((y*(y*(((x*z)*y)*(z*w))))*x)*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0703 | 8 | `x = ((y*(y*((x*y)*z)))*(x*(w*w)))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0742 | 6 | `x = ((y*(y*x))*(y*(x*z)))*z` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0804 | 6 | `x = ((y*x)*((z*y)*(x*z)))*z` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0807 | 7 | `x = ((y*x)*(y*((x*(x*z))*z)))*z` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0870 | 7 | `x = ((y*z)*(y*(z*z)))*((x*x)*z)` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0874 | 7 | `x = (y*z)*(x*(z*(z*((w*x)*z))))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0876 | 8 | `x = (y*z)*(x*(z*(z*(w*((z*x)*z)))))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0882 | 7 | `x = (y*((((z*x)*x)*x)*(z*y)))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0886 | 7 | `x = (y*(((x*y)*(z*x))*(x*z)))*y` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0898 | 7 | `x = (y*(((y*x)*(y*z))*(x*z)))*y` | A4 derivation; named-inverse derivation | NO PUBLIC RECORD FOUND |
| O0993 | 7 | `x = (y*(z*(x*z)))*(x*(z*(z*z)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1021 | 8 | `x = (y*x)*((x*(y*x))*((z*(w*z))*y))` | A4 derivation; named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1142 | 7 | `x = (y*z)*((y*x)*((z*z)*(x*z)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1161 | 7 | `x = y*((((x*z)*y)*x)*((x*x)*y))` | implies H1451, H2329; named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1170 | 7 | `x = y*((((y*z)*y)*x)*((x*x)*y))` | implies H1451, H2329; named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1182 | 8 | `x = y*((((z*w)*w)*x)*(y*(x*(w*y))))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1209 | 8 | `x = y*(((y*(y*(x*x)))*(x*z))*(z*z))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1217 | 8 | `x = y*(((y*(y*x))*(x*(z*z)))*(z*z))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1240 | 8 | `x = y*(((z*(x*y))*x)*((x*(w*x))*y))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1250 | 8 | `x = y*(((z*(y*y))*x)*((x*(w*x))*y))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1252 | 8 | `x = y*(((z*(z*y))*x)*((x*(w*x))*y))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1268 | 7 | `x = y*(((z*y)*x)*(((x*x)*x)*y))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1272 | 8 | `x = y*(((z*y)*x)*((x*(w*(x*w)))*y))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1323 | 8 | `x = y*((x*(x*x))*((((z*y)*x)*y)*y))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1361 | 8 | `x = y*((x*x)*((((z*w)*(w*x))*y)*y))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1400 | 8 | `x = y*((y*((y*z)*x))*(y*(x*(z*y))))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1411 | 7 | `x = y*((y*(x*y))*(x*((z*y)*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1412 | 7 | `x = y*((y*(x*z))*(x*((z*y)*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1414 | 8 | `x = y*((y*x)*(((z*x)*y)*(x*(w*y))))` | implies H3130; named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1419 | 7 | `x = y*((y*x)*((x*((z*x)*x))*y))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1424 | 6 | `x = y*((y*x)*((x*(z*x))*y))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1430 | 7 | `x = y*((y*x)*((z*(x*y))*(x*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1433 | 7 | `x = y*((y*x)*((z*(z*x))*(x*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1444 | 7 | `x = y*((y*x)*(x*((z*(z*x))*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1445 | 7 | `x = y*((y*x)*(x*(y*((z*x)*z))))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1448 | 7 | `x = y*((y*x)*(z*(z*(y*(x*z)))))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1475 | 8 | `x = y*((z*x)*(y*(((w*z)*x)*(x*y))))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1493 | 7 | `x = y*(x*(((z*y)*x)*((w*y)*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1513 | 8 | `x = y*(x*((x*y)*((z*x)*((x*y)*y))))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1530 | 8 | `x = y*(x*((y*(z*x))*(((w*z)*y)*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1535 | 8 | `x = y*(x*((y*z)*(((w*(z*w))*x)*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1572 | 8 | `x = y*(x*(y*(((z*(w*z))*x)*(w*y))))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1574 | 8 | `x = y*(x*(y*(((z*(z*w))*x)*(w*y))))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1576 | 8 | `x = y*(x*(y*(((z*w)*(w*x))*(y*y))))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1629 | 7 | `x = y*(y*(((x*(x*z))*(z*x))*y))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1666 | 8 | `x = y*(y*((z*(((w*w)*x)*x))*(x*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1667 | 8 | `x = y*(y*((z*(((w*z)*x)*x))*(x*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1668 | 8 | `x = y*(y*((z*((w*x)*x))*(x*(z*y))))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1671 | 7 | `x = y*(y*((z*(x*(x*z)))*(x*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1674 | 8 | `x = y*(y*((z*x)*((z*((w*x)*x))*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1684 | 8 | `x = y*(y*(x*((z*(((w*x)*x)*x))*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1686 | 8 | `x = y*(y*(x*((z*(((w*z)*x)*x))*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |
| O1688 | 8 | `x = y*(y*(x*((z*(x*((w*z)*x)))*y)))` | named-inverse derivation | NO PUBLIC RECORD FOUND |

## The ALPS evaluation pool (hard tier): where the lab stands against the public record

The ALPS hard tier has 4027 laws (3676 duality classes), each certified by ALPS to have no nontrivial finite model and resolved by none of its eight prover configurations. For such a law a nontrivial infinite model settles it as an Austin law.
- **The lab's files hold a checker-accepted infinite model for 1580 of them (1491 duality classes)**: 1048 from the laptop phases (the record-check table of 2026-11-20: single masks, 46 term models) and 532 more certified on the workstation on 2026-11-30 (witness-aware checker, shared-variable masks, dropped-premise masks). List: `hard_tier_models.json`.
- **Public record.** ALPS's portfolio resolves 2.2 % of its pool. Trace-Tree (arXiv 2609.05690v3) reports 636 certificates, of which 600 are ALPS-only classes, by enumerating masks of the law's term: the construction the lab's plain masks re-implement. Which 600 is not known here (the lab's rule A4 keeps that repository closed), so **at least 980 of the lab's entries are beyond the public count**.
- These were on the laptop for weeks and were not counted as a win because they are symbolic, and because the status tool answers "settled" for every hard-tier law. The paper's own count shows that most are not settled publicly.
- Not Lean-verified here; the ALPS judge was not run here.


## How to finish the verification (on the laptop, about a second per file)

0. One command does steps 1 and the bookkeeping: `python -m p9.lean_batch9 --lean "C:/Users/dimen/.elan/bin/lean.exe +leanprover/lean4:v4.35.0"` (it re-reads each file's main theorem with its own parser, checks that it states the law and nothing else is assumed, compiles, and writes `runs9/discovery/lean_results.json`; on the workstation its `--dry-run` passes for all files).
1. Finite halves, core Lean 4 (no Mathlib): `lean.exe +leanprover/lean4:v4.35.0 <file>` for each file named in `candidates.json` under `finite_half[*].lean` (and `lean_expanded` where present: that one is written by A4's generator, whose files compiled before). The files of `runs9/qprover/lean/` come from a generator written on 2026-12-01 in the same style and have never been compiled: expect to fix syntax if one fails, not mathematics.
2. `<id>_mathlib.lean` wraps the core theorem for `[Finite M]` (from `mdtools/lean/MDProofs`: `lake env lean <file>`).
3. Model halves of tiers 2 and 3: the clause programs are in `candidates.json`; `p8/clauselean.py` writes their Lean certificates on the laptop.
4. Record check on the day of the claim (ALPS repository and arXiv listing, Trace-Tree, the Order5 repository, the ETP blueprint and Zulip).

## How the finite halves were found

Two provers, both untrusted, both producing derivations that independent checkers replay. The older one (`p8/fintheory.py`, 2026-11-20) works in the pure magma signature. The newer one (`p9/qprover.py`, 2026-12-01) gives a NAME to the inverse of a map as soon as the finite inverse rule shows it is a bijection, and completes in the extended signature. A name is a definition and assumes nothing; but without names many of these proofs cannot be written at all: expanded into the magma signature their largest term has up to 10^23 symbols. On the lab's development set of 103 laws certified to have no finite model the older prover proves 68 and the newer one 82 at the same budget (92 at ten times the budget), and neither proves any of the control laws that have finite models.

