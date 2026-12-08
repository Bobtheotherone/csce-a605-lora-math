# Laws with both halves accepted by the Lean kernel

Written 2026-12-01 19:32:14 from `lean_remote_results.json` (Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)); rebuild: `python -m p9.verified`.

A law is listed when (1) a Lean file proves that every model in which each surjective self-map is injective (and each injective one surjective), in particular every finite model, has one element, the statement re-read as the law itself; and (2) a Lean file proves ALPS's `Problem.AustinGoal` for the law: a model with two distinct elements exists. Both files compiled with exit code 0, without sorry, with axioms inside propext / Classical.choice / Quot.sound.

- finite half verified: 3771 laws; model verified: 1987 laws; **both: 1349** (ALPS-OPEN: 45; ALPS hard tier: 1304).
- For the hard tier ALPS already certifies the finite half; the files here are this lab's own proofs of it.
- Novelty: only the lab's record check is on file (column `record`); a check on the day of any claim is owed.

| id | pool | law | record |
|---|---|---|---|
| O0005 | ALPS-OPEN | `x = ((((((y ◇ x) ◇ x) ◇ (x ◇ z)) ◇ y) ◇ x) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0029 | ALPS-OPEN | `x = ((((((z ◇ y) ◇ z) ◇ x) ◇ y) ◇ (y ◇ x)) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0059 | ALPS-OPEN | `x = (((((y ◇ w) ◇ y) ◇ ((x ◇ x) ◇ z)) ◇ (y ◇ x)) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0061 | ALPS-OPEN | `x = (((((y ◇ x) ◇ ((x ◇ (y ◇ w)) ◇ z)) ◇ x) ◇ y) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0093 | ALPS-OPEN | `x = (((((y ◇ y) ◇ (x ◇ (z ◇ w))) ◇ (x ◇ y)) ◇ x) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0095 | ALPS-OPEN | `x = (((((y ◇ y) ◇ (x ◇ x)) ◇ (y ◇ y)) ◇ (x ◇ z)) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0099 | ALPS-OPEN | `x = (((((y ◇ y) ◇ (x ◇ z)) ◇ x) ◇ (x ◇ y)) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0106 | ALPS-OPEN | `x = (((((y ◇ y) ◇ (y ◇ z)) ◇ (x ◇ y)) ◇ (x ◇ x)) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0107 | ALPS-OPEN | `x = (((((y ◇ y) ◇ (y ◇ z)) ◇ (x ◇ y)) ◇ x) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0125 | ALPS-OPEN | `x = (((((y ◇ y) ◇ z) ◇ (y ◇ z)) ◇ (y ◇ (x ◇ x))) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0133 | ALPS-OPEN | `x = (((((y ◇ z) ◇ ((y ◇ x) ◇ (y ◇ w))) ◇ y) ◇ x) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0197 | ALPS-OPEN | `x = ((((y ◇ ((((x ◇ y) ◇ y) ◇ y) ◇ z)) ◇ x) ◇ y) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0234 | ALPS-OPEN | `x = ((((y ◇ ((y ◇ (x ◇ y)) ◇ z)) ◇ y) ◇ x) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0244 | ALPS-OPEN | `x = ((((y ◇ ((y ◇ z) ◇ x)) ◇ y) ◇ (y ◇ x)) ◇ y)` | IMPLIED |
| O0343 | ALPS-OPEN | `x = ((((y ◇ (z ◇ y)) ◇ y) ◇ ((x ◇ z) ◇ x)) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0443 | ALPS-OPEN | `x = ((((y ◇ y) ◇ x) ◇ ((y ◇ y) ◇ (x ◇ (z ◇ x)))) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0447 | ALPS-OPEN | `x = ((((y ◇ y) ◇ x) ◇ y) ◇ ((y ◇ x) ◇ z))` | NO PUBLIC RECORD FOUND |
| O0528 | ALPS-OPEN | `x = (((y ◇ (((x ◇ x) ◇ (x ◇ z)) ◇ z)) ◇ y) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0554 | ALPS-OPEN | `x = (((y ◇ ((x ◇ (x ◇ z)) ◇ ((x ◇ x) ◇ z))) ◇ y) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0596 | ALPS-OPEN | `x = (((y ◇ ((x ◇ z) ◇ ((x ◇ y) ◇ x))) ◇ x) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0617 | ALPS-OPEN | `x = (((y ◇ ((y ◇ y) ◇ ((x ◇ y) ◇ (z ◇ w)))) ◇ x) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0673 | ALPS-OPEN | `x = (((y ◇ (x ◇ x)) ◇ ((y ◇ y) ◇ (x ◇ z))) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0706 | ALPS-OPEN | `x = (((y ◇ (y ◇ ((y ◇ (x ◇ y)) ◇ (z ◇ x)))) ◇ x) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0707 | ALPS-OPEN | `x = (((y ◇ (y ◇ ((y ◇ (x ◇ y)) ◇ z))) ◇ x) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0769 | ALPS-OPEN | `x = (((y ◇ (z ◇ x)) ◇ ((x ◇ (y ◇ y)) ◇ x)) ◇ (y ◇ y))` | NO PUBLIC RECORD FOUND |
| O0840 | ALPS-OPEN | `x = (((y ◇ y) ◇ ((((x ◇ y) ◇ x) ◇ (y ◇ z)) ◇ x)) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0892 | ALPS-OPEN | `x = ((y ◇ (((y ◇ (z ◇ x)) ◇ (y ◇ z)) ◇ x)) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0901 | ALPS-OPEN | `x = ((y ◇ (((y ◇ z) ◇ ((y ◇ y) ◇ z)) ◇ (x ◇ x))) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0903 | ALPS-OPEN | `x = ((y ◇ (((y ◇ z) ◇ (y ◇ (z ◇ y))) ◇ x)) ◇ y)` | NO PUBLIC RECORD FOUND |
| O0915 | ALPS-OPEN | `x = ((y ◇ ((x ◇ y) ◇ x)) ◇ ((y ◇ (z ◇ x)) ◇ (y ◇ y)))` | NO PUBLIC RECORD FOUND |
| O0921 | ALPS-OPEN | `x = ((y ◇ ((y ◇ ((y ◇ (y ◇ z)) ◇ z)) ◇ (x ◇ x))) ◇ y)` | NO PUBLIC RECORD FOUND |
| O1126 | ALPS-OPEN | `x = ((y ◇ z) ◇ (x ◇ (y ◇ (z ◇ (x ◇ z)))))` | NO PUBLIC RECORD FOUND |
| O1152 | ALPS-OPEN | `x = ((z ◇ y) ◇ (x ◇ (y ◇ ((z ◇ y) ◇ (x ◇ y)))))` | NO PUBLIC RECORD FOUND |
| O1316 | ALPS-OPEN | `x = (y ◇ ((x ◇ ((z ◇ x) ◇ (x ◇ x))) ◇ ((y ◇ y) ◇ y)))` | NO PUBLIC RECORD FOUND |
| O1340 | ALPS-OPEN | `x = (y ◇ ((x ◇ (y ◇ x)) ◇ ((z ◇ (x ◇ (y ◇ x))) ◇ y)))` | IMPLIED |
| O1387 | ALPS-OPEN | `x = (y ◇ ((x ◇ y) ◇ (x ◇ (y ◇ ((z ◇ y) ◇ y)))))` | NO PUBLIC RECORD FOUND |
| O1538 | ALPS-OPEN | `x = (y ◇ (x ◇ ((y ◇ x) ◇ ((z ◇ x) ◇ (y ◇ y)))))` | NO PUBLIC RECORD FOUND |
| O1539 | ALPS-OPEN | `x = (y ◇ (x ◇ ((y ◇ x) ◇ (y ◇ ((x ◇ (z ◇ x)) ◇ y)))))` | NO PUBLIC RECORD FOUND |
| O1549 | ALPS-OPEN | `x = (y ◇ (x ◇ ((z ◇ y) ◇ ((z ◇ x) ◇ (y ◇ y)))))` | NO PUBLIC RECORD FOUND |
| O1589 | ALPS-OPEN | `x = (y ◇ (x ◇ (y ◇ ((y ◇ z) ◇ (x ◇ (z ◇ y))))))` | NO PUBLIC RECORD FOUND |
| O1614 | ALPS-OPEN | `x = (y ◇ (x ◇ (y ◇ (y ◇ ((x ◇ (z ◇ x)) ◇ y)))))` | IMPLIED |
| O1615 | ALPS-OPEN | `x = (y ◇ (x ◇ (y ◇ (y ◇ ((x ◇ (z ◇ y)) ◇ (w ◇ y))))))` | NO PUBLIC RECORD FOUND |
| O1619 | ALPS-OPEN | `x = (y ◇ (x ◇ (y ◇ (y ◇ ((z ◇ (z ◇ x)) ◇ y)))))` | IMPLIED |
| O1621 | ALPS-OPEN | `x = (y ◇ (x ◇ (y ◇ (z ◇ (x ◇ ((y ◇ z) ◇ y))))))` | NO PUBLIC RECORD FOUND |
| O1700 | ALPS-OPEN | `x = (y ◇ (y ◇ (x ◇ ((z ◇ y) ◇ ((y ◇ x) ◇ y)))))` | NO PUBLIC RECORD FOUND |

The 1304 hard-tier laws are listed in `verified.json`.
