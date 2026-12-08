# E9663: route to a nontrivial model (status file)

Provenance (rule A1): agent-derived (Claude, lab agent, night of 2026-12-01/02). Nothing here is "Verified" in the
sense of rule A2. Each claim below is labelled machine-tested, checker-accepted (a first-order prover found a proof),
or hand proof. Nothing is called new before the record check of rule A7.

## Statement aimed at

E9663: `x = y*((z*y)*(x*(x*y)))`. The finite side is publicly trivial: every finite model has one element. The
infinite side is open in the lab's record (`frontier.md`, G1). A nontrivial model of E9663 would make it an Austin law.

## Notation (partial magma S)

| Symbol | Meaning |
|---|---|
| `Rt(s)` | `{r*s}` |
| `Up(s)` | `{y : s = x*(y*x)}` |
| `Rt+(s)` | `Rt(s) u Up(s)` |
| `F(s)` | `{x*(x*s)}`, with `f_s(x) = x*(x*s)` |
| code for `s` | element `t` born (fresh) as `c*f` with `c` in `Rt+(s)` and `f` in `F(s)` |

## Facts valid in every model (hand proofs)

- **L1.** Left multiplication is onto: `y*((z*y)*(x*(x*y))) = x`.
- **E2.** If `y*d = x`, then `d*(x*(y*x)) = y`. This is the law instance `x:=y, y:=d, z:=y`. With L1, `y` lies in
  `M*(x*(y*x))` in every model. This is why the construction uses `Rt+` instead of `Rt`.

## Construction GA (`p9/greedy9663.py`, class `GA`)

Every undefined pair gets a fresh element unless a decode forces its value. A decode is `s*t := f_s^{-1}(f)` when `t`
is a code for `s` (`t` born as `c*f`, `c` in `Rt+(s)`, `f` in `F(s)`). Requirements propagate in a cascade.

The plain construction (`Rt` instead of `Rt+`) is **order-sensitive** (machine-tested). An adversarial order
conflicts once E2 puts `y` into `Rt(u)` late.

## Invariants (round g5, `runs9/e9663ext/gen_ext3.py`)

| Name | Statement |
|---|---|
| fun | `p` is a partial function |
| dom | products only between old elements |
| bthp | births are products |
| bthinj | an element is born from one pair only |
| wf | birth order: parents precede the child |
| dec | every non-birth product `s*t = v`: `t` is a code for `s` and `f_s(v) = f` |
| nolate | no birth `s*t` with `t` a code for `s` |
| closed | every code pair `(s,t)` is defined |
| inj | `f_s` is one-to-one |
| nolfp | `r*s != s` |
| codebirth | `c` in `Rt+(y)`, `f` in `F(y)`, `c*f` defined, implies `c*f` is a birth |
| noidem | `x*x != x` |
| nosemi | no `y*x = q` with `x*q = y` |
| noxxx | no `x*x = q` with `x*q = x` |
| noswap | no `x*s = q` with `x*q = s` |
| codesep | no code of `s` lies in `Rt+(s)` |

## Extension lemma

The step, for an undefined pair `(a,b)` of old elements:

1. `w` is born fresh as `a*b`.
2. Level 1: `y*w := x` for each old `y` with `a` in `Rt+(y)` and `b = f_y(x)` (the set `Y`).
3. Level 2: `w*u := x` for each `u = c*f` with `c` in `Rt+(w)` and `f = f_w(x)`.

~~By `sr_p2` this is exactly `w*(x_y*(y*x_y)) := y`, the E2 shape.~~ **Withdrawn 2026-12-02.** That relied on the step
lemma `lx_up`, which is false under some processing orders (machine-tested). The exact form is `sr_p2u`: level 2
consists of the regular products `w*(x_y*(y*x_y)) := y` **and** the virtual products `w*(c*(y*x_y)) := y` for every
`c` with `c*a = b` (`c` in `Up(w)`). `sr_p2u` is machine-tested: it agrees exactly with the Python step on 294
adverse and 229 ordinary steps.

Proof layers (`gen_ext5.py`; corrected base in `gen_ext23.py`):

- **Layer 1:** step lemmas from the invariants.
- **Layer 2:** step-relation lemmas `sr_*`.
- **Layer 3:** preservation of each invariant.

`static_law` (the invariants of one structure imply the law) is proved.

## Limit argument (hand proof)

1. Start with two generators, no products and no births. Every invariant holds vacuously.
2. Enumerate all pairs of natural numbers so that each appears infinitely often. Apply the step to a pair when both
   elements exist and the product is undefined.
3. Every step preserves the invariants (extension lemma) and extends the table. So the union `M` is a partial magma
   in which the invariants hold.
4. `M` is total: a pair is processed again after both elements exist.
5. Every law instance holds in `M`. Its four inner products are defined at some stage, and `static_law` holds there.
6. `M` has at least two elements. Hence E9663 has a nontrivial model, which is infinite by the public finite
   triviality.

## Corrections of 2026-12-02 (night)

Python validation found these statements in the proof base **false**. Each is a reachable counterexample, found
with the stated checker:

| Statement | Role | Found by | Repair |
|---|---|---|---|
| `lx_up` | member (step lemma) | adverse processing order (`lxup_adv.py`, `advmem.py` control 24/24) | `lx_upb`: `c = x_y` **or** `c*f` is a birth |
| `sr_p2` | layer-2 step characterisation | `l2check.py` | `sr_p2u` (adds the virtual level-2 products) |
| `sr_rt` | layer-2 | `l2check.py`, 281 violations | `sr_rtv` (or `s = c*(y*x_y)`, `c*a = b`, `y` in `Y`), 0 violations |
| `sr_wcode` | layer-2 | `l2check.py`, 300 violations | `sr_wcodev` (adds the virtual codes), 0 violations |
| `ct_l2` | creation-time axiom | `ctl2check.py`, `axcheck.py`: once per adverse pair | `ct_l2v` (regular or virtual shape), 0 violations |
| `lx_rt` | member | `repro_samexb.py`: order `(Y2,x2)`, `(x1, Y2*x2)`, then `(a,b)` when two members of `Y` have different `x` | `lx_rtwa` (`C = x2` or `C*a = b`), `lx_rtwb` (`C = x2` or `C*F` a birth). The intended reason for `lx_rtwa`, candidate `lm_xUp`, is false (`advmem3.py`, seed 5700060). So `lx_rtwa` is doubtful. The general route (`sr_p2g`, `sr_rtg`, `sr_wcodeg`) with `ct_l2g` (round `g27`) avoids it |
| `lm_samexb` | member | `advmem.py`, ordinary drive, seed 51340 | withdrawn |
| `lm_W1dA` | member | `advmem.py`, ordinary drive, seed 51122; VM run 8 more | withdrawn |
| `lm_W1` | member | VM run (`advmem2.py`, 21M steps): 4 violations | withdrawn |
| `st_PPX1*`, `st_PPQ1*` | pending-pair invariants | follows from the `lm_samexb` witness | withdrawn |

A proof is kept only if its used axioms (as Vampire lists them) contain none of these. That leaves 80 of the 131
round g20/g21 theorems. 34 older stored proofs used one of them and are void until re-proved: the core preservation
proofs `ga5m_*`, all `ga5s_*`, `ga6`, `g10c` `c_ct_*`, `c_dchar1/2` and several `c_hist_*`, the `g15`/`g19` `c_st_*`,
and `q_ct_yv`, `q_lm_ww`. Round g23 re-proves them on the corrected base. The typed case split
(`ycase.CT_L2V`) and the translations now include the virtual case: 3801 sub-cases, 7117 non-trivial translations.

Lesson: these counterexamples occur about once per 500k steps, and 1.4M-step validations missed them. Members are
now validated at scale on the cloud VMs (`advmem2.py`, `axcheck.py`).

Validation at scale (machine-tested, 2026-12-02 05:07-05:31):

- **Axioms** (`axcheck.py`, 18,404 final states, 626 adverse pairs): no violation of `ct_ss`, `ct_bth`, `ct_l1`,
  `ct_l2v`, DCHAR1-3, the static invariants (C1, C1b, C1c, C1d, S1, W2, J, I) or the 16 invariants. These cover
  14.26M level-1 products and 887k level-2 products.
- **Members** (`advmem2.py`, 21.0M fresh steps, 166 adverse pairs): only `lm_W1` and `lm_W1dA` are violated. These
  drives contain no `lx_rt`-type adverse orders; `advmem3.py` adds them.

## The general level-2 route (2026-12-02, 05:40-07:00)

The exact level-2 form (`sr_p2u`: every level-2 product is regular or virtual) needs `lx_rtwa`, which is doubtful.
The general route avoids it. Layer 2 states the level-2 products for **every** `C` in `Rt+(w)`:
`w*(C*(z*x_z)) := z`, with `C` regular (`C = x_z`), cross (`C = x_W`, `W` in `Y`) or virtual (`C*a = b`).

| Layer-2 lemma | Proof uses (checker-accepted) |
|---|---|
| `sr_p2g` | `i_dom`, `i_inj`, `i_noswap`, `lm_Fb`, `lm_M5` |
| `sr_rtg` | invariants, `lm_M5` |
| `sr_wcodeg` | invariants, `lm_Fb`, `lm_M5` |
| `sr_fv` | `i_dom`, `i_inj`, `lm_M5`, `lm_M7V0`, `lm_M7X0` |
| `sr_up` | `i_dom`, `i_inj`, `lm_M1`, `lm_M5`, `lm_M2V0`, `lm_M2X0` |
| `sr_code` | `i_bthp`, `i_dom`, `i_wf`, `sr_fv`, `sr_up`, `sr_rtg`, `lm_ZFrtV0`, `lm_ZFrtX0` |

The three invariants that timed out on the full base are proved by **case split** (`gen_ext23h.py`). Each case is
its own problem, and a glue problem derives the invariant from its cases:

- **codebirth.** Its cases are `cb_w_old`, `cb_o_rn`, `cb_o_nr`, `cb_l1` and `cb_l2`. The crux is `cb_w_old`: every
  level-2 argument is a birth (by `lm_ubirth`, `lx_rtwb`, `lx_upb`).
- **dec.** Its cases are `dec_old`, `dec_l1` and `dec_l2`.
- **codesep.** Its cases are `cs_T_w`, `cs_S_w`, `cs_old_c` and `cs_old_n`.

Analogs and candidate lemmas:

- **Virtual (V) and cross (X) analogs** of the members. The cross forms also cover the regular case.
- **New candidate lemmas:**
  - `lm_aUb`: `a*U != b` for a level-2 argument `U`.
  - `lm_ZFrt`: if `Z*F` is defined, with `F` in `F(U)` and `U` a level-2 argument of `Z`, then `Z` is in `Rt+(U)`.
  - `lm_Zcode`: `Z` is not an old code of `U`.
- **Evidence:** all are machine-tested (Python, about 6M steps in total, no violation). Cross level-2 arguments are
  very rare (2 instances), so the cross forms are tested almost only on regular instances.
- **False candidate:** `lm_ZFn` (`Z*F` undefined) is false, with 1041 violations.

Ledger of the general route (scratchpad `gledger.py`), as of 06:50. It is the closure from `static_law`: every
axiom a proof uses becomes an obligation. A proof counts only if it avoids the withdrawn statements, `lx_rtwa` and
the exact level-2 forms.

- **98 obligations: 66 proved, 32 open.**
- **Open preservation obligations:** `ct_l2v`, `st_I`, `st_S1`.
- **Open members (29):** 22 of them are the candidates and analogs above. The others are `lm_YRt`, `lm_FY`, `lm_sameq`,
  `lm_R2`, `lm_Fb`, `lx_rtwb` and `lx_upb`, each with some open typed sub-cases.
- **Size of the member work:** the candidates alone have about 19,000 typed sub-cases (rounds `g24x`, `g24y`).

Nothing here is a proof of the extension lemma yet.

### Correction (06:45): the route above still relied on `lx_rtwa`, through `ct_l2v`

The route above dropped the member `lx_rtwa`, but it kept two things that carry the same claim:

- The creation-time axiom `ct_l2v`, which says every level-2 product is regular or virtual. Preserving `ct_l2v` at
  a step is the claim that the step makes no non-virtual cross product, which is `lx_rtwa`.
- Translations whose level-2 products are only regular or virtual.

Proofs that cite `i_ct_l2v`:

- 615 of the 1154 round `g24g` sub-case proofs;
- 242 of the 316 round `g24x` proofs;
- 40 of the 57 round `g24y` proofs;
- the proof of `q_ct_yv`.

The ledger kept `c_ct_l2v` open, so no false claim of proof was made. But the sentence "the general route avoids
it" was wrong.

**Round `g27` fixes this** (`gen_ext27.py`, `gen_ext27b.py`, `ycase.variants_g`):

- `ct_l2g` replaces `ct_l2v`. It allows `C = x_V`, `C = R*S` with `R*S` a level-1 decode (the cross case), or
  `C*TA = TB`. It follows from `ct_l2v`, so its validation carries over, and it holds by construction of the general
  step.
- The translations get a cross variant.
- `i_ct_l2v` is excluded from every proof.
- New proof of `fun` without the `lm_uinj` family (`c_fun__cb`): level-2 arguments are births (case `cb_w_old`), and
  births are injective. Together with `c_inj`, two level-2 arguments for `Z1` and `Z2` force `Z1 = Z2`.

Ledger on the `g27` base as of 07:10: **96 obligations, 70 proved, 26 open, all of them members (step lemmas).**
Proved preservation proofs on this base include:

- `st_I` (`lm_M7V0`, `lm_M7X0`);
- `st_S1` (`lm_uyyV0`, `lm_uyyX0`: `U*Z` is a birth for a level-2 argument `U` of `Z`, and `wf`);
- `st_C1` and `dchar2` (premises repaired);
- `ct_l2g`, `ct_yv` and `fun` (`c_fun__cb`).

Open: 6 core members (`lx_rtwb`, `lx_upb`, `lm_YRt`, `lm_R2`, `lm_Fb`, `lm_sameq`; some typed sub-cases each) and 20
candidate members, which are machine-tested only. 12,453 typed sub-cases are open; the cross-aware translations
(`gen_ext27.py t`) and the `lm_M3` cross family (8,160) are queued.

### Update 08:30 (2026-12-02): two new creation-time invariants, a ledger fix, and why the rest resists

Ledger (`gledger27.py`, fixed): **102 obligations, 75 proved, 27 open: 26 members and `c_st_W2`. 5,032 typed sub-cases
are open** (07:10: 12,453).

- **`ct_noage2`**: no `X*S = P`, `X*P = F` with `S`, `P`, `F` all created before `X`.
  - Both products would be level-2 products of X's own step, with `P` both a level-2 value and a level-2 argument.
    `lm_M7`, `lm_M7V0` and `lm_M7X0` forbid that.
  - Preservation is proved from `lm_M7V0`/`lm_M7X0`. It held on 7,457 GA states (522,277 checks).
  - It proved all 2,807 open sub-cases whose youngest element is such a "decoder" (round g27n).
- **`ct_noage_rl`**: no `Z*X = V`, `X*Z = P` with `Z`, `V`, `P` all created before `X`.
  - Here `Z` would be in Y and also a level-2 argument at X's step, which the same members forbid.
  - Preservation is proved. It proved all 582 open sub-cases containing the pattern for their youngest element (g27r).
- **Soundness fix in the ledger.** An x-problem proves only the strict sub-case, so a translation credit now also
  needs the equality remainder `e_<name>`. No credit had been given before the fix.
- **Ledger fix.** Round names with a digit after the letters (`g27h2`) were not stripped from stored-proof names.
  `c_hist_lm_M7X0` and `c_hist_lm_cs3X0` are proved.
- **Negative results.**
  - The t-problems that every translation proof needs: 0 of 99 proved at 30 s.
  - Static creation-time forms of all 30 members (`gen_ext27s.py`): all 68 are proved invariants, but 0 of 50
    sampled sub-cases were proved on that base.
  - The 300 s calibration (g27L): 0 of 6 so far.
- **Why the rest resists.** In a remaining sub-case with youngest element t, the products involving t were made at
  t's step from t's pending pair (A_t, B_t). But the configuration is also about the current pair (a, b), which was a
  different, still undefined pair at t's step. Step histories (and their static forms) speak only about the pair being
  processed, so they do not apply. The two invariants above worked because their patterns involve t's step alone.
- **Checked on GA states** (`night_tools_20261202/`: `binjcheck.py`, `binj2check.py`, `ainjcheck.py`; `pateval.py`):
  - Every product (39.2M) is defined during the step of the youngest of its three elements. This confirms the `pT`
    reading.
  - FALSE: "a birth pair's left factor has one older preimage" (86,003 violations) and "z*x_z != a for z in Y"
    (`lm_Fa`, 2,428 violations in 2.79M steps).
  - Held: **`ct_binj2`** (for a birth A*B = T, two distinct preimages Y1, Y2 of B under A, older than T, share no
    Rt+ element other than B: 0 violations in 128,341 pairs) and **`ct_ainj`** (for an element T, the elements Y with
    T in Rt+(Y) after T's step share no F-value below T: 0 in 18,395). Both are under validation at scale on the VMs.
  - Round g27q2 (`gen_ext27q.py`) adds `ct_binj2`. Its preservation is proved from three new members `lm_binj2*`
    (24 typed sub-cases, running).
  - On the youngest-b sub-cases it has proved 0 so far (`lm_M3*`, `lm_R2`, `lm_YRt`). In those the obstacle is the
    special current pair `(a, b) = (B_b, A_b*B_b)`, which `ct_binj2` excludes by design. The virtual forms are always
    in that case, because `c*a = b` with b youngest makes b born from `(c, a)`.

### Update 09:45 (2026-12-02): ledger 77/103, 4,959 open sub-cases; what the new tools do and do not do

- **Ledger (09:40, two-pass rule):** 103 obligations, 77 proved, 26 open (25 members and `c_st_W2`), 4,959 open
  typed sub-cases. New since 08:00:
  - `c_ct_noage_x` proved (round g27x2c). `ct_noage_x` says: no `Z*X = V`, `X*V = P` with `Z`, `V`, `P` older than
    `X`; its preservation comes from `lm_M2*`. Its 56 target sub-cases are all proved (round g27x2).
  - **`lm_Fb` proved** (all 21 sub-cases). The last three were found by z3 and re-proved by Vampire on z3's
    unsat core.
  - The two-pass rule: a proof may cite `i_cts_L` only if `L` is already in the closure. One proof would otherwise
    have pulled the open member `lm_bFU` (29 open sub-cases) into the ledger to save one sub-case.
- **Static creation-time members `i_cts_L`** (`gen_ext27cs.py`, `gen_ext27cx.py`). These are member `L` at every
  earlier time, for every pair left undefined at that time.
  - Sound: the member proofs use only `s_new` and `s_undef` about the pair, so they generalize over it, and `ct` is
    restricted to old elements. Preservation is meta-level (see NOTEBOOK 09:35). In the ledger, `i_cts_L` depends on
    `M:L`.
  - **In practice they are almost never used**: 1 of the 18 g27cs proofs and none of the first g27cx proofs cite
    one. The two-pair diagnosis stands, but this form of the induction hypothesis does not supply what the provers
    need.
- **z3 as premise finder** (`tptp2z3.py` locally, `tptp2smt.py` plus `z3one.sh` on the VMs). It decided `lm_Fb`, but
  proved only 2 of 307 in a broader sweep at 10 s.
- **Strategy effect.** Vampire's casc mode chooses its schedule from problem features, so some easy sub-cases are
  missed depending on the base. Example: y_lm_M3X01__76a needs 4 axioms and is proved in 0.02 s by the right
  strategy.
  - Of 5,905 sub-case proofs, 4 strategies found 5,682 (`~/night/winning_strats.txt` on VM1).
  - `portfolio.sh` (9 fixed strategies, 3 s each) is being tested.
  - The lm_M3X01 sub-cases with youngest `a` are a family that one strategy (`lrs+10_2:3...ss=on:sgt=4`) settles.
- **Negative this morning:**
  - Strict cores: 17 of 186 proved, so the equality branches are not the main obstacle.
  - E prover: the VMs' E is a DEBUG build that aborts on these problems.
  - z3 sweep: 0.7 %.
- **lm_M3 cannot be avoided.** It (with `lm_ub`) is exactly "a level-2 product `w*u` is never code-shaped". If it
  were, the law would force `S*Y2 = Z` in the limit, while GA would make `S*Y2` a fresh element. So the family must
  be proved, not routed around.

## Status

The status of every obligation is in the E9663 extension-lemma entries at the end of `lab/NOTEBOOK.md`.
