# Phase 8: the LoRA mathematics behind the lemma loop (night of 2026-11-16/17)

Sources read tonight: the lab's digest of the paper (T12.3, T12.4, D12.1, D12.8, T11.7, T9.3), and Yuksekgonul et al.,
"Learning to Discover at Test Time" (arXiv 2601.16175; sections 2 and 3 read in full in the HTML version; PDF in
`research/papers/`). Statements marked [paper] are the paper's; [here] are my derivations for this setting and are
not machine-checked; [measured] cites a stored file.

## 1. Setting

A law L. The adapter is a distribution q_theta(w | L, K) over equations w, given the lemmas K already proved from L
(the `Derived:` lines of the prompt). A prover decides, within a budget b, whether L and K prove w (prove, then use).
A chain is K_0 = {} < K_1 < ... with K_{j+1} = K_j + {w}; the search succeeds when L and K_j prove x = y within B.
For a state K, call U(K) the set of *useful* next lemmas: provable within b and bringing x = y closer.

## 2. Mass and effort at one state (T12.3) [paper]

If the valid set V has mass q(V), the rank of the first valid proposal in the adapter's ordering is at most
floor(1 / max_{v in V} q(v)), and E ln rank <= E l_CE. With i.i.d. sampling the number of samples to the first hit is
geometric with mean 1 / q(V). So the cross-entropy on valid items is an upper bound on log search effort.

## 3. Chains: effort is additive, and one step dominates [here]

Without feedback (all lemmas of a proof must appear among the samples of the bare prompt) the effort is at least
1 / min_j q(w_j | L, {}). With verification and re-prompting after each proved lemma,

    E[samples] = sum_j 1 / q(U(K_j) | L, K_j),

additive in the depth instead of multiplicative. The sum is dominated by the state with the smallest useful mass, the
bottleneck. This is the formula behind two local measurements: lemmas of a stored proof given for free cut the
prover's effort sharply (22 of 39 slowest proofs against 2: `runs8/night/leverage/lev_hints9_b1.json`), while one
lemma at a time rarely pays (the literature survey's cut probes, `research/PHASE8_LIT_METHODS.md` section 1).

Consequence for training. The base adapter minimises the average of -log q(w_{j+1} | L, K_j) over training laws and
over all steps of their proofs. Effort is governed by the worst step of the law at hand, not by the average. Two
changes follow: (a) weight training rows by the measured utility of the lemma (Rawson et al., arXiv 2303.05854; the
prover's effort with and without it), and (b) adapt the adapter to the single law at test time.

## 4. Test-time training on one law [paper: TTT-Discover; adaptation here]

TTT-Discover trains the policy on its own attempts at the one test problem, with two design choices:
- the entropic objective J_beta(theta) = E_s log E_{a ~ pi_theta} exp(beta R(s, a)), whose gradient is the
  log-likelihood gradient weighted by w(a) = exp(beta R) / E exp(beta R); as beta grows it tends to the maximum,
  which is what a discovery needs (one success, not a good average); a KL penalty to the initial policy keeps
  exploration; beta is set per state by a KL constraint;
- state reuse by a PUCT rule whose value is the MAXIMUM reward among a state's children.
Their implementation: LoRA rank 32, 50 steps, 512 rollouts per step in 8 groups of 64 with a shared state, one
gradient step per batch, and a Best-of-N baseline with the same number of samples.

Mapping (p8/loop8.py). State = (L, the proved lemmas shown). Action = one candidate lemma. Reward = 0 if the prover
does not prove it from L within v seconds; otherwise a value in (0, 1] that grows with the length of the refutation
(a deterministic measure of distance from the law). Only PROVED lemmas enter the update, with weights
exp(beta R) (INVARIANTS A3 and David's I7: uncertified model outputs are never training targets, so the negative
part of the advantage is dropped: it is reward-weighted likelihood on certified artifacts). Half of every update
batch is replay from the base training rows, the stand-in for the KL-to-initial term. State reuse is the choice of
`Derived:` lines: none, the latest, random, the deepest proved lemmas.

Why this is the LoRA-specific step [here]. Let p_t be the adapter's mass on U at the bottleneck state in round t,
with k samples per round. Without learning, the expected number of rounds is 1 / (1 - (1 - p_0)^k), about 1/(k p_0)
when k p_0 is small. If the update multiplies the mass by (1 + g) per round while it is small, the expected number of
rounds is about log(1 / (k p_0)) / log(1 + g): logarithmic instead of linear in 1/p_0. T9.3 (break-even) is then the
statement that the updates pay for themselves once their cost is below the samples they save. The honest caveat:
the reward comes only from lemmas that were proved, so p_t at the bottleneck grows only through generalisation from
shallower proved lemmas of the same law. Whether that happens is the experiment; the loop logs the proxy
p-hat_t = new proved lemmas / samples and the share of deep ones per round, for the trained and the frozen adapter.

## 5. Sensitivity to the law (T12.4) [paper] and what we measured

PairAcc <= 1/2 + Sens/2 and BothCorrect <= Sens: a proposer that does not change its output when the axioms change
cannot be right on both members of a pair with disjoint valid sets. Lemmas borrowed from other laws (retrieval) are
insensitive by construction. [measured, benchmark `known`, one round, Vampire 0.3 s per candidate] candidates proved
for the law they were proposed for: retrieval 5 of 115 laws, random equations 2, the adapter 55 (first engine) and
81 (second run); `runs8/arms/{Sretrs,Srand,L1s,L1t}_known_s0/states.json`. So the adapter's proposals are specific to
the law, which is the property a trivial-law lemma proposer needs (for a trivial law every equation is a consequence,
so "true" is not the filter; "provable now" is).

## 6. Parametrisation notes for fast adaptation

- Delta W = (alpha / r) B A on the seven linear maps of every layer, r = 32, alpha = 64 (src/qwen5.py).
- LoRA+ (Hayou et al., arXiv 2402.12354): a larger learning rate for B than for A speeds up low-rank adaptation; it
  matters most when the number of update steps is small, as in a test-time loop. To be tested as lr_B = 16 lr_A.
- rsLoRA (Kalajdzievski, arXiv 2312.03732): scale alpha / sqrt(r) keeps the update size stable when r grows; only
  relevant if the rank is raised.
- Retention: the paper's exact tool is the activation-null-space adapter (T11.7: A U = 0 on old activations). The
  loop uses replay instead; if the adapter forgets (held-out loss on `step_rows_dev.json` rising), the null-space
  projection of phase 7 (`src/ret7c.py`) is the principled replacement.
