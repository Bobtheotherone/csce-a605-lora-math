# The user's request of 2026-11-22: the LoRA's objective and its 16 specs

Saved unchanged. Received at the start of the session whose first clock read was 2026-11-22 02:42:34.
The answer is `research/PHASE8_COVERAGE_OBJECTIVE.md`; the proofs are in `proofs/phase8/CoverageObjective.lean`.

---

Act as a Harvard LoRA mathematics professor at a chalkboard. Independently, without internet, citations, prose, or appeals to known results. Present mathematical derivations directly as explicit, verifiable chalkboard equations, including intermediate identities and proofs. Invent transformations, derive identities, examine unsuccessful approaches through mathematical counterexamples, and provide comprehensive mathematical justifications. Never substitute numerical evidence for proof or fabricate equalities. Seek a rigorous elementary evaluation; if a method fails, establish why and investigate alternative methods.

An equation about how LoRA works mechanically, such as its low-rank update rule, won't produce discoveries by itself. The lab's results show where the real limit is:
- The symbolic search already finds almost every valid model the LoRA finds.
- The LoRA's one measured strength, ranking model choices, is mostly matched by a simple logistic regression.
- The phase-7 LoRA collapsed to about 4 distinct programs per law.
- Run 7q's LoRA only copied the fixed proposal templates it was trained on.

So the equation should be the LoRA's objective: the quantity training increases and sampling follows. It should come with a theorem about what that quantity buys. Here are the specs it must meet, with the evidence behind each.

1. Only certified outcomes. Every term comes from exact checkers (clause checker, completion, Lean), never from the model's own opinion (rule A3).
2. Hitting the set of valid answers, not copying one. It rewards probability mass on all valid objects for a law, not on one example. E1 proved that copying one example adds a pointless penalty for guessing which valid answer the search happened to find first.
3. Serendipity defined exactly, with trivial cases removed. The reward counts open entries an object settles beyond its home law. It excludes what follows automatically: substitution instances, duals, short equational consequences, and anything already on the public record. D3 showed why this matters: 1,678 apparent cross-hits turned out to be substitution instances of the home law.
4. A novelty term that can be checked. It pays extra for objects outside what the symbolic generators can produce, such as models of laws where every mask provably fails (C2's certificates). Without this, the best result is "found what the masks find, faster."
5. A cost bound. A theorem must turn the objective into checker work, like the lab's existing bound that the first valid answer arrives by rank 1 + (1 − q(V))/max q, kernel-checked in Lean as EffortSharp.lean. Here q(V) is the probability the LoRA puts on valid answers, and max q is its highest probability on any one of them. Better scores must mean fewer checks per discovery.
6. Something a simple model can't do. We need a family of laws where any per-node or nearest-neighbour ranker provably fails and the LoRA's objective succeeds; for example, transfer across laws or composition of pieces. E1's result makes this the critical spec. Without it, logistic regression gets the credit.
7. Built-in diversity. An entropy or coverage term, or a bound on distinct certified objects per unit of compute, to prevent collapse onto a few programs.
8. An output space that can reach beyond the templates. The LoRA's output format has to be able to express multi-clause programs, term models and new shapes. If the format only spans masks, no objective can produce novelty.
9. The full cost ledger. Its predicted gain must stay positive after charging GPU time, training and data certification (rule I6, about 970 core-seconds per law at run-10 settings).
10. The registered credit test. It must predict an effect above E2's bar: at least 31 laws out of 253 that the LoRA settles and no control settles at matched budget. The controls are symbolic search at the same budget and at 10× the budget, retrieval, the untrained model and the logistic regression.
11. Aim where symbolic search fails. It must target the laws where the symbolic search runs out of budget (about 1,437 hard-tier laws hit the time cap), the ALPS-OPEN laws, or problems beyond the templates. Ranking gains on laws symbolic search already solves count for nothing.
12. Learnable from the data we have. It must train on hundreds to about a thousand certified rows, within short box runs on the 27B model. Any loop that adds its own new results back as training data must pass E2's contamination check.
13. The firewall, held-out laws and frozen settings. No target-specific information; developed on development laws and tuned on held-out ones before touching targets.
14. A falsifiable prediction, written before the run. It must state what result would refute it.
15. Proved, ideally in Lean. The math-first directive applies: the equation's key property is a theorem, not a hope.
16. It stays inside David's system. The LoRA proposes, the exact checkers accept, results go to the Level-3 ledger, and David's training script is left unchanged.

maximise E over proposals p ~ q_θ( · | L ) of [ Σ over open entries e of 1[ M_p ⊨ e and e ∉ Cl(home law ∪ public record) ] · novelty(p) ] / cost(p) subject to entropy(q_θ) ≥ H₀

- M_p is the model defined by proposal p.
- Cl(…) is everything that follows trivially from the home law or the public record.
- novelty(p) is the novelty certificate from spec 4.
- cost(p) is p's total charged cost under the ledger in spec 9.
- H₀ is a fixed minimum entropy, which keeps proposals diverse.

The breakthrough would be proving specs 5 and 6 for an objective of this shape.
