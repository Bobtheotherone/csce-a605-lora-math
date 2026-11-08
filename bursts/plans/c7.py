H_RL = ("RL with kernel reward at (almost) equal verifier budget: k = 16 sampled survivors per task (~ the 10-11 "
        "survivors' labels ell_V uses) — if the gap to ell_V (163 steps: 0.596) closes, the k = 4 failure was a "
        "sample-budget effect, not a property of learning from verdicts.")
H_CF = ("Counterfactual objective ell_cf (D12.8; T12.4): half of each batch are disjoint-certified-set pairs "
        "(same P, Q, other axiom); penalising mass on the partner's certified set raises Sens and PairAcc on fold-B "
        "pairs over C1 at equal steps (C1 at 363 steps: Sens 0.64, PairAcc 0.56 on 42 pairs).")
SPECS = [
    {"id": "B040", "family": "R:rl-verifier", "hypothesis": H_RL + " Segment 1.",
     "train": {"loss": "reinforce", "rl_k": 16, "steps": 79, "time_cap_s": 45}},
    {"id": "B041", "family": "R:rl-verifier", "parent": "B040", "hypothesis": H_RL + " Segment 2.",
     "train": {"loss": "reinforce", "rl_k": 16, "steps": 84, "time_cap_s": 45}},
    {"id": "B042", "family": "R:cf-contrastive", "hypothesis": H_CF + " Segment 1.",
     "train": {"cf_weight": 1.0, "steps": 79, "time_cap_s": 45}},
    {"id": "B043", "family": "R:cf-contrastive", "parent": "B042", "hypothesis": H_CF + " Segment 2.",
     "train": {"cf_weight": 1.0, "steps": 84, "time_cap_s": 45}},
]
