H = ("Paper D12.8 RL objective (NEW in the lab): REINFORCE with kernel reward on k = 4 sampled hypotheses per task "
     "(T6.4 survivors only; leave-one-out baseline) learns a proposer without ever seeing the full certified set "
     "V; at equal steps it approaches the supervised ell_V recipe C1 (hybrid seg1 0.743, seg2 0.596, seg3 0.502, "
     "seg4 0.468) — learning from verifier verdicts alone, AlphaProof-style.")
T = {"loss": "reinforce", "rl_k": 4, "time_cap_s": 40}
SPECS = [
    {"id": "B034", "family": "R:rl-verifier", "hypothesis": H + " Segment 1.", "train": {**T, "steps": 79}},
    {"id": "B035", "family": "R:rl-verifier", "parent": "B034", "hypothesis": H + " Segment 2.", "train": {**T, "steps": 84}},
]
