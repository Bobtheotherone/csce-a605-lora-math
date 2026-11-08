H = ("Monte-Carlo symmetrisation over option orders (paper T12.5: the symmetrised policy is permutation-invariant) "
     "removes position bias of the C1 proposer at inference; averaging log q over k orders lowers MLR on R:B "
     "(C1 single-order 0.468).")
SPECS = [
    {"id": "B013", "family": "R:prompt-aug", "train": None, "adapter": "runs/B006/adapter",
     "prompt": {"sym_k": 3}, "hypothesis": H + " k = 3, eval-only on the C1 fold-A adapter."},
]
