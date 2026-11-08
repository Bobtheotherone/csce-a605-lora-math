H = ("Paraconsistent fine-tuning (paper Sec. 5, T5.2): a LoRA trained on Belnap-Dunn items of depth <= 2 learns "
     "the four-valued semantics compositionally: F:B error falls far below zero-shot (Z0) including depth 3-4 "
     "items never trained on, and explosion probes are answered 'no' (P, not P does not entail Q).")
T = {"data": "F", "fold": "A", "batch": 16, "lr": 2e-4, "fde_max_depth": 2, "time_cap_s": 38}
E = {"sets": ["F:B"], "n": {"F:B": 2000}}
SPECS = [
    {"id": "F001", "track": "F", "family": "F:fde-sft", "hypothesis": H + " Segment 1.",
     "train": {**T, "steps": 80}, "eval": E},
    {"id": "F002", "track": "F", "family": "F:fde-sft", "parent": "F001", "hypothesis": H + " Segment 2.",
     "train": {**T, "steps": 80}, "eval": E},
]
