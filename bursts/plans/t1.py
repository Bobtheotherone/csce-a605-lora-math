SPECS = [
    {"id": "B029", "track": "T", "family": "T:scale", "train": None, "model": "Qwen3-1.7B", "adapter": None,
     "eval": {"sets": ["T"]},
     "hypothesis": "Scale: zero-shot Qwen3-1.7B + T6.4 transfers better to WORD8 than zero-shot 0.6B "
                   "(0.6B zero-shot + T6.4 is P0-level); if its zero-shot prior is already informative, LoRA on "
                   "1.7B is the route to better transfer (T incumbent C1: 1.119 on t-search)."},
]
