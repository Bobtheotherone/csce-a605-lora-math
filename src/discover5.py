"""Phase 5 proposers (PROPOSERS ONLY: every proposal is accepted or rejected by protected.phase5.accept5).

A proposal for a target law L (x = T) is one extra equation H ("hint"); the engine completes {L, H}.
    propose5(spec, laws, k) -> {law_key: [hint_law, ...]}   (k distinct canonical hints per law, possibly fewer)
Spec types
  enum    S1: the frozen enumeration order of small equations (order ascending, then class key), first k
  random  S0: uniform random equations (total order 1..4, at most 4 variables), seeded by law key
  llm     L0/L2: Qwen3-4B (+ optional LoRA "adapter"), raw-text prompt p5v1, token mask (tokens whose text uses only
          the DSL alphabet " xyzw*()=", or a line end without foreign characters), shared-prefill sampler of the
          pure-PyTorch runtime src/qwen5.py; up to over*k samples, first k distinct parsed hints kept (no checker)
  tiny    L1: from-scratch character-level transformer (src/tiny5.py) trained only on certified artifacts
Prompt templates are versioned; a version used in a calibration or confirmation run is never edited.
"""
from __future__ import annotations

import hashlib
import random

from protected.phase5.terms5 import parse_law, show_law, class_key, ParseError
from protected.phase5.enum5 import equations, collapsing

ALPHABET = set(" xyzw*()=")


def prompt5(law_text: str, version: str = "p5v1", shots=()) -> str:
    assert version == "p5v1", version
    head = ("Magmas: sets with one binary operation * and no other axioms.\n"
            "A hint for a law L is one extra law H such that L and H together still have a model with more than one "
            "element and are simple enough to be completed into a convergent rewriting system.\n")
    ex = "".join(f"Law: {a}\nHint: {b}\n" for a, b in shots)
    return head + ex + f"Law: {law_text}\nHint:"


def parse_hint(raw: str):
    line = (raw or "").strip().split("\n")[0].strip().rstrip(".;,")
    try:
        h = parse_law(line)
    except (ParseError, StopIteration, IndexError, RecursionError):
        return None
    if h[0] == h[1] or collapsing(h):
        return None
    return h


def _distinct(hints, k):
    seen, out = set(), []
    for h in hints:
        if h is None:
            continue
        key = class_key(h)
        if key not in seen:
            seen.add(key)
            out.append(h)
        if len(out) >= k:
            break
    return out


_ENUM = {}


def _enum(spec, laws, k):
    mo = int(spec.get("max_order", 4))
    if mo not in _ENUM:
        _ENUM[mo] = [h for _, h in equations(mo, int(spec.get("max_vars", 3)))]
    return {key: _ENUM[mo][:k] for key in laws}


def _rand_term(rng, n, nv):
    if n == 0:
        return rng.randrange(nv)
    a = rng.randrange(n)
    return (_rand_term(rng, a, nv), _rand_term(rng, n - 1 - a, nv))


def _random(spec, laws, k):
    from protected.phase5.terms5 import canon
    out = {}
    for key in laws:
        rng = random.Random(int(hashlib.sha256((spec.get("salt", "S0") + key).encode()).hexdigest()[:12], 16))
        hs = []
        tries = 0
        while len(hs) < k and tries < 50 * k:
            tries += 1
            tot = rng.randint(1, int(spec.get("max_order", 4)))
            a = rng.randint(0, tot)
            nv = rng.randint(1, 4)
            h = canon(_rand_term(rng, a, nv), _rand_term(rng, tot - a, nv))
            if h[0] != h[1] and not collapsing(h):
                hs.append(h)
        out[key] = _distinct(hs, k)
    return out


def _llm(spec, laws, k):
    """Pure-PyTorch Qwen3 runtime (src/qwen5.py; transformers is blocked on this machine since 02:25)."""
    from src import qwen5
    m = qwen5.load(spec.get("model", "Qwen3-4B"), spec.get("adapter"))
    over = int(spec.get("oversample", 2))
    shots = [tuple(x) for x in spec.get("shots", [])]
    keys = list(laws)
    prompts = [prompt5(show_law(laws[key]), spec.get("prompt_version", "p5v1"), shots) for key in keys]
    texts = qwen5.generate(m, prompts, k * over, T=float(spec.get("temperature", 0.9)),
                           top_p=float(spec.get("top_p", 0.95)), max_new=int(spec.get("max_new_tokens", 48)),
                           seed=int(spec.get("seed", 0)),
                           alphabet=ALPHABET if spec.get("grammar_mask", True) else None,
                           budget=int(spec.get("token_budget", 40_000)))
    return {key: _distinct([parse_hint(t) for t in outs], k) for key, outs in zip(keys, texts)}, \
        {key: sum(parse_hint(t) is not None for t in outs) / max(1, len(outs)) for key, outs in zip(keys, texts)}


def _propose(spec, laws, k):
    t = spec["type"]
    if t == "enum":
        return _enum(spec, laws, k), {}
    if t == "random":
        return _random(spec, laws, k), {}
    if t == "llm":
        return _llm(spec, laws, k)
    if t == "tiny":
        from src import tiny5
        return tiny5.propose(spec, laws, k)
    if t == "none":
        return {key: [] for key in laws}, {}
    raise ValueError(t)


def propose5(spec: dict, laws: dict, k: int):
    """laws: {key: law}.  Returns ({key: [hint,...]}, {key: parse_rate}).  A hint equivalent to the target law itself
    (class key) is dropped for every arm (it is a consequence: it cannot change the theory)."""
    props, rates = _propose(spec, laws, k)
    out = {}
    for key, hs in props.items():
        lk = class_key(laws[key])
        out[key] = [h for h in hs if class_key(h) != lk]
    return out, rates
