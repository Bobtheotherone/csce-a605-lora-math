"""Phase-3 candidate-side discovery systems.  PROPOSERS ONLY: every proposal is certified by protected.phase3.

    propose(spec, public_tasks, k) -> [{"task_id", "slot", "kind", "text", "generator"}]

public_tasks are public views (id, class, cluster, P, Q, countermodel[, menu]); the menu is never used here.
Spec types
  none    no proposals (off-switch)
  random  C-rand: uniform random G3 laws outside POOL3 from a (kind, size) histogram (default: the frozen p3 histogram)
  brute   C-brute: G3 \\ POOL3 in canonical size order (total operations ascending; EQ before IMP; string order), one
          stream per class, dealt to that class's work tasks in task order (k slots each); not task-driven
  stat    C-stat: statistical recombination of the frozen training corpus by frequency (equation sides, antecedents
          and consequents resampled from their empirical distributions; variables renamed by the canonical form)
  llm     an LLM: base model + optional single LoRA ("adapter") or routed adapter bank ("bank": D11.1, top-2 routing
          on base-model prompt features); prompt kinds share the k slots; parse-and-repair of the raw text
  dual    transport by the opposite-operation morphism (T7.4): the duals of a base system's proposals
  mix     sub-systems sharing the k slots of each task: spec["parts"] = [{"spec": {...}, "slots": n}, ...]
  byclass (phase 4) a sub-system per task class (the public "class" field): spec["by_class"] = {"LOOP": {...},
          "default": {...}}; classes without an entry use "default" (or no proposals)
  llm "precision": "fp16acc" (phase 4) loads fp16 weights and enables fp16 GEMM accumulation; default bf16
Prompt templates are versioned (prompt_version); a version used in any gate or confirmation is never edited.
"""
from __future__ import annotations

import functools
import json
import random
import re
from pathlib import Path

import numpy as np

from protected.phase3 import laws3 as L
from protected.phase3.algebra3 import DESCRIPTION, TRAIN3
from protected.phase3.tasks3 import corpus, pool_keys

LAB = Path(__file__).resolve().parents[1]
NAME = {"SG": "semigroup", "CSG": "commutative semigroup", "MON": "monoid", "BAND": "band", "QG": "quasigroup",
        "LOOP": "loop", "QND": "quandle", "AFF": "affine magma"}
DEFAULT_HIST = {"EQ:4": 2, "EQ:5": 2, "EQ:6": 2, "IMP:3": 2, "IMP:4": 2, "IMP:5": 1, "IMP:6": 1}


# ------------------------------------------------------------------ prompts (versioned)
def table_text(tab) -> str:
    return "\n".join(f"{i}: " + " ".join(str(v) for v in row) for i, row in enumerate(tab))


def prompt(task: dict, kind: str, version: str = "p3v1") -> str:
    """p3v1: kinds observe / imply.  p4v1 (phase 4): the same two texts unchanged plus kind "lemma" (a generic request
    for a law that helps to derive many other laws of the class; no law family is suggested)."""
    assert version in ("p3v1", "p4v1"), version
    c = task["class"]
    if kind == "lemma":
        assert version == "p4v1", "kind lemma needs prompt_version p4v1"
        cm = task["countermodel"]["table"]
        head = (f"Structures: {DESCRIPTION[c]}.\n"
                f"Repair task: the goal Q: {task['Q']} does not follow from the premise P: {task['P'] or 'none'}.\n"
                f"Countermodel (row x lists x*y for y = 0..{len(cm) - 1}):\n{table_text(cm)}\n")
        return head + (f"Lemma: one law in the variables x, y, z, w (an identity s = t or an implication s = t -> u = v) "
                       f"that holds in every {NAME[c]} and would help to derive many other laws about {NAME[c]}s, with "
                       f"at least three occurrences of *.\nLaw:")
    cm = task["countermodel"]["table"]
    head = (f"Structures: {DESCRIPTION[c]}.\n"
            f"Repair task: the goal Q: {task['Q']} does not follow from the premise P: {task['P'] or 'none'}.\n"
            f"Countermodel (row x lists x*y for y = 0..{len(cm) - 1}):\n{table_text(cm)}\n")
    if kind == "observe":
        ask = (f"Observation: one law in the variables x, y, z, w (an identity s = t or an implication "
               f"s = t -> u = v) that holds in every {NAME[c]}, with at least four occurrences of *.\nLaw:")
    elif kind == "imply":
        ask = f"One implication H -> Q (H an identity) that holds in every {NAME[c]}, so that H forces the goal.\nLaw:"
    else:
        raise ValueError(kind)
    return head + ask


# ------------------------------------------------------------------ parse-and-repair (candidate side)
_SUBS = [("→", "->"), ("⇒", "->"), ("=>", "->"), ("·", "*"), ("∘", "*"), ("×", "*"), ("⋅", "*"), ("∗", "*"),
         ("−", "-"), ("≡", "="), ("==", "=")]


def repair_text(raw: str):
    """first line of a model output -> canonical law text, or None (the slot is still spent)."""
    line = (raw or "").strip().split("\n")[0].strip()
    line = re.sub(r"^(law|answer|observation|implication)\s*[:\-]\s*", "", line, flags=re.I)
    line = line.strip().strip("`'\"").rstrip(".;,").strip()
    for a, b in _SUBS:
        line = line.replace(a, b)
    law = L.parse_canonical(line)
    if law is None:
        letters = []
        for ch in re.findall(r"(?<![A-Za-z])[a-z](?![A-Za-z])", line):
            if ch not in letters:
                letters.append(ch)
        if 0 < len(letters) <= 4 and any(ch not in "xyzw" for ch in letters):
            mp = {ch: "xyzw"[i] for i, ch in enumerate(letters)}
            law = L.parse_canonical(re.sub(r"(?<![A-Za-z])[a-z](?![A-Za-z])", lambda m: mp[m.group(0)], line))
    return None if law is None else L.show(law)


# ------------------------------------------------------------------ symbolic systems and controls
def _hist_draws(rng, hist, n):
    keys = list(hist)
    w = np.array([hist[k] for k in keys], float)
    return [keys[i] for i in rng.choice(len(keys), size=n, p=w / w.sum())]


def _random(spec, tasks, k):
    rng = np.random.default_rng(spec.get("seed", 0))
    prng = random.Random(spec.get("seed", 0))
    hist = spec.get("hist") or DEFAULT_HIST
    pk = pool_keys()
    out = []
    for t in tasks:
        for slot, ks in enumerate(_hist_draws(rng, hist, k)):
            kind, size = ks.split(":")
            for _ in range(50):
                law = L.random_law(prng, kind, int(size))
                if law is not None and L.show(law) not in pk:
                    break
            out.append({"task_id": t["id"], "slot": slot, "kind": "random", "text": L.show(law) if law else "",
                        "generator": f"random:{ks}"})
    return out


_BRUTE_CACHE = []


def _brute_raw():
    """canonical G3 laws outside POOL3, lazily: total operations ascending, EQ before IMP at each size, raw
    enumeration order inside (first occurrence of each canonical form)."""
    pk = pool_keys()
    seen = set()
    for tot in range(1, L.MAX_LAW_OPS + 1):
        for kind in ("EQ", "IMP"):
            if kind == "EQ":
                gen = (("EQ", e) for e in L.equations_with_ops(tot))
            else:
                gen = (("IMP", e1, e2) for a in range(0, tot + 1)
                       for e1 in L.equations_with_ops(a) for e2 in L.equations_with_ops(tot - a))
            for raw in gen:
                c = L.canonical(raw)
                if c is None:
                    continue
                s = L.show(c)
                if s in seen or s in pk:
                    continue
                seen.add(s)
                yield s


_BRUTE_GEN = []


def brute_stream():
    """replayable stream (cached prefix shared by all class streams)."""
    if not _BRUTE_GEN:
        _BRUTE_GEN.append(_brute_raw())
    i = 0
    while True:
        while i >= len(_BRUTE_CACHE):
            _BRUTE_CACHE.append(next(_BRUTE_GEN[0]))
        yield _BRUTE_CACHE[i]
        i += 1


def _brute(spec, tasks, k):
    streams, out = {}, []
    for t in tasks:
        s = streams.setdefault(t["class"], brute_stream())
        for slot in range(k):
            out.append({"task_id": t["id"], "slot": slot, "kind": "brute", "text": next(s), "generator": "brute"})
    return out


@functools.lru_cache(maxsize=1)
def _stat_pools():
    laws = [l for c in TRAIN3 for l in corpus()[c]]
    sides, ante, cons, kinds = [], [], [], []
    for l in laws:
        kinds.append(l[0])
        if l[0] == "EQ":
            sides += list(l[1])
        else:
            ante.append(l[1])
            cons.append(l[2])
            sides += list(l[1]) + list(l[2])
    return sides, ante, cons, kinds


def _stat(spec, tasks, k):
    rng = random.Random(spec.get("seed", 0))
    sides, ante, cons, kinds = _stat_pools()
    pk = pool_keys()
    out = []
    for t in tasks:
        for slot in range(k):
            law = None
            for _ in range(200):
                if rng.choice(kinds) == "EQ" or not ante:
                    cand = ("EQ", (rng.choice(sides), rng.choice(sides)))
                else:
                    a = rng.choice(ante) if rng.random() < 0.5 else (rng.choice(sides), rng.choice(sides))
                    b = rng.choice(cons) if rng.random() < 0.5 else (rng.choice(sides), rng.choice(sides))
                    cand = ("IMP", a, b)
                law = L.canonical(_compact(cand))
                if law is not None and L.show(law) not in pk:
                    break
                law = None
            out.append({"task_id": t["id"], "slot": slot, "kind": "stat", "text": L.show(law) if law else "",
                        "generator": "stat"})
    return out


def _compact(law):
    """rename variables of a recombined law to 0.. by first occurrence (canonical() rejects > 4 variables)."""
    m = {}

    def walk(x):
        if x[0] == "v":
            m.setdefault(x[1], len(m))
            return ("v", m[x[1]])
        return ("*", walk(x[1]), walk(x[2]))
    return (law[0],) + tuple((walk(e[0]), walk(e[1])) for e in law[1:])


# ------------------------------------------------------------------ obstruction-guided implications (C14.1)
@functools.lru_cache(maxsize=1)
def _antecedent_prior() -> tuple:
    """POOL3 EQ laws ranked by how often they are R3 violators (imply the goal) on TRAINING tasks (free data)."""
    from collections import Counter

    from protected.phase3.tasks3 import implies_mask, load_train3
    cnt = Counter()
    for t in load_train3():
        imp = implies_mask(t)
        for j, k in enumerate(t["menu"]):
            if imp[j]:
                cnt[k] += 1
    return tuple(k for k, _ in cnt.most_common() if L.parse_canonical(k)[0] == "EQ")


def _obstr(spec, tasks, k):
    """for a work task (K, P, Q, countermodel): implications A -> Q (Q an identity) or A -> consequent(Q) (Q an
    implication) for antecedents A that FAIL at the countermodel (T6.4 survivors: the only candidates a refutation
    can matter for), in the order of the training-class prior; skip-k offset by spec['offset']."""
    prior = [L.parse_canonical(s) for s in _antecedent_prior()]
    off = int(spec.get("offset", 0))
    pk = pool_keys()
    out = []
    for t in tasks:
        Q = L.parse_canonical(t["Q"])
        tgt = Q[1] if Q[0] == "EQ" else Q[2]
        cm = np.array([t["countermodel"]["table"]], dtype=np.int64)
        laws = []
        for A in prior:
            if L.show(A) in (t["Q"], t["P"]) or L.evaluate(A, cm)[0][0]:
                continue
            law = L.canonical(("IMP", A[1], tgt))
            if law is not None and L.show(law) not in pk and L.show(law) not in laws:
                laws.append(L.show(law))
            if len(laws) >= off + k:
                break
        for slot, s in enumerate(laws[off:off + k]):
            out.append({"task_id": t["id"], "slot": slot, "kind": "obstr", "text": s, "generator": "obstr"})
    return out


# ------------------------------------------------------------------ transport (T7.4: opposite operation)
def dual_law(text: str):
    law = L.parse_canonical(text)
    if law is None:
        return None

    def op(t):
        return t if t[0] == "v" else ("*", op(t[2]), op(t[1]))
    d = L.canonical((law[0],) + tuple((op(e[0]), op(e[1])) for e in law[1:]))
    return None if d is None else L.show(d)


# ------------------------------------------------------------------ LLM systems
_MODEL_CACHE = {}


def _load_llm(spec):
    import torch
    from transformers import AutoModelForCausalLM, AutoTokenizer
    key = json.dumps({k: spec.get(k) for k in ("model", "adapter", "bank", "precision")}, sort_keys=True)
    # precision "fp16acc" (phase 4): fp16 weights + fp16 GEMM accumulation (fastest measured mode on this GeForce GPU,
    # whose fp32-accumulate tensor rate is halved); default bf16 (phases 1-3 specs unchanged).
    fp16acc = spec.get("precision") == "fp16acc"
    torch.backends.cuda.matmul.allow_fp16_accumulation = fp16acc
    if key in _MODEL_CACHE:
        return _MODEL_CACHE[key]
    _MODEL_CACHE.clear()
    torch.cuda.empty_cache()
    path = Path(r"C:\Users\dimen\mdtools\models") / spec["model"]
    tok = AutoTokenizer.from_pretrained(path)
    tok.padding_side = "left"
    model = AutoModelForCausalLM.from_pretrained(path, dtype=torch.float16 if fp16acc else torch.bfloat16).to("cuda")
    router = None
    if spec.get("adapter"):
        from peft import PeftModel
        model = PeftModel.from_pretrained(model, str(LAB / spec["adapter"])).merge_and_unload()
    elif spec.get("bank"):
        from peft import PeftModel
        bank = spec["bank"]
        names = sorted(bank["adapters"])
        model = PeftModel.from_pretrained(model, str(LAB / bank["adapters"][names[0]]), adapter_name=names[0])
        for n in names[1:]:
            model.load_adapter(str(LAB / bank["adapters"][n]), adapter_name=n)
        router = json.loads((LAB / bank["router"]).read_text())
    model.eval()
    _MODEL_CACHE[key] = (model, tok, router)
    return _MODEL_CACHE[key]


def prompt_features(model, tok, prompts, batch=32):
    """mean-pooled last-layer hidden states of the BASE model (adapters disabled), L2-normalised: router input."""
    import contextlib

    import torch
    feats = []
    ctx = model.disable_adapter() if hasattr(model, "disable_adapter") else contextlib.nullcontext()
    with torch.no_grad(), ctx:
        for i in range(0, len(prompts), batch):
            enc = tok(prompts[i:i + batch], return_tensors="pt", padding=True).to("cuda")
            h = model(**enc, output_hidden_states=True).hidden_states[-1].float()
            m = enc["attention_mask"].unsqueeze(-1).float()
            f = (h * m).sum(1) / m.sum(1)
            feats.append(torch.nn.functional.normalize(f, dim=-1).cpu().numpy())
    return np.concatenate(feats)


def route(router: dict, feats: np.ndarray, top: int = 2):
    """top-k adapters and renormalised softmax weights per prompt (rounded to 0.1 to group prompts)."""
    names = sorted(router["centroids"])
    C = np.array([router["centroids"][n] for n in names])
    logits = router["tau"] * feats @ C.T
    out = []
    for row in logits:
        idx = np.argsort(-row)[:top]
        w = np.exp(row[idx] - row[idx].max())
        w = w / w.sum()
        w = np.round(w, 1)
        w = w / w.sum()
        out.append(tuple((names[i], float(x)) for i, x in zip(idx, w) if x > 0))
    return out


_STOP_IDS = {}


def _stop_ids(model, tok):
    """token ids whose text contains a newline, plus the EOS ids (cached per tokenizer)."""
    import torch
    key = id(tok)
    if key not in _STOP_IDS:
        ids = [i for i in range(len(tok)) if "\n" in tok.decode([i])]
        eos = model.generation_config.eos_token_id
        ids += list(eos) if isinstance(eos, (list, tuple)) else [eos]
        _STOP_IDS[key] = torch.tensor(sorted(set(ids)), device="cuda")
    return _STOP_IDS[key]


def _generate_fast(model, tok, prompts, n, spec):
    """phase 4 (fp16acc specs): the same sampling distribution as HF generate with our arguments (measured 14:40: warpers
    = Temperature(T) then TopP(top_p), no top-k; float32 logits; first line only), but each prompt is prefilled ONCE and
    its KV cache shared by its n samples (HF's num_return_sequences re-prefills the prompt n times: ~15 seq/s on
    Qwen3-4B).  Sequences stop at a token containing a newline or at EOS; finished sequences emit padding."""
    import torch
    T = float(spec.get("temperature", 0.9))
    top_p = float(spec.get("top_p", 0.95))
    max_new = int(spec.get("max_new_tokens", 40))
    stop = _stop_ids(model, tok)
    pad = tok.pad_token_id
    bp = int(spec["batch_prompts"]) if "batch_prompts" in spec else max(1, int(spec.get("max_seqs_per_call", 128)) // max(1, n))
    # chunks of at most bp prompts and at most token_budget KV positions (n samples x (longest prompt + max_new)):
    # long prompts (AFF tables up to 12 x 12) get fewer prompts per call, so the KV cache stays well inside VRAM
    budget = int(spec.get("token_budget", 40_000))       # 48k let two 12x12-table AFF prompts spill (16:10)
    lens = [len(x) for x in tok(prompts)["input_ids"]]
    chunks, s = [], 0
    while s < len(prompts):
        e = s + 1
        while e < len(prompts) and e - s < bp and n * (max(lens[s:e + 1]) + max_new) * (e + 1 - s) <= budget:
            e += 1
        chunks.append((s, e))
        s = e
    outs = []
    for i, e in chunks:
        chunk = prompts[i:e]
        enc = tok(chunk, return_tensors="pt", padding=True).to("cuda")
        gen = torch.Generator(device="cuda")
        gen.manual_seed(int(spec.get("seed", 0)) * 1_000_003 + i)
        with torch.no_grad():
            att = enc["attention_mask"]
            pos = (att.long().cumsum(-1) - 1).masked_fill(att == 0, 1)
            out = model(input_ids=enc["input_ids"], attention_mask=att, position_ids=pos, use_cache=True)
            cache = out.past_key_values
            cache.batch_repeat_interleave(n)
            att = att.repeat_interleave(n, 0)
            last = pos[:, -1:].repeat_interleave(n, 0)
            logits = out.logits[:, -1, :].float().repeat_interleave(n, 0)
            B = logits.shape[0]
            done = torch.zeros(B, dtype=torch.bool, device="cuda")
            toks = []
            for _ in range(max_new):
                scores = logits / T if T > 0 else logits
                if T > 0 and top_p < 1.0:                                  # HF TopPLogitsWarper (min_tokens_to_keep 1)
                    sl, si = torch.sort(scores, descending=False)
                    cp = sl.softmax(dim=-1).cumsum(dim=-1)
                    rm = cp <= (1 - top_p)
                    rm[..., -1:] = False
                    scores = scores.masked_fill(rm.scatter(1, si, rm), float("-inf"))
                if T > 0:
                    nxt = torch.multinomial(scores.softmax(dim=-1), 1, generator=gen).squeeze(1)
                else:
                    nxt = scores.argmax(dim=-1)
                nxt = torch.where(done, torch.full_like(nxt, pad), nxt)
                toks.append(nxt)
                done |= torch.isin(nxt, stop)
                if bool(done.all()):
                    break
                att = torch.cat([att, torch.ones_like(att[:, :1])], dim=1)
                last = last + 1
                out = model(input_ids=nxt[:, None], attention_mask=att, position_ids=last, past_key_values=cache,
                            use_cache=True)
                logits = out.logits[:, -1, :].float()
        texts = tok.batch_decode(torch.stack(toks, 1), skip_special_tokens=True)
        outs += [texts[j * n:(j + 1) * n] for j in range(len(chunk))]
        del out, cache, logits, scores, att, toks
        # the growing KV cache fragments the allocator; on Windows (WDDM) reserved memory beyond VRAM silently spills
        # into shared system memory (15:36), so release cached blocks once reservation passes 70 % of the device
        if torch.cuda.memory_reserved() > 0.70 * torch.cuda.get_device_properties(0).total_memory:
            torch.cuda.empty_cache()
    return outs


def _generate(model, tok, prompts, n, spec):
    import torch
    if spec.get("precision") == "fp16acc" and spec.get("fastgen", True):
        return _generate_fast(model, tok, prompts, n, spec)
    T = float(spec.get("temperature", 0.9))
    outs = []
    bp = int(spec.get("batch_prompts", 16))
    if spec.get("precision") == "fp16acc" and "batch_prompts" not in spec:
        # phase-4 specs: at most max_seqs_per_call sampled sequences per generate call (Qwen3-4B KV cache fits in
        # VRAM; 16 prompts x 32 samples would spill into shared memory).  Phase-3 specs keep their batching.
        bp = max(1, int(spec.get("max_seqs_per_call", 128)) // max(1, n))
    for i in range(0, len(prompts), bp):
        chunk = prompts[i:i + bp]
        enc = tok(chunk, return_tensors="pt", padding=True).to("cuda")
        torch.manual_seed(int(spec.get("seed", 0)) * 1_000_003 + i)
        with torch.no_grad():                                   # only the first line is parsed: stop at a newline
            g = model.generate(**enc, do_sample=T > 0, temperature=T if T > 0 else None,
                               top_p=float(spec.get("top_p", 0.95)) if T > 0 else None, top_k=None,
                               max_new_tokens=int(spec.get("max_new_tokens", 40)), num_return_sequences=n,
                               pad_token_id=tok.pad_token_id, stop_strings=["\n"], tokenizer=tok)
        texts = tok.batch_decode(g[:, enc["input_ids"].shape[1]:], skip_special_tokens=True)
        outs += [texts[j * n:(j + 1) * n] for j in range(len(chunk))]
    return outs


def _distinct(outs, n):
    """phase 4 "oversample": keep the first n outputs with distinct parsed laws (unparsed or repeated ones only fill
    remaining slots, in order).  No checker is consulted: deduplication only."""
    seen, first, rest = set(), [], []
    for raw in outs:
        key = repair_text(raw)
        if key is not None and key not in seen:
            seen.add(key)
            first.append(raw)
        else:
            rest.append(raw)
    return (first + rest)[:n]


def _llm(spec, tasks, k):
    over = int(spec.get("oversample", 1))
    if over > 1:                                                # sample over*n per (task, kind), keep n distinct
        inner = {**spec, "oversample": 1}
        base = _llm_core(inner, tasks, k * over)
        by = {}
        for p in base:
            by.setdefault((p["task_id"], p["kind"]), []).append(p)
        kinds = spec.get("kinds", ["observe"])
        per = [k // len(kinds) + (1 if i < k % len(kinds) else 0) for i in range(len(kinds))]
        out = []
        for t in tasks:
            off = 0
            for kind, n in zip(kinds, per):
                ps = sorted(by.get((t["id"], kind), []), key=lambda p: p["slot"])
                keep = _distinct([p["text"] for p in ps], n)
                gen = ps[0]["generator"] if ps else f"llm:{spec['id']}:{kind}"
                out += [{"task_id": t["id"], "slot": off + s, "kind": kind, "text": x, "generator": gen + f":over{over}"}
                        for s, x in enumerate(keep)]
                off += n
        return out
    return _llm_core(spec, tasks, k)


def _llm_core(spec, tasks, k):
    model, tok, router = _load_llm(spec)
    kinds = spec.get("kinds", ["observe"])
    per = [k // len(kinds) + (1 if i < k % len(kinds) else 0) for i in range(len(kinds))]
    out = []
    jobs = [(t, kind, n, sum(per[:j])) for t in tasks for j, (kind, n) in enumerate(zip(kinds, per)) if n]
    by_n = {}
    for job in jobs:
        by_n.setdefault(job[2], []).append(job)
    for n, js in by_n.items():
        prompts = [prompt(t, kind, spec.get("prompt_version", "p3v1")) for t, kind, _, _ in js]
        rtag = [""] * len(prompts)
        if router is None:
            texts = _generate(model, tok, prompts, n, spec)
        else:
            if spec["bank"].get("route") == "uniform":           # ablation: no routing, equal mixture of all adapters
                names = sorted(spec["bank"]["adapters"])
                routes = [tuple((a, 1.0 / len(names)) for a in names)] * len(prompts)
            else:
                routes = route(router, prompt_features(model, tok, prompts), int(spec["bank"].get("top", 2)))
            rtag = [":" + "+".join(f"{a}{int(round(10 * w))}" for a, w in r) for r in routes]
            texts = [None] * len(prompts)
            groups = {}
            for i, r in enumerate(routes):
                groups.setdefault(r, []).append(i)
            for r, idx in groups.items():
                if len(r) == 1:                                 # top-1 route: the adapter itself (exact)
                    model.set_adapter(r[0][0])
                else:                                           # weighted combination (module names: no dots)
                    name = "mix_" + "_".join(f"{a}{int(round(10 * w))}" for a, w in r)
                    if name not in model.peft_config:
                        model.add_weighted_adapter([a for a, _ in r], [w for _, w in r], adapter_name=name,
                                                   combination_type="cat")
                    model.set_adapter(name)
                res = _generate(model, tok, [prompts[i] for i in idx], n, spec)
                for i, x in zip(idx, res):
                    texts[i] = x
        for i, ((t, kind, _, off), outs) in enumerate(zip(js, texts)):
            for s, raw in enumerate(outs):
                out.append({"task_id": t["id"], "slot": off + s, "kind": kind, "text": repair_text(raw) or raw[:200],
                            "generator": f"llm:{spec['id']}:{kind}{rtag[i]}"})
    return out


# ------------------------------------------------------------------ dispatch
def propose(spec: dict, tasks: list, k: int) -> list:
    t = spec.get("type")
    if t == "none":
        return []
    if t == "random":
        return _random(spec, tasks, k)
    if t == "brute":
        return _brute(spec, tasks, k)
    if t == "stat":
        return _stat(spec, tasks, k)
    if t == "obstr":
        return _obstr(spec, tasks, k)
    if t == "llm":
        return _llm(spec, tasks, k)
    if t == "dual":
        base = propose(spec["base"], tasks, k)
        return [{**p, "text": dual_law(p["text"]) or "", "generator": "dual:" + p["generator"]} for p in base]
    if t == "byclass":                                          # phase 4: a sub-system per task class (public field)
        out = []
        for c in sorted({x["class"] for x in tasks}):
            sub = spec["by_class"].get(c, spec["by_class"].get("default", {"type": "none"}))
            sub = {**sub, "id": f"{spec['id']}:{c}"}
            out += propose(sub, [x for x in tasks if x["class"] == c], k)
        return out
    if t == "mix":
        out, off = [], 0
        for part in spec["parts"]:
            n = int(part["slots"])
            for p in propose(part["spec"], tasks, n):
                out.append({**p, "slot": off + int(p["slot"])})
            off += n
        assert off == k, f"mix slots {off} != k {k}"
        return out
    raise ValueError(f"unknown system type {t!r}")
