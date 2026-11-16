"""Phase 8: model-independent sampling utilities for equation candidates.  CPU only: nothing here loads a model
or touches torch; the only model file read is a tokenizer.json (tokenizers library).

(1) EqGrammar: an incremental character-level acceptor for candidate equations.
      mode "free": the surface syntax protected.phase5.terms5.parse_law accepts, restricted to the alphabet
                   (variables x y z w u v a b c d, '*', '(', ')', one '=', spaces anywhere between tokens);
      mode "show": exactly the strings protected.phase5.terms5.show_law prints (full parenthesisation, no redundant
                   parentheses, ' = ', variables named in order of first occurrence), with one optional leading
                   space.  In this mode an equation has ONE string up to a swap of its sides.
    For a prefix: the characters that can extend it to a complete equation, whether it is complete, and the length
    of its shortest completion.  Every accepted prefix is extendable (shortest_completion constructs a witness).
    TokenLift lifts the acceptor to tokens: a multi-character token is allowed iff the prefix stays extendable
    after all of its characters; a token with a line end (or EOS) is allowed iff the prefix is complete before it.
    With a token budget, a token is allowed only if the shortest completion still fits afterwards.
(2) stochastic_beam_search: reference implementation of sampling WITHOUT replacement from a sequence model
    (Gumbel top-k; Kool, van Hoof, Welling 2019) over an abstract callback next_logprobs(prefix_tokens);
    enumerate_leaves / exact_ordered give the exact distribution of a toy model for tests.
(3) eq_key / dedup: deduplication of sampled equations up to renaming of variables and a swap of the sides.

  python -m p8.sample8 vocab      -> runs8/agents/sampler/qwen3_tokens.json (grammar tokens of the Qwen3 tokenizer)
  python -m p8.sample8 measure    -> runs8/agents/sampler/measure.json      (raw proposals of the smoke arm run)
  python -m p8.sample8 sbs        -> runs8/agents/sampler/sbs_check.json    (Gumbel top-k against exact enumeration)

NOT TESTED ON THE GPU: everything here.  The masks are numpy id arrays; plugging them into src.qwen5.generate and
the batched form of stochastic beam search are described in runs8/agents/sampler/REPORT.md and are not implemented.
"""
from __future__ import annotations

import argparse
import json
import math
import random
import time
from collections import Counter
from pathlib import Path

from protected.phase5.terms5 import canon, parse_law, show_law, size

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "agents" / "sampler"
MODELS = Path(r"C:\Users\dimen\mdtools\models")
TOKENIZER = MODELS / "Qwen3-4B" / "tokenizer.json"
VARIABLES = "xyzwuvabcd"                       # the first ten names of terms5.NAMES
DONE = "DONE"                                  # token-level state after a stop token


# ------------------------------------------------------------------ (1) character-level acceptor
class EqGrammar:
    """States are hashable tuples.  free: (side, exp, depth, nv) with exp 0 = an atom is expected, 1 = an atom just
    ended.  show: (tag, side, ph, stack, nv): tag L = nothing read, T = inside a term, E1 = after the space that
    follows the left side, E2 = after '='; ph = phase of the innermost open product (0 first factor expected,
    1 first factor read and it is a variable, 4 first factor read and it is a product, 2 second factor expected,
    3 both read); stack = for every enclosing product the phase (0 or 2) it waits in.  nv = number of distinct
    variables read so far (used only when canon_vars)."""

    def __init__(self, variables: str = VARIABLES, mode: str = "free", canon_vars=None, max_depth=None):
        assert mode in ("free", "show")
        self.variables = variables
        self.mode = mode
        self.canon_vars = (mode == "show") if canon_vars is None else bool(canon_vars)
        self.max_depth = max_depth
        self._vidx = {c: i for i, c in enumerate(variables)}
        self.alphabet = frozenset(variables) | frozenset("*()= ")

    # -- transitions
    def start(self):
        return ("L", 0, 0, (), 0) if self.mode == "show" else (0, 0, 0, 0)

    def _var(self, nv, ch):
        i = self._vidx.get(ch)
        if i is None:
            return None
        if not self.canon_vars:
            return nv
        return nv if i < nv else (nv + 1 if i == nv else None)

    def step(self, st, ch):
        """state after one more character, or None if no complete equation starts with prefix + ch."""
        if st is None:
            return None
        if self.mode == "free":
            side, exp, depth, nv = st
            if ch == " ":
                return st
            if exp == 0:
                if ch == "(":
                    if self.max_depth is not None and depth >= self.max_depth:
                        return None
                    return (side, 0, depth + 1, nv)
                n2 = self._var(nv, ch)
                return None if n2 is None else (side, 1, depth, n2)
            if ch == "*":
                return (side, 0, depth, nv)
            if ch == ")":
                return (side, 1, depth - 1, nv) if depth > 0 else None
            if ch == "=":
                return (1, 0, 0, nv) if depth == 0 and side == 0 else None
            return None
        tag, side, ph, stack, nv = st
        if tag == "L":
            if ch == " ":
                return ("T", 0, 0, (), nv)
            tag = "T"
        if tag == "E1":
            return ("E2", 0, ph, stack, nv) if ch == "=" else None
        if tag == "E2":
            return ("T", 1, 0, (), nv) if ch == " " else None
        if ph == 0 or ph == 2:
            if ch == "(":
                if self.max_depth is not None and len(stack) >= self.max_depth:
                    return None
                return ("T", side, 0, stack + (ph,), nv)
            n2 = self._var(nv, ch)
            return None if n2 is None else ("T", side, 1 if ph == 0 else 3, stack, n2)
        if ph == 1 or ph == 4:
            if ch == "*":
                return ("T", side, 2, stack, nv)
            if ch == " " and ph == 1 and not stack and side == 0:
                return ("E1", 0, ph, stack, nv)
            return None
        if stack:                                                    # ph == 3 inside parentheses
            return ("T", side, 4 if stack[-1] == 0 else 3, stack[:-1], nv) if ch == ")" else None
        return ("E1", 0, ph, stack, nv) if ch == " " and side == 0 else None

    def feed(self, st, text: str):
        for ch in text:
            st = self.step(st, ch)
            if st is None:
                return None
        return st

    def complete(self, st) -> bool:
        if st is None:
            return False
        if self.mode == "free":
            return st[0] == 1 and st[1] == 1 and st[2] == 0
        return st[0] == "T" and st[1] == 1 and not st[3] and st[2] in (1, 3)

    def allowed(self, st) -> frozenset:
        """characters c such that prefix + c is still a prefix of a complete equation."""
        return frozenset(c for c in self.alphabet if self.step(st, c) is not None)

    # -- completions
    def shortest_completion(self, st) -> str:
        """a shortest string that completes the prefix (uses the first variable only)."""
        x = self.variables[0]
        if self.mode == "free":
            side, exp, depth, _ = st
            return (x if exp == 0 else "") + ")" * depth + ("=" + x if side == 0 else "")
        tag, side, ph, stack, _ = st
        if tag == "E1":
            return "= " + x
        if tag == "E2":
            return " " + x
        top = not stack
        s = {0: x if top else x + "*" + x, 1: "" if top else "*" + x, 4: "*" + x, 2: x, 3: ""}[ph]
        for b in reversed(stack):
            s += ")" + ("*" + x if b == 0 else "")
        return s + (" = " + x if side == 0 else "")

    def min_completion(self, st) -> int:
        return len(self.shortest_completion(st))

    def key(self, st, cap: int):
        """abstraction of a state that is exact for every string with fewer than cap closing parentheses: two
        states with the same key allow the same such strings and change min_completion by the same amount."""
        if self.max_depth is not None:
            return st
        if self.mode == "free":
            return (st[0], st[1], min(st[2], cap), st[3])
        return (st[0], st[1], st[2], st[3][-cap:] if cap > 0 else (), st[4])


FREE = EqGrammar(mode="free")
SHOW = EqGrammar(mode="show")


def prefix_info(prefix: str, grammar: EqGrammar = FREE):
    """(allowed next characters, complete?) of a prefix, or None if the prefix cannot be extended to an equation."""
    st = grammar.feed(grammar.start(), prefix)
    if st is None:
        return None
    return grammar.allowed(st), grammar.complete(st)


def first_block(text: str, grammar: EqGrammar = FREE):
    """None if text is a complete equation of the grammar; else the index of the first character the acceptor
    refuses (len(text) if every character is accepted and the equation is unfinished)."""
    st = grammar.start()
    for i, ch in enumerate(text):
        st = grammar.step(st, ch)
        if st is None:
            return i
    return None if grammar.complete(st) else len(text)


# ------------------------------------------------------------------ token lift
class TokenLift:
    """vocab: {token id: decoded text}.  Body tokens: non-empty strings over the grammar's alphabet.  Stop tokens:
    such a string (possibly empty) followed by a line end and then white space only; EOS ids count as stop tokens
    with empty text.  Every other token is never allowed."""

    def __init__(self, grammar: EqGrammar, vocab: dict, eos_ids=(), need_stop: bool = True):
        import numpy as np
        self.np = np
        self.g = grammar
        self.need_stop = need_stop
        A = grammar.alphabet
        self.body, self.stop = {}, {}
        for tid, s in vocab.items():
            tid = int(tid)
            if not s:
                continue
            if "\n" in s:
                head, tail = s.split("\n", 1)
                head = head.rstrip("\r")
                if set(head) <= A and not tail.strip():
                    self.stop[tid] = head
            elif set(s) <= A:
                self.body[tid] = s
        for e in eos_ids:
            self.stop[int(e)] = ""
        texts = list(self.body.values()) + list(self.stop.values())
        self.cap = 1 + max([t.count(")") for t in texts] or [0])
        self.missing_single_chars = sorted(A - {s for s in self.body.values() if len(s) == 1})
        self._cache = {}
        self.cold_calls = 0

    def start(self):
        return self.g.start()

    def _row(self, st):
        k = self.g.key(st, self.cap)
        r = self._cache.get(k)
        if r is None:
            self.cold_calls += 1
            g, base = self.g, self.g.min_completion(st)
            ids, deltas, stops = [], [], []
            for tid, s in self.body.items():
                s2 = g.feed(st, s)
                if s2 is not None:
                    ids.append(tid)
                    deltas.append(g.min_completion(s2) - base)
            for tid, head in self.stop.items():
                if g.complete(g.feed(st, head)):
                    stops.append(tid)
            np = self.np
            r = (np.array(ids, dtype=np.int64), np.array(deltas, dtype=np.int64), np.array(stops, dtype=np.int64))
            self._cache[k] = r
        return r

    def allowed(self, st, remaining=None):
        """numpy array of the token ids allowed in state st.  remaining = number of tokens that may still be
        generated, this one included: then a body token is allowed only if the shortest completion (one token
        per character) and, if need_stop, the stop token still fit after it."""
        np = self.np
        if st == DONE or st is None:
            return np.zeros(0, dtype=np.int64)
        ids, deltas, stops = self._row(st)
        if remaining is None:
            return np.concatenate([ids, stops])
        if remaining < 1:
            return np.zeros(0, dtype=np.int64)
        room = remaining - 1 - (1 if self.need_stop else 0)
        return np.concatenate([ids[self.g.min_completion(st) + deltas <= room], stops])

    def advance(self, st, tid):
        """state after token tid (DONE after a stop token), or None if the token is not allowed."""
        if st == DONE or st is None:
            return None
        tid = int(tid)
        if tid in self.stop:
            return DONE if self.g.complete(self.g.feed(st, self.stop[tid])) else None
        s = self.body.get(tid)
        return None if s is None else self.g.feed(st, s)

    def min_budget(self) -> int:
        """smallest max_new for which budgeted masking can never run into an empty allowed set (needs every
        character of the alphabet as a single token: see missing_single_chars)."""
        return self.g.min_completion(self.g.start()) + (1 if self.need_stop else 0)


def compile_tables(lift: TokenLift, max_states: int = 20000) -> dict:
    """Dense tables of a lift whose grammar has max_depth set (finite state space), for a batched decoder:
    token_ids[j] = vocabulary id of column j; next[s, j] = state after token j in state s, -1 if not allowed,
    done after a stop token; need[s] = min_completion of state s (0 for done).  State 0 is the start.
    Budget rule (remaining = tokens that may still be generated, this one included): column j is allowed iff
    next[s, j] == done, or next[s, j] >= 0 and need[next[s, j]] + need_stop <= remaining - 1."""
    np, g = lift.np, lift.g
    assert g.max_depth is not None, "compile_tables needs a grammar with max_depth"
    tok_ids = sorted(lift.body) + sorted(lift.stop)
    col = {t: j for j, t in enumerate(tok_ids)}
    states, index, rows, i = [g.start()], {g.start(): 0}, [], 0
    while i < len(states):
        st = states[i]
        i += 1
        row = [-1] * len(tok_ids)
        for t, s in lift.body.items():
            s2 = g.feed(st, s)
            if s2 is None:
                continue
            j = index.get(s2)
            if j is None:
                j = index[s2] = len(states)
                states.append(s2)
                assert len(states) <= max_states, "too many states: lower max_depth"
            row[col[t]] = j
        for t, head in lift.stop.items():
            if g.complete(g.feed(st, head)):
                row[col[t]] = -2
        rows.append(row)
    nxt = np.array(rows + [[-1] * len(tok_ids)], dtype=np.int32)
    done = len(states)
    nxt[nxt == -2] = done
    need = np.array([g.min_completion(s) for s in states] + [0], dtype=np.int32)
    return {"token_ids": np.array(tok_ids, dtype=np.int64), "next": nxt, "need": need, "done": done, "states": states}


def table_allowed(tab: dict, s: int, remaining=None, need_stop: bool = True):
    """token ids allowed in table state s (the numpy form of the rule a GPU decoder would apply)."""
    nx = tab["next"][s]
    ok = nx >= 0
    if remaining is not None:
        ok &= (nx == tab["done"]) | (tab["need"][nx.clip(min=0)] + int(need_stop) <= remaining - 1)
        if remaining < 1:
            ok &= False
    return tab["token_ids"][ok]


def qwen_vocab(alphabet=FREE.alphabet, tokenizer_path: Path = TOKENIZER) -> dict:
    """{token id: decoded text} for every token of the tokenizer that is a string over the alphabet, alone or
    followed by a line end.  CPU; reads tokenizer.json only (about 151,000 decode calls)."""
    from tokenizers import Tokenizer
    tok = Tokenizer.from_file(str(tokenizer_path))
    A, out = set(alphabet), {}
    for i in range(tok.get_vocab_size()):
        s = tok.decode([i], skip_special_tokens=False)
        if not s:
            continue
        if "\n" in s:
            head, tail = s.split("\n", 1)
            if set(head.rstrip("\r")) <= A and not tail.strip():
                out[i] = s
        elif set(s) <= A:
            out[i] = s
    return out


# ------------------------------------------------------------------ (2) sampling without replacement
def _items(lp):
    return lp.items() if isinstance(lp, dict) else enumerate(lp)


def _gumbel(rng) -> float:
    u = rng.random()
    while u <= 0.0:
        u = rng.random()
    return -math.log(-math.log(u))


def _log1mexp(a: float) -> float:
    """log(1 - exp(a)) for a < 0."""
    return math.log(-math.expm1(a)) if a > -0.6931471805599453 else math.log1p(-math.exp(a))


def stochastic_beam_search(next_logprobs, k: int, max_len: int, is_final, rng, start=(), condition: bool = True):
    """k sequences sampled WITHOUT replacement from the sequence model (fewer if it has fewer sequences).

    next_logprobs(prefix: tuple) -> normalised log-probabilities of the next token: a sequence indexed by token,
        or a dict {token: logp}; -inf = impossible (a grammar mask or top-p cut is part of the model here);
    is_final(prefix) -> True for a complete sequence (it is kept, never expanded);
    rng: random.Random.  After max_len expansions unfinished sequences are returned as they are.
    Returns [(tokens, logp, G)] by decreasing perturbed value G; the order is the order of successive sampling
    without replacement (the root's G is fixed at 0, which leaves the distribution of the ranking unchanged).
    condition=False drops the conditioning of the children's Gumbels on their parent's value: WRONG on purpose,
    kept only as the negative control of the tests."""
    beam = [(tuple(start), 0.0, 0.0)]
    for _ in range(max_len):
        if all(is_final(y) for y, _, _ in beam):
            break
        cand = []
        for y, phi, G in beam:
            if is_final(y):
                cand.append((y, phi, G))
                continue
            ch = [(v, phi + float(l)) for v, l in _items(next_logprobs(y)) if l > -math.inf]
            if not ch:
                continue                                             # dead end: no mass below this prefix
            g = [p + _gumbel(rng) for _, p in ch]
            Z = max(g)
            for (v, p), gi in zip(ch, g):
                if not condition:
                    gt = gi
                elif gi >= Z:
                    gt = G
                else:                                                # -log(exp(-G) - exp(-Z) + exp(-gi)), stable
                    w = G - gi + _log1mexp(gi - Z)
                    gt = G - max(0.0, w) - math.log1p(math.exp(-abs(w)))
                cand.append((y + (v,), p, gt))
        cand.sort(key=lambda c: -c[2])
        beam = cand[:k]
    return beam


def enumerate_leaves(next_logprobs, is_final, max_len: int, start=()) -> dict:
    """{sequence: logp} of every complete sequence (exact; exponential, for toy models only)."""
    out, todo = {}, [(tuple(start), 0.0)]
    while todo:
        y, phi = todo.pop()
        if is_final(y) or len(y) - len(start) >= max_len:
            out[y] = phi
            continue
        for v, l in _items(next_logprobs(y)):
            if l > -math.inf:
                todo.append((y + (v,), phi + float(l)))
    return out


def exact_ordered(p: dict, k: int) -> dict:
    """exact distribution of the ordered sample of size min(k, len(p)) drawn without replacement from p
    (successive sampling: each draw from the remaining items, renormalised)."""
    out, n = {}, min(k, len(p))

    def rec(prefix, prob, rest):
        if len(prefix) == n:
            out[prefix] = prob
            return
        for y, py in p.items():
            if y not in prefix:
                rec(prefix + (y,), prob * py / rest, rest - py)
    rec((), 1.0, 1.0)
    return out


def toy_lm(seed: int = 0, vocab: int = 3, depth: int = 3, peak: float = 1.5):
    """deterministic toy language model: token 0 ends a sequence, after depth tokens only token 0 is possible,
    some tokens are impossible.  Returns (next_logprobs, is_final); use max_len = depth + 1."""
    memo = {}

    def next_logprobs(prefix):
        r = memo.get(prefix)
        if r is None:
            if len(prefix) >= depth:
                r = [0.0] + [-math.inf] * (vocab - 1)
            else:
                q = random.Random(f"toy|{seed}|{prefix}")
                w = [math.exp(peak * q.gauss(0, 1)) for _ in range(vocab)]
                if q.random() < 0.3:
                    w[q.randrange(1, vocab)] = 0.0
                s = sum(w)
                r = [math.log(x / s) if x > 0 else -math.inf for x in w]
            memo[prefix] = r
        return r

    def is_final(prefix):
        return len(prefix) > 0 and prefix[-1] == 0
    return next_logprobs, is_final


def rejection_without_replacement(next_logprobs, k, max_len, is_final, rng, start=(), max_draws=100_000):
    """control: ancestral sampling, repeated until k distinct sequences were seen (successive sampling by
    rejection).  Same distribution as stochastic_beam_search; its cost is the number of draws it returns."""
    seen, draws = [], 0
    while len(seen) < k and draws < max_draws:
        y, phi = tuple(start), 0.0
        while not is_final(y) and len(y) - len(start) < max_len:
            ch = [(v, float(l)) for v, l in _items(next_logprobs(y)) if l > -math.inf]
            u, acc = rng.random(), 0.0
            for v, l in ch:
                acc += math.exp(l)
                if u < acc:
                    break
            y, phi = y + (v,), phi + l
        draws += 1
        if y not in seen:
            seen.append(y)
    return seen, draws


def sbs_check(seed=0, vocab=3, depth=2, k=2, runs=20000, condition=True, sampler="sbs") -> dict:
    """empirical distribution of the ordered sample against exact enumeration on a toy model."""
    nl, fin = toy_lm(seed, vocab, depth)
    leaves = enumerate_leaves(nl, fin, depth + 1)
    p = {y: math.exp(l) for y, l in leaves.items()}
    exact = exact_ordered(p, k)
    rng = random.Random(1000 + seed)
    counts, bad_logp, draws = Counter(), 0, 0
    for _ in range(runs):
        if sampler == "sbs":
            beam = stochastic_beam_search(nl, k, depth + 1, fin, rng, condition=condition)
            bad_logp += sum(1 for y, phi, _ in beam if abs(phi - leaves.get(y, 1e9)) > 1e-9)
            t = tuple(y for y, _, _ in beam)
        else:
            t, d = rejection_without_replacement(nl, k, depth + 1, fin, rng)
            t = tuple(t)
            draws += d
        counts[t] += 1
    tv = 0.5 * (sum(abs(counts.get(t, 0) / runs - q) for t, q in exact.items())
                + sum(c / runs for t, c in counts.items() if t not in exact))
    inc_x, inc_e = Counter(), Counter()
    for t, q in exact.items():
        for y in t:
            inc_x[y] += q
    for t, c in counts.items():
        for y in set(t):
            inc_e[y] += c / runs
    zmax = max(abs(inc_e[y] - q) / math.sqrt(max(q * (1 - q), 1e-12) / runs) for y, q in inc_x.items() if q < 1 - 1e-9)
    first = Counter()
    for t, c in counts.items():
        first[t[0]] += c / runs
    return {"sampler": sampler if condition else sampler + " without conditioning (negative control)", "seed": seed,
            "vocab": vocab, "depth": depth, "k": k, "runs": runs, "leaves": len(p), "ordered_outcomes": len(exact),
            "tv_ordered": round(tv, 5), "tv_expected_noise": round(0.5 * sum(math.sqrt(2 * q * (1 - q) / (math.pi * runs))
                                                                         for q in exact.values()), 5),
            "max_z_inclusion": round(zmax, 3), "tv_first": round(0.5 * sum(abs(first[y] - q) for y, q in p.items()), 5),
            "duplicates_in_a_sample": sum(c for t, c in counts.items() if len(set(t)) < len(t)),
            "wrong_logp": bad_logp, "max_leaf_p": round(max(p.values()), 4),
            "expected_distinct_with_replacement": round(sum(1 - (1 - q) ** k for q in p.values()), 4),
            "mean_draws_rejection": round(draws / runs, 3) if sampler != "sbs" else None}


# ------------------------------------------------------------------ (3) deduplication
def norm(text: str):
    """canonical equation of a proposal, or None: unparsable, both sides equal, or variable = variable (the same
    rule as p8.chain.norm_eq)."""
    try:
        eq = parse_law(text)
    except Exception:
        return None
    if eq[0] == eq[1] or (isinstance(eq[0], int) and isinstance(eq[1], int)):
        return None
    return eq


def eq_key(eq):
    """key of an equation (text or term pair) invariant under renaming of variables and a swap of the sides; None
    for an unusable text.  Duality is NOT factored out: the mirror image of a lemma is a different statement."""
    if isinstance(eq, str):
        eq = norm(eq)
        if eq is None:
            return None
    return min(show_law(canon(eq[0], eq[1])), show_law(canon(eq[1], eq[0])))


def dedup(texts, known=(), max_size=None) -> list:
    """distinct usable equations of texts in order of first appearance, as dicts {key, eq, count, first}; an
    equation whose key is the key of a known text (the law, earlier lemmas) is dropped, and so is one with more
    than max_size symbols.  eq is the canonical representative parse_law(key)."""
    skip = {eq_key(t) for t in known}
    out = {}
    for i, t in enumerate(texts):
        k = eq_key(t)
        if k is None or k in skip:
            continue
        if k not in out:
            eq = parse_law(k)
            if max_size is not None and size(eq[0]) + size(eq[1]) > max_size:
                continue
            out[k] = {"key": k, "eq": eq, "count": 0, "first": i}
        out[k]["count"] += 1
    return list(out.values())


# ------------------------------------------------------------------ measurements (CPU)
def _now() -> str:
    return time.strftime("%Y-%m-%d %H:%M:%S")


def cmd_vocab(a):
    import hashlib
    OUT.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()
    v = qwen_vocab()
    secs = time.perf_counter() - t0
    sha = {d.name: hashlib.sha256((d / "tokenizer.json").read_bytes()).hexdigest()
           for d in sorted(MODELS.glob("Qwen3-*")) if (d / "tokenizer.json").exists()}
    lift = TokenLift(FREE, v)
    t1 = time.perf_counter()
    tab = compile_tables(TokenLift(EqGrammar(mode="free", max_depth=12), v, eos_ids=(151645, 151643)))
    rec = {"written": _now(), "tokenizer": str(TOKENIZER), "tokenizer_sha256": sha, "scan_seconds": round(secs, 2),
           "tables_free_depth12": {"states": len(tab["states"]), "columns": int(tab["next"].shape[1]),
                                   "compile_seconds": round(time.perf_counter() - t1, 3)},
           "alphabet": "".join(sorted(FREE.alphabet)), "body_tokens": len(lift.body), "stop_tokens": len(lift.stop),
           "multi_char_body_tokens": sum(1 for s in lift.body.values() if len(s) > 1),
           "longest_body_token": max(lift.body.values(), key=len), "cap": lift.cap,
           "missing_single_chars": lift.missing_single_chars, "tokens": {str(i): s for i, s in sorted(v.items())}}
    (OUT / "qwen3_tokens.json").write_text(json.dumps(rec, indent=0), encoding="utf-8")
    print(json.dumps({k: x for k, x in rec.items() if k != "tokens"}, indent=1))


def load_vocab() -> dict:
    f = OUT / "qwen3_tokens.json"
    if f.exists():
        return {int(i): s for i, s in json.loads(f.read_text(encoding="utf-8"))["tokens"].items()}
    return qwen_vocab()


def measure_file(path: Path, tok, vocab, max_new=72, eos=(151645, 151643)) -> dict:
    texts = json.loads(path.read_text())["texts"]
    show_any = EqGrammar(mode="show", canon_vars=False)
    lifts = {"free": TokenLift(FREE, vocab, eos), "show": TokenLift(SHOW, vocab, eos)}
    rows, cold, warm = [], [], []
    for lid, tx in texts.items():
        for j, t in enumerate(tx):
            try:
                parse_law(t)
                parse_ok = True
            except Exception:
                parse_ok = False
            dep = mx = 0
            for c in t:
                dep += (c == "(") - (c == ")")
                mx = max(mx, dep)
            r = {"law": lid, "i": j, "text": t, "parse_ok": parse_ok, "norm_ok": norm(t) is not None, "depth": mx,
                 "in_alphabet": set(t) <= FREE.alphabet, "block_free": first_block(t, FREE),
                 "block_show_any_names": first_block(t, show_any), "block_show": first_block(t, SHOW)}
            ids = tok.encode(" " + t + "\n", add_special_tokens=False).ids
            r["tokens"] = len(ids)
            r["multi_char_tokens"] = sum(1 for x in ids if len(vocab.get(x, "")) > 1 and "\n" not in vocab.get(x, ""))
            for name, lift in lifts.items():
                st, blk = lift.start(), None
                for s, x in enumerate(ids):
                    before = lift.cold_calls
                    t0 = time.perf_counter()
                    al = lift.allowed(st, max_new - s)
                    dt = time.perf_counter() - t0
                    (cold if lift.cold_calls > before else warm).append(dt)
                    if x not in set(al.tolist()):
                        blk = s
                        break
                    st = lift.advance(st, x)
                r["token_block_" + name] = blk
            rows.append(r)
    n = len(rows)
    bad = [r for r in rows if not r["parse_ok"]]
    groups = Counter()
    for lid, tx in texts.items():
        groups["raw_distinct"] += len(set(tx))
        groups["arm8_distinct_valid"] += len({show_law(e) for e in map(norm, tx) if e is not None})
        groups["key_distinct_valid"] += len(dedup(tx))
    srt = lambda v: sorted(v)[len(v) // 2] if v else None
    return {"file": str(path.relative_to(LAB)), "samples": n, "laws": len(texts),
            "parse_invalid": len(bad), "norm_invalid": sum(1 for r in rows if not r["norm_ok"]),
            "outside_alphabet": sum(1 for r in rows if not r["in_alphabet"]),
            "parse_invalid_blocked_by_free": sum(1 for r in bad if r["block_free"] is not None),
            "parse_invalid_blocked_by_free_tokens": sum(1 for r in bad if r["token_block_free"] is not None),
            "parse_valid_blocked_by_free": sum(1 for r in rows if r["parse_ok"] and r["block_free"] is not None),
            "parse_valid_blocked_by_free_tokens": sum(1 for r in rows if r["parse_ok"] and r["token_block_free"] is not None),
            "parse_valid_not_in_show_form": sum(1 for r in rows if r["parse_ok"] and r["block_show_any_names"] is not None),
            "parse_valid_not_in_show_form_or_names": sum(1 for r in rows if r["parse_ok"] and r["block_show"] is not None),
            "char_and_token_verdicts_agree_free": sum(1 for r in rows if (r["block_free"] is None) == (r["token_block_free"] is None)),
            "char_and_token_verdicts_agree_show": sum(1 for r in rows if (r["block_show"] is None) == (r["token_block_show"] is None)),
            "tokens_per_sample_median": srt([r["tokens"] for r in rows]), "tokens_per_sample_max": max(r["tokens"] for r in rows),
            "samples_at_or_over_max_new": sum(1 for r in rows if r["tokens"] > max_new),
            "max_paren_depth": max(r["depth"] for r in rows),
            "multi_char_token_share": round(sum(r["multi_char_tokens"] for r in rows) / sum(r["tokens"] for r in rows), 4),
            "raw_distinct": groups["raw_distinct"], "arm8_distinct_valid": groups["arm8_distinct_valid"],
            "key_distinct_valid": groups["key_distinct_valid"],
            "mask_steps": len(cold) + len(warm), "mask_states_computed": len(cold),
            "mask_cold_ms_median": round(1e3 * srt(cold), 3) if cold else None,
            "mask_cold_ms_max": round(1e3 * max(cold), 3) if cold else None,
            "mask_warm_us_median": round(1e6 * srt(warm), 2) if warm else None,
            "mask_warm_us_max": round(1e6 * max(warm), 2) if warm else None,
            "invalid_rows": [r for r in rows if not r["norm_ok"] or r["block_free"] is not None]}


def cmd_measure(a):
    from tokenizers import Tokenizer
    OUT.mkdir(parents=True, exist_ok=True)
    tok = Tokenizer.from_file(str(TOKENIZER))
    vocab = load_vocab()
    res = {"written": _now(), "note": "token walks use the tokenizer's own encoding of ' ' + text + newline, which "
           "need not be the token sequence the model emitted; times are single-thread CPU on a shared machine",
           "files": [measure_file(LAB / "runs8" / "arms" / "smoke_dev_s0" / f, tok, vocab)
                     for f in ("texts_r0.json", "texts_r1.json")]}
    (OUT / "measure.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    for r in res["files"]:
        print(json.dumps({k: v for k, v in r.items() if k != "invalid_rows"}, indent=1))
        for x in r["invalid_rows"]:
            print("  invalid or blocked:", json.dumps(x))


def cmd_sbs(a):
    OUT.mkdir(parents=True, exist_ok=True)
    rows = []
    for seed, vocab, depth, k in ((0, 3, 2, 2), (1, 3, 2, 3), (2, 3, 3, 2), (3, 4, 2, 2)):
        rows.append(sbs_check(seed, vocab, depth, k, a.runs))
        rows.append(sbs_check(seed, vocab, depth, k, a.runs, sampler="rejection"))
        rows.append(sbs_check(seed, vocab, depth, k, a.runs, condition=False))
    (OUT / "sbs_check.json").write_text(json.dumps({"written": _now(), "rows": rows}, indent=1))
    for r in rows:
        print(json.dumps(r))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["vocab", "measure", "sbs"])
    ap.add_argument("--runs", type=int, default=20000)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
