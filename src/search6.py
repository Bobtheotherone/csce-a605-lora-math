"""Phase 6 channel C3 search: FunSearch-style evolution of integer operations, per target law.

Arms (same loop, same budget = generations x proposals per generation per law):
  S-rand : random programs from a small grammar
  S-GP   : symbolic mutation / crossover of the law's best programs (genetic programming)
  L0/L2  : Qwen3 (base / + LoRA) prompted with the law and its best programs with their scores (prompt p6int-v1),
           token mask restricted to the DSL's characters; T 1.0, top-p 0.95
Every proposal is screened by violation rate on the law's fixed integer sample; a zero-violation program is sent to
z3 for a proof over all of Z.  Nothing about any particular law is hard-coded: the proposer only sees the target law
and the programs the loop itself produced for it.
"""
from __future__ import annotations

import ast
import hashlib
import json
import random
import time
from pathlib import Path

from protected.phase5.terms5 import show_law
from protected.phase6 import intmodel6 as IM

INT_NODES = (ast.Constant, ast.Name, ast.BinOp, ast.Call, ast.IfExp)
MASK_CHARS = set(" xy0123456789+-*/%()<>=!,abdefilmnorst")


# ---------------------------------------------------------------- symbolic proposers
def _atom(rng):
    r = rng.random()
    if r < 0.4:
        return "x"
    if r < 0.8:
        return "y"
    return str(rng.randint(-3, 3))


def rand_expr(rng, depth=3) -> str:
    if depth <= 0 or rng.random() < 0.25:
        return _atom(rng)
    k = rng.randrange(10)
    a = rand_expr(rng, depth - 1)
    if k == 0:
        return f"({a} + {rand_expr(rng, depth - 1)})"
    if k == 1:
        return f"({a} - {rand_expr(rng, depth - 1)})"
    if k == 2:
        return f"({rng.choice([-3, -2, -1, 2, 3, 4])} * {a})"
    if k == 3:
        return f"({a} // {rng.randint(2, 4)})"
    if k == 4:
        return f"({a} % {rng.randint(2, 4)})"
    if k == 5:
        return f"abs({a})"
    if k == 6:
        return f"min({a}, {rand_expr(rng, depth - 1)})"
    if k == 7:
        return f"max({a}, {rand_expr(rng, depth - 1)})"
    return f"({a} if {rand_cond(rng, depth - 1)} else {rand_expr(rng, depth - 1)})"


def rand_cond(rng, depth=2) -> str:
    k = rng.randrange(4)
    a = rand_expr(rng, max(depth - 1, 0))
    if k == 0:
        return f"{a} < {rand_expr(rng, max(depth - 1, 0))}"
    if k == 1:
        return f"{a} <= {rand_expr(rng, max(depth - 1, 0))}"
    if k == 2:
        return f"{a} == {rand_expr(rng, max(depth - 1, 0))}"
    return f"{a} % 2 == {rng.randint(0, 1)}"


class _Replace(ast.NodeTransformer):
    def __init__(self, target, new):
        self.target, self.new = target, new

    def visit(self, node):
        if node is self.target:
            return self.new
        return self.generic_visit(node)


def _int_nodes(tree):
    out = []
    for n in ast.walk(tree):
        if isinstance(n, INT_NODES) and not (isinstance(n, ast.Constant) and type(n.value) is not int):
            out.append(n)
    return out


def mutate(rng, text: str, donors) -> str:
    tree = ast.parse(IM.clean_text(text), mode="eval")
    nodes = _int_nodes(tree.body)
    if not nodes:
        return rand_expr(rng)
    tgt = rng.choice(nodes)
    k = rng.randrange(5)
    if k == 0 and isinstance(tgt, ast.Constant):
        new = ast.Constant(value=max(-9, min(9, tgt.value + rng.choice([-2, -1, 1, 2]))))
    elif k == 1 and donors:
        d = ast.parse(IM.clean_text(rng.choice(donors)), mode="eval").body
        dn = _int_nodes(d)
        new = rng.choice(dn) if dn else ast.parse(rand_expr(rng, 2), mode="eval").body
    elif k == 2:
        new = ast.parse(f"({ast.unparse(tgt)} if {rand_cond(rng, 1)} else {rand_expr(rng, 2)})", mode="eval").body
    elif k == 3:                                   # swap the two arguments everywhere
        for nd in ast.walk(tree):
            if isinstance(nd, ast.Name) and nd.id in ("x", "y"):
                nd.id = "y" if nd.id == "x" else "x"
        return ast.unparse(tree.body)
    else:
        new = ast.parse(rand_expr(rng, 2), mode="eval").body
    if tgt is tree.body:
        return ast.unparse(new)
    tree = _Replace(tgt, new).visit(tree)
    return ast.unparse(tree.body)


# ---------------------------------------------------------------- per-law state
class LawState:
    def __init__(self, key, law, etp=None):
        self.key, self.law, self.etp = key, law, etp
        nv = 1 + max(IM._maxvar(law[0]), IM._maxvar(law[1]))
        self.nvars = nv
        self.V = IM.sample(nv, key)
        self.archive = {}          # canon -> score
        self.order = []            # canon in evaluation order
        self.solved = None
        self.proposals = 0
        self.parsed = 0
        self.z3_calls = 0
        self.refuted = 0

    def best(self, m=4):
        items = sorted(self.archive.items(), key=lambda kv: (kv[1], len(kv[0])))
        return items[:m]

    def evaluate(self, texts, arm, gen, log=None):
        new = []
        for t in texts:
            self.proposals += 1
            try:
                tree = IM.parse_op(t)
            except IM.DSLError:
                continue
            self.parsed += 1
            c = IM.canon(tree)
            if c in self.archive:
                continue
            sc = IM.violation_rate(self.law, tree, self.V)
            if sc == 0.0 and self.solved is None:
                self.z3_calls += 1
                st, info = IM.prove(self.law, tree)
                if st == "proved":
                    self.solved = {"op": c, "arm": arm, "generation": gen, "proposal_index": self.proposals,
                                   "time": time.strftime("%H:%M:%S")}
                    if log:
                        log(f"SOLVED {self.etp or self.key} by {arm} gen {gen}: op(x, y) = {c}")
                else:
                    self.refuted += 1
                    sc = 1.0 / self.V.shape[1]      # a counterexample outside the sample exists
            self.archive[c] = sc
            self.order.append(c)
            new.append((c, sc))
        return new

    def summary(self):
        b = self.best(1)
        return {"key": self.key, "etp": self.etp, "law": show_law(self.law), "proposals": self.proposals,
                "parsed": self.parsed, "evaluated": len(self.archive), "best": b[0] if b else None,
                "z3_calls": self.z3_calls, "refuted_zero": self.refuted, "solved": self.solved}


# ---------------------------------------------------------------- prompts
def prompt_int(st: LawState, m=4) -> str:
    names = "x, y, z, w, u, v".split(", ")[:st.nvars]
    best = st.best(m)
    if best:
        lines = "".join(f"op(x, y) = {c}    # score {s:.3f}\n" for c, s in reversed(best))
    else:
        lines = "(none yet)\n"
    return ("Task: find a binary operation op on the integers such that the identity below holds for ALL integers "
            f"{', '.join(names)}.  In the identity, a*b means op(a, b).\n"
            f"Identity: {show_law(st.law)}\n"
            "Programs tried so far (score = fraction of sampled integer cases where the identity fails; 0 is best):\n"
            f"{lines}"
            "Write one new program, different from all programs above, that may score lower. Use only x, y, integer "
            "constants, + and -, an integer constant times an expression, // and % by a positive integer constant, "
            "abs(), min(), max(), comparisons, and, or, not, and conditional expressions (A if CONDITION else B).\n"
            "op(x, y) =")


# ---------------------------------------------------------------- arm loop
def run(arm: dict, states, generations: int, n: int, log=print, deadline=None, out=None):
    """Evolve all laws for one arm.  arm: {"id", "type": srand|sgp|llm, ...}."""
    rng = random.Random(int(hashlib.sha256(arm["id"].encode()).hexdigest()[:8], 16))
    model = None
    if arm["type"] == "llm":
        from src import qwen5
        model = qwen5.load(arm.get("model", "Qwen3-4B"), arm.get("adapter"))
    t0 = time.time()
    for g in range(generations):
        live = [s for s in states if s.solved is None]
        if not live or (deadline and time.time() > deadline):
            break
        if arm["type"] == "llm":
            from src import qwen5
            prompts = [prompt_int(s, int(arm.get("show", 4))) for s in live]
            outs = qwen5.generate(model, prompts, n, T=float(arm.get("temperature", 1.0)),
                                  top_p=float(arm.get("top_p", 0.95)), max_new=int(arm.get("max_new_tokens", 72)),
                                  seed=int(arm.get("seed", 0)) * 7919 + g, alphabet=MASK_CHARS,
                                  budget=int(arm.get("token_budget", 40_000)))
            for s, texts in zip(live, outs):
                s.evaluate(texts, arm["id"], g, log)
        else:
            for s in live:
                if arm["type"] == "srand" or not s.archive:
                    texts = [rand_expr(rng, rng.randint(1, 4)) for _ in range(n)]
                else:
                    parents = [c for c, _ in s.best(4)]
                    texts = []
                    for _ in range(n):
                        if rng.random() < 0.15:
                            texts.append(rand_expr(rng, rng.randint(1, 4)))
                        else:
                            try:
                                texts.append(mutate(rng, rng.choice(parents), parents))
                            except (SyntaxError, ValueError, RecursionError):
                                texts.append(rand_expr(rng, 2))
                s.evaluate(texts, arm["id"], g, log)
        if (g + 1) % 10 == 0:
            done = sum(1 for s in states if s.solved)
            bests = sorted(s.best(1)[0][1] if s.archive else 1.0 for s in states)
            log(json.dumps({"arm": arm["id"], "gen": g + 1, "solved": done, "secs": round(time.time() - t0),
                            "best_scores_q": [round(bests[0], 3), round(bests[len(bests) // 2], 3)]}))
            if out:
                Path(out).write_text(json.dumps({"arm": arm, "generations_done": g + 1, "n": n,
                                                 "laws": [s.summary() for s in states]}, indent=1))
    if out:
        Path(out).write_text(json.dumps({"arm": arm, "generations_done": g + 1 if generations else 0, "n": n,
                                         "secs": round(time.time() - t0), "laws": [s.summary() for s in states]},
                                        indent=1))
    return states
