"""Phase 8: the LoRA proposer on the labelled generalisation lattice, trained with the cone cost of E5
(research/PHASE8_CONE_CALCULUS.md; directive research/LORA_PHASE_DIRECTIVE.md).

State   s = (law L whose saturation does not end, trace F of certified failures: generalisations of L that collapse).
Menu    the lattice above L to depth 3 (p8.lattice9), every node with a certified verdict:
        V saturates with two distinct elements (certified repair), Z collapses (certified failure, an up-set),
        U undecided within the time limit.
Proposer q_theta(G | s): the adapter generates the text of G; q(a) is the probability of the text of node a.
Search  cone search: a draw above a checked or recorded collapsed node is skipped at no checker cost.
Cost    C(q; s) = E5(q) + eps / q(V):  expected checker calls plus eps per draw (D9.1: one budget).

Losses (same states, same steps):
  ce     token-mean cross-entropy of one certified repair drawn uniformly from V          (plain LoRA, T12.3)
  mass   -ln q(V)            the certified-mass loss                                      (sampling effort 1/q(V))
  cost   ln C(q; s)          the cone cost: gradient through every menu probability       (the augmentation)
  point  ln C with the effort of point memory in place of E5      } the same menu scored, the same eps term:
  list   ln C with the effort without memory, 1 / (share of V)    } they isolate what the cone structure adds
  l3     ln C - ln E[Y of the first certified artifact]   cost per settled law (Y1, Y4): the first hit is distributed
         as q on V, so E[Y] = sum_V q(v) Y(v) / q(V); Y(v) = 1 + other TRAINING laws settled by the down-cone of v
Arms of C14.1 at evaluation, one adapter: act (F shown as collapsed), facts (the same laws without the verdict),
unrel (the collapsed laws of another law), none.  Training uses act, facts and none inputs ('obstruction dropout').
I7: targets and failures are certified artifacts only; undecided nodes enter the cost only as spent checker calls.

  python -m p8.conelora9 menus                       build runs8/cone/menus_d3.json (order relation per law)
  python -m p8.conelora9 train --loss cost --out artifacts/phase8/cone_cost_s0 [--model Qwen3-0.6B --steps 150]
  python -m p8.conelora9 eval --adapter artifacts/phase8/cone_cost_s0 --name cost_s0
  python -m p8.conelora9 table
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import sys
import time

from protected.phase5.terms5 import parse_law
from p8 import common as K
from p8 import cone9

OUT = K.LAB / "runs8" / "cone"
PROMPT_ID = "p8cone-v1"
HEAD = "A magma law whose saturation does not end. Write a more general law that has a model with two elements.\n"
ARMS = ("act", "facts", "unrel", "none")


def is_test(i: str) -> bool:
    return int(hashlib.sha256(("p8cone|" + i).encode()).hexdigest(), 16) % 4 == 0


def prompt(arm: str, law: str, F: list) -> str:
    s = HEAD + f"Law: {law}\n"
    if F and arm in ("act", "unrel"):
        s += "Collapsed: " + " ; ".join(F) + "\n"
    elif F and arm == "facts":
        s += "Laws: " + " ; ".join(F) + "\n"
    return s + "General law:"


# ------------------------------------------------------------------ menus
def cmd_menus(a):
    OUT.mkdir(parents=True, exist_ok=True)
    src = K.LAB / "runs8" / "lattice" / f"pool_d{a.depth}.jsonl"
    out = []
    for line in src.read_text().splitlines():
        r = json.loads(line)
        nodes = r["nodes"]
        if not any(n["status"] == "saturates" for n in nodes):
            continue
        laws = [parse_law(n["G"]) for n in nodes]
        n = len(nodes)
        below = [[j for j in range(n) if j == i or cone9.more_general(laws[i], laws[j])] for i in range(n)]
        out.append({"id": r["id"], "law": r["law"], "test": is_test(r["id"]),
                    "G": [x["G"] for x in nodes], "depth": [x["depth"] for x in nodes],
                    "status": [x["status"] for x in nodes], "how": [x["how"] for x in nodes], "below": below})
    (OUT / f"menus_d{a.depth}.json").write_text(json.dumps({"written": K.now(), "source": str(src.name),
                                                             "source_sha256": K.sha_file(src), "menus": out}))
    print(f"menus: {len(out)} laws with a certified node ({sum(m['test'] for m in out)} held out); "
          f"nodes {sum(len(m['G']) for m in out)}; file sha256 {K.sha_file(OUT / f'menus_d{a.depth}.json')[:16]}")
    return 0


def load_menus(depth: int = 3) -> list:
    ms = json.loads((OUT / f"menus_d{depth}.json").read_text())["menus"]
    f = OUT / f"l3_dev_d{depth}.json"            # (artifact law, other pool law it settles) pairs of p8.cone9 l3
    cover = {}
    if f.exists():
        for p in json.loads(f.read_text())["pairs"]:
            cover.setdefault(p["G"], set()).add(p["settles"])
    for m in ms:
        n = len(m["G"])
        # yield of a certified node: the law itself plus the OTHER pool laws its down-cone settles (Y1); Ytrain counts
        # training laws only, so that no held-out law enters a training weight
        m["Y"] = [1 + len(cover.get(g, set()) - {m["id"]}) for g in m["G"]]
        m["Ytrain"] = [1 + sum(1 for j in cover.get(g, set()) if j != m["id"] and not is_test(j)) for g in m["G"]]
        m["V"] = [i for i in range(n) if m["status"][i] == "saturates"]
        m["Z"] = [i for i in range(n) if m["status"][i] == "collapses"]
        m["U"] = [i for i in range(n) if m["status"][i] == "open"]
        m["Zc"] = [i for i in m["Z"] if m["how"][i] == "checked"]            # failures a search can actually meet
        above = [[] for _ in range(n)]
        for i in range(n):
            for j in m["below"][i]:
                above[j].append(i)
        m["above"] = above
    return ms


def draw_trace(m: dict, rng, k=None) -> list:
    """a trace: k certified failures of the law (collapsed nodes that a search checked), none above another"""
    if k is None:
        k = rng.choice([0, 1, 1, 2, 2, 3])
    pool = list(m["Zc"])
    rng.shuffle(pool)
    F = []
    for i in pool:
        if len(F) >= k:
            break
        if not any(i in m["above"][f] or f in m["above"][i] for f in F):
            F.append(i)
    return F


def pruned_by(m: dict, F: list) -> set:
    out = set()
    for f in F:
        out.update(m["above"][f])
    return out


# ------------------------------------------------------------------ the cost of E5 (python floats, for evaluation)
def cost_terms(q: list, m: dict, pruned: set, mode: str = "cones") -> dict:
    """closed forms for the live part of the menu (q: probabilities of the nodes, any scale for the ratio part)."""
    live = [i for i in range(len(q)) if i not in pruned]
    V = [i for i in m["V"] if i not in pruned]
    QV = sum(q[i] for i in V)
    if QV <= 0:
        return {"calls": math.inf, "QV": 0.0}
    Zs = set(m["Z"]) - pruned
    Vs = set(V)
    calls = 1.0
    parts = {"U": 0.0, "Zmin": 0.0, "Zprot": 0.0}     # where the expected failed calls come from
    for a in live:
        if a in Zs:
            lower = [b for b in m["below"][a] if b in Zs]
            d = sum(q[b] for b in lower) if mode == "cones" else q[a]
            t = q[a] / (QV + d)
            calls += t
            parts["Zmin" if len(lower) == 1 else "Zprot"] += t
        elif a not in Vs:
            t = q[a] / (q[a] + QV)
            calls += t
            parts["U"] += t
    tot = sum(q[i] for i in live)
    return {"calls": calls, "QV": QV, "parts": parts,
            "share": {"V": QV / tot, "U": sum(q[i] for i in live if i not in Zs and i not in Vs) / tot,
                      "Zmin": sum(q[a] for a in Zs if sum(1 for b in m["below"][a] if b in Zs) == 1) / tot,
                      "Zprot": sum(q[a] for a in Zs if sum(1 for b in m["below"][a] if b in Zs) > 1) / tot}}


def simulate_calls(q: list, m: dict, pruned: set, rng, trials: int, budget: int) -> tuple:
    """(mean checker calls, share of searches that succeed within `budget` calls); order of first draws by clocks"""
    live = [i for i in range(len(q)) if i not in pruned and q[i] > 0]
    Vs, Zs = set(m["V"]), set(m["Z"])
    tot, ok = 0, 0
    for _ in range(trials):
        order = sorted(live, key=lambda i: rng.expovariate(q[i]))
        dead, calls = set(), 0
        for a in order:
            if a in dead:
                continue
            calls += 1
            if a in Vs:
                break
            if a in Zs:
                dead.update(m["above"][a])
        tot += calls
        ok += calls <= budget
    return tot / trials, ok / trials


# ------------------------------------------------------------------ scoring and training
def seq_logprob(m, pairs, grad: bool):
    """log q of each target given its prompt: tensor [n] (sum over the target tokens)."""
    import torch
    import torch.nn.functional as Fn
    dev = next(m.parameters()).device
    n = len(pairs)
    L = max(len(p) + len(t) for p, t in pairs)
    ids = torch.full((n, L), m.pad, dtype=torch.long, device=dev)
    lab = torch.full((n, L), -100, dtype=torch.long, device=dev)
    att = torch.zeros((n, L), dtype=torch.bool, device=dev)
    for i, (p, t) in enumerate(pairs):
        x = p + t
        ids[i, :len(x)] = torch.tensor(x, device=dev)
        lab[i, len(p):len(x)] = torch.tensor(t, device=dev)
        att[i, :len(x)] = True
    pos = torch.arange(L, device=dev)[None].expand(n, L)
    causal = torch.ones(L, L, dtype=torch.bool, device=dev).tril()
    mask = (causal[None] & att[:, None, :]) | torch.eye(L, dtype=torch.bool, device=dev)[None]
    with torch.set_grad_enabled(grad):
        h = m.hidden(ids, pos, mask[:, None], ckpt=grad)[:, :-1]
        tgt = lab[:, 1:]
        sel = tgt != -100
        ce = Fn.cross_entropy(m.logits(h[sel]).float(), tgt[sel], reduction="none")
        row = torch.nonzero(sel)[:, 0]
        return torch.zeros(n, device=dev, dtype=ce.dtype).index_add_(0, row, -ce)


def menu_logprob(m, enc_prompt, enc_targets, idx, grad, chunk=96):
    import torch
    out = []
    for c0 in range(0, len(idx), chunk):
        part = idx[c0:c0 + chunk]
        out.append(seq_logprob(m, [(enc_prompt, enc_targets[i]) for i in part], grad))
    return torch.cat(out)


def state_loss(model, mn, enc_t, arm, F, loss, eps, rng, prefilter=True):
    """the loss of one state; returns (loss tensor, info).  prefilter: in an act state the cones of the trace are
    skipped by the search system (free).  With prefilter False the adapter itself has to keep its mass off the cones
    of the failures it is shown: it must learn the cone lemma from the text of the trace."""
    import torch
    pr = prompt(arm, mn["law"], [mn["G"][f] for f in F])
    ep = model.encode(pr)
    pruned = pruned_by(mn, F) if (arm == "act" and prefilter) else set()
    V = [i for i in mn["V"] if i not in pruned]
    if not V:
        return None, {}
    if loss == "ce":
        t = rng.choice(V)
        lp = seq_logprob(model, [(ep, enc_t[t])], True)
        return -lp[0] / len(enc_t[t]), {"n_seq": 1}
    if loss == "mass":
        lp = menu_logprob(model, ep, enc_t, V, True).double()
        return -torch.logsumexp(lp, 0), {"n_seq": len(V)}
    live = [i for i in range(len(mn["G"])) if i not in pruned]
    lp = menu_logprob(model, ep, enc_t, live, True).double()
    w = torch.softmax(lp, 0)
    pos = {i: k for k, i in enumerate(live)}
    vi = torch.tensor([pos[i] for i in V], device=lp.device)
    QV = w[vi].sum()
    calls = torch.ones((), dtype=torch.float64, device=lp.device)
    Zs = [i for i in mn["Z"] if i not in pruned]
    Us = [i for i in mn["U"] if i not in pruned]
    if loss == "list":                              # the same menu, effort without memory: 1 / (certified share)
        calls = 1.0 / QV
        Zs, Us = [], []
    if Zs:
        zi = torch.tensor([pos[i] for i in Zs], device=lp.device)
        wz = w[zi]
        if loss == "point":                         # memory of tried candidates, no cone inference
            calls = calls + (wz / (QV + wz)).sum()
        else:
            zset = set(Zs)
            B = torch.zeros((len(Zs), len(Zs)), dtype=torch.float64, device=lp.device)
            zpos = {i: k for k, i in enumerate(Zs)}
            for i in Zs:
                for b in mn["below"][i]:
                    if b in zset:
                        B[zpos[i], zpos[b]] = 1.0
            calls = calls + (wz / (QV + B @ wz)).sum()
    if Us:
        wu = w[torch.tensor([pos[i] for i in Us], device=lp.device)]
        calls = calls + (wu / (wu + QV)).sum()
    logQ = torch.logsumexp(lp[vi], 0)
    cost = calls + eps * torch.exp(-logQ)
    out = torch.log(cost)
    if loss == "l3":                                # cost per unit of expected yield of the first certified artifact:
        y = torch.tensor([float(mn["Ytrain"][i]) for i in V], dtype=torch.float64, device=lp.device)
        out = out - torch.log((w[vi] * y).sum() / QV)      # E[Y of the first hit] = sum_V q(v) Y(v) / q(V)
    return out, {"n_seq": len(live), "calls": float(calls.detach()), "QV": float(torch.exp(logQ).detach())}


def cmd_train(a):
    import torch
    from src.qwen5 import Qwen3
    from p8.lora8b import lr_at
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    out = K.LAB / a.out
    out.mkdir(parents=True, exist_ok=True)
    menus = [m for m in load_menus(a.depth) if not m["test"]]
    torch.manual_seed(a.seed)
    K.high_priority()
    model = Qwen3(a.model, torch.bfloat16)
    model.add_lora(a.r, 2 * a.r, 0.05)
    model.train()
    enc = {m["id"]: [model.encode(" " + g + "\n") for g in m["G"]] for m in menus}
    cfg = {"prompt": PROMPT_ID, "model": a.model, "loss": a.loss, "eps": a.eps, "prefilter": a.prefilter, "steps": a.steps,
           "states": a.states, "lr": a.lr,
           "seed": a.seed, "r": a.r, "train_laws": len(menus), "depth": a.depth, "started": K.now(),
           "menus_sha256": K.sha_file(OUT / f"menus_d{a.depth}.json"), "code_sha256": K.sha_file(K.LAB / "p8" / "conelora9.py")}
    (out / "train_cfg.json").write_text(json.dumps(cfg, indent=1))
    params = [p for p in model.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=a.lr, weight_decay=0.0)
    rng = random.Random(a.seed)            # the same stream of states for every loss
    hist, t0, n_seq = [], time.time(), 0
    for step in range(a.steps):
        for g in opt.param_groups:
            g["lr"] = lr_at(step, a.steps, a.lr)
        lv = 0.0
        for _ in range(a.states):
            mn = rng.choice(menus)
            arm = rng.choice(["act", "act", "act", "facts", "none"])
            F = draw_trace(mn, rng)
            sub = random.Random(rng.random())
            ls, info = state_loss(model, mn, enc[mn["id"]], arm, F, a.loss, a.eps, sub, bool(a.prefilter))
            if ls is None:
                continue
            (ls / a.states).backward()
            lv += float(ls.detach()) / a.states
            n_seq += info.get("n_seq", 0)
        if not math.isfinite(lv):
            K.log(f"non-finite loss at step {step + 1}: stopped")
            return 3
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        opt.zero_grad(set_to_none=True)
        hist.append(lv)
        if (step + 1) % 25 == 0:
            K.log(json.dumps({"step": step + 1, "loss_last25": round(sum(hist[-25:]) / 25, 4), "secs": round(time.time() - t0, 1),
                              "sequences": n_seq, "vram_gb": round(torch.cuda.max_memory_allocated() / 2 ** 30, 2)}))
        if (step + 1) % 10 == 0 and not K.on_ac():
            K.log("on battery: stopping")
            return 2
    st = model.lora_state()
    st["__meta__"] = {"r": a.r, "alpha": 2 * a.r, "model": a.model}
    torch.save(st, out / "lora.pt")
    info = dict(cfg, finished=K.now(), seconds=round(time.time() - t0, 1), sequences=n_seq,
                loss_first25=sum(hist[:25]) / max(1, min(25, len(hist))), loss_last25=sum(hist[-25:]) / max(1, min(25, len(hist))),
                lora_sha256=K.sha_file(out / "lora.pt"))
    (out / "train_info.json").write_text(json.dumps(info, indent=1))
    K.log(json.dumps(info))
    return 0


# ------------------------------------------------------------------ evaluation on the held-out laws
def cmd_eval(a):
    import torch
    from src import qwen5
    menus_all = load_menus(a.depth)
    test = [m for m in menus_all if m["test"]]
    train = [m for m in menus_all if not m["test"]]
    K.high_priority()
    model = qwen5.load(a.model, str(K.LAB / a.adapter) if a.adapter not in (None, "none") else None)
    model.eval()
    rows = []
    t0 = time.time()
    for mn in test:
        enc_t = [model.encode(" " + g + "\n") for g in mn["G"]]
        n = len(mn["G"])
        rng = random.Random(f"eval|{mn['id']}")
        traces = [[]] + [draw_trace(mn, rng, k) for k in (1, 2, 3)]
        for ti, F in enumerate(traces):
            if ti and not F:
                continue
            other = rng.choice(train)
            Fo = draw_trace(other, rng, max(1, len(F)))
            lps = {}
            for arm in ARMS:
                Ftexts = [other["G"][f] for f in Fo] if arm == "unrel" else [mn["G"][f] for f in F]
                if arm != "none" and not Ftexts:
                    lps[arm] = None
                    continue
                ep = model.encode(prompt(arm, mn["law"], Ftexts))
                lps[arm] = menu_logprob(model, ep, enc_t, list(range(n)), False).double().tolist()
            for arm in ARMS:
                if lps[arm] is None:
                    lps[arm] = lps["none"]
            pF = pruned_by(mn, F)
            rec = {"id": mn["id"], "trace": len(F), "n": n, "nV": len(mn["V"]), "pruned_by_F": len(pF)}
            for arm in ARMS:
                q = [math.exp(x) for x in lps[arm]]
                rec[f"mass_{arm}"] = sum(q)                                       # mass on the menu (rest: other text)
                rec[f"QV_{arm}"] = sum(q[i] for i in mn["V"])
                # expected yield of the first certified artifact found (the first hit is distributed as q on V)
                rec[f"EY_{arm}"] = sum(q[i] * mn["Y"][i] for i in mn["V"]) / max(rec[f"QV_{arm}"], 1e-300)
                # (1) the arm as a system: only act knows that F failed and may prune its cones
                ct = cost_terms(q, mn, pF if arm == "act" else set(), "cones")
                rec[f"calls_{arm}"] = ct["calls"]
                if arm == "act" and "parts" in ct:
                    rec["parts_act"], rec["share_act"] = ct["parts"], ct["share"]
                # (2) the same filter for every arm: what the proposer adds beyond the filter
                rec[f"callsF_{arm}"] = cost_terms(q, mn, pF, "cones")["calls"]
                # (3) memory of points only
                rec[f"callsP_{arm}"] = cost_terms(q, mn, set(), "points")["calls"]
                # (4) cone search, but the record of the trace is given to NO arm's search system: only the adapter
                #     can make use of the trace it is shown (it must keep its mass off the cones of the trace itself)
                rec[f"callsN_{arm}"] = cost_terms(q, mn, set(), "cones")["calls"]
                rec[f"onF_{arm}"] = sum(q[i] for i in pF) / max(sum(q), 1e-300)        # share of menu mass in the cones of F
            if a.sim:
                srng = random.Random(f"sim|{mn['id']}|{ti}")
                q = [math.exp(x) for x in lps["act"]]
                rec["sim_act"], rec["succ_act"] = simulate_calls(q, mn, pF, srng, a.sim, a.budget)
                q = [math.exp(x) for x in lps["none"]]
                rec["sim_none"], rec["succ_none"] = simulate_calls(q, mn, set(), srng, a.sim, a.budget)
            rows.append(rec)
    res = {"adapter": a.adapter, "model": a.model, "written": K.now(), "seconds": round(time.time() - t0, 1),
           "test_laws": len(test), "states": len(rows), "rows": rows}
    (OUT / f"eval_{a.name}.json").write_text(json.dumps(res))
    print_summary(a.name, res)
    return 0


def _mean(xs):
    xs = [x for x in xs if x is not None and math.isfinite(x)]
    return sum(xs) / max(1, len(xs))


def print_summary(name, res):
    rows = res["rows"]
    tr = [r for r in rows if r["trace"] > 0]
    print(f"{name}: {res['test_laws']} held-out laws, {len(rows)} states ({len(tr)} with a trace)")
    print("   expected checker calls (closed form E5), states with a trace:")
    for key, label in (("calls", "arm as a system (only act prunes the cones of F)"), ("callsF", "same cone filter in every arm"),
                       ("callsN", "cone search, record of F given to no arm"), ("callsP", "memory of points only, no filter")):
        if f"{key}_act" in rows[0]:
            print(f"     {label:<52}" + "  ".join(f"{arm} {_mean([r[f'{key}_{arm}'] for r in tr]):.3f}" for arm in ARMS))
    if tr and "parts_act" in tr[0]:
        print("   act, failed calls by source (E5 terms):               " + "  ".join(
            f"{k} {_mean([r['parts_act'][k] for r in tr]):.3f}" for k in ("U", "Zmin", "Zprot"))
            + "   share of live menu mass: " + "  ".join(f"{k} {_mean([r['share_act'][k] for r in tr]):.3f}" for k in ("V", "U", "Zmin", "Zprot")))
    if "onF_act" in rows[0]:
        print("   share of menu mass inside the cones of the trace:     " + "  ".join(f"{arm} {_mean([r[f'onF_{arm}'] for r in tr]):.3f}" for arm in ARMS))
    print("   certified mass q(V):                                  " + "  ".join(f"{arm} {_mean([r[f'QV_{arm}'] for r in tr]):.3f}" for arm in ARMS))
    print("   mean log effort ln(calls), same filter:               " + "  ".join(f"{arm} {_mean([math.log(r[f'callsF_{arm}']) for r in tr]):.4f}" for arm in ARMS))
    if "EY_act" in rows[0]:
        print("   laws settled by the first certified artifact (E[Y]):  " + "  ".join(f"{arm} {_mean([r[f'EY_{arm}'] for r in tr]):.3f}" for arm in ARMS)
              + f"   per checker call (act): {_mean([r['EY_act'] / r['calls_act'] for r in tr]):.3f}")
    e0 = [r for r in rows if r["trace"] == 0]
    print(f"   states without a trace ({len(e0)}): calls {_mean([r['calls_none'] for r in e0]):.3f}, q(V) {_mean([r['QV_none'] for r in e0]):.3f}, "
          f"mass on the menu {_mean([r['mass_none'] for r in e0]):.3f}")
    if "sim_act" in rows[0]:
        d = [r["sim_act"] - r["calls_act"] for r in rows]
        print(f"   simulated cone search against the closed form (act): mean difference {_mean(d):+.4f} calls; "
              f"success within the budget: act {_mean([r['succ_act'] for r in tr]):.3f}, none {_mean([r['succ_none'] for r in tr]):.3f}")


def cmd_table(a):
    for f in sorted(OUT.glob("eval_*.json")):
        print_summary(f.stem[5:], json.loads(f.read_text()))
    return 0


def cmd_compare(a):
    """paired comparison of adapters on the same held-out states (states with a trace): mean expected checker calls
    of cone search (act, with the cone filter) per run, and for each pair 'x:y' of losses the difference x - y with a
    bootstrap interval over LAWS (the states of one law move together) and seeds pooled."""
    key = a.key
    runs = {}
    for f in sorted(OUT.glob("eval_*.json")):
        name = f.stem[5:]
        d, count = {}, {}
        for r in json.loads(f.read_text())["rows"]:          # the rows of a law come in the same order in every file
            n = count.get(r["id"], 0)
            count[r["id"]] = n + 1
            if r["trace"] > 0 and key in r:
                d[(r["id"], n)] = r[key]
        if d:
            runs[name] = d
    print(f"metric {key}: mean over the held-out states with a trace")
    by_loss = {}
    for name, d in sorted(runs.items()):
        loss, _, seed = name.rpartition("_s")
        print(f"   {name:<14} {sum(d.values()) / len(d):.4f}   ({len(d)} states)")
        if loss:
            by_loss.setdefault(loss, {})[seed] = d
    for loss, ds in sorted(by_loss.items()):
        ms = [sum(d.values()) / len(d) for d in ds.values()]
        sd = (sum((x - sum(ms) / len(ms)) ** 2 for x in ms) / max(1, len(ms) - 1)) ** 0.5
        print(f"   {loss:<8} seeds {sorted(ds)}: mean {sum(ms) / len(ms):.4f}, sd over seeds {sd:.4f}")
    rng = random.Random(0)
    for pair in [p for p in a.pairs.split(",") if p]:
        x, y = pair.split(":")
        seeds = sorted(set(by_loss.get(x, {})) & set(by_loss.get(y, {})))
        if not seeds:
            continue
        per_law = {}
        for s in seeds:
            dx, dy = by_loss[x][s], by_loss[y][s]
            for k in dx:
                if k in dy:
                    per_law.setdefault(k[0], []).append(dx[k] - dy[k])
        laws = sorted(per_law)
        diffs = [v for i in laws for v in per_law[i]]
        mean = sum(diffs) / len(diffs)
        boots = []
        for _ in range(4000):
            vals = [v for i in (rng.choice(laws) for _ in laws) for v in per_law[i]]
            boots.append(sum(vals) / len(vals))
        boots.sort()
        base = [by_loss[y][s][k] for s in seeds for k in by_loss[y][s]]
        print(f"   {x} - {y}, seeds {seeds}: {mean:+.4f} calls ({mean / (sum(base) / len(base)):+.1%}), "
              f"bootstrap 95 % interval over laws [{boots[100]:+.4f}, {boots[3899]:+.4f}], {len(laws)} laws, {len(diffs)} paired states")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["menus", "train", "eval", "table", "compare"])
    ap.add_argument("--key", default="calls_act", help="compare: the per-state metric")
    ap.add_argument("--pairs", default="cost:ce,cost:mass,cost:point,cost:list,point:list,mass:ce,l3:cost")
    ap.add_argument("--depth", type=int, default=3)
    ap.add_argument("--model", default="Qwen3-0.6B")
    ap.add_argument("--loss", default="cost", choices=["ce", "mass", "list", "point", "cost", "l3"])
    ap.add_argument("--eps", type=float, default=0.1, help="cost of one draw in checker calls")
    ap.add_argument("--prefilter", type=int, default=1, help="train: 1 = the cones of the trace are free in act states")
    ap.add_argument("--steps", type=int, default=150)
    ap.add_argument("--states", type=int, default=2, help="states per step")
    ap.add_argument("--lr", type=float, default=2e-4)
    ap.add_argument("--r", type=int, default=32)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", default=None)
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--name", default="x")
    ap.add_argument("--sim", type=int, default=300)
    ap.add_argument("--budget", type=int, default=2)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
