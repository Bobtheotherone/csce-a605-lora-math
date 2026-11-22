"""Phase 8 (2026-11-22): the gates P30 and P31 of research/PHASE8_COVERAGE_OBJECTIVE.md ('Model 2' of the user's
test of 2026-11-22) and the comparison of its sampling rule with plain sampling of the same certified rows (P38).

Family C4 of that file.  Alphabet A = {0,1,2,3}; a "law" is a word c in A^k (k = 24); coupling
J(x,y) = floor(y/2) xor (x mod 2)(y mod 2); the certified objects of c are the two masks
    V(c) = { t in {0,1}^k : t_j xor t_{j-1} = J(c_{j-1}, c_j) } = { t0(c), t1(c) },   t1 = complement of t0.
The exact checker is `valid_pair`.  32 random training words (seed 0), 500 held-out words (seed 1).

  controls   P30 (CPU): per-node tabular rankers on (j, c_{j-1}, c_j, c_{j+1}) (bound 0.125 on the mean valid mass),
             retrieval of training masks (expected 0 words), the tabular sequential control "AR-LOGREG".
  adapter    P31 / P38 (laptop GPU, lab/src/qwen5.py runtime): a LoRA on a Qwen3 model, three training arms on the
             SAME certified rows and the same number of steps:
               uniform  plain sampling of the 64 rows (both objects of every word);
               eq       the rule of section 7 of the objective file: rows are resampled every round with weight
                        N (1 - Q_L)^(N-1) q_t(p|L), N = 4, Q_L = q_t(t0|L) + q_t(t1|L) from a scoring pass;
               single   one object per word (t0, the mask whose first bit is 0): the "first-hit" training set.
             Two text formats: `after` (the word, then the mask: the shape of a real proposal) and `alt`
             (letter and bit alternate).  Only the bit tokens are scored, each renormalised over {0, 1}, so
             q(.|c) is a distribution on {0,1}^k (the convention of p8/maskranker.py).
             Evaluation on the held-out words: exact valid mass q(t0|c) + q(t1|c) by teacher forcing on all 500,
             and the four most probable masks by beam search (width 4) on the first 200: "valid within 2", "both
             objects within 4".  (11:25: the first version, width 8 on 500 words, was stopped: too slow next to
             another GPU job; no result of it was read.)
Outputs: runs8/objective/covfam/*.json (settings, loss curve, per-word proposals and masses).
Nothing here touches a law of the lab: the family is synthetic (rule A1 does not arise).

  python -m p8.covfam controls
  python -m p8.covfam adapter --arms uniform,eq,single --fmts after,alt [--model Qwen3-0.6B] [--steps 300]
  python -m p8.covfam table
"""
from __future__ import annotations

import argparse
import json
import math
import random
import sys
import time

from p8 import common as K

OUT = K.LAB / "runs8" / "objective" / "covfam"
A = (0, 1, 2, 3)
K_LEN = 24
N_DRAWS = 4
BEAM_WORDS = 200         # beam search (width 4) on the first 200 held-out words; exact masses on all 500


def J(x: int, y: int) -> int:
    return (y // 2) ^ ((x % 2) * (y % 2))


def valid_pair(c):
    t = [0]
    for j in range(1, len(c)):
        t.append(t[-1] ^ J(c[j - 1], c[j]))
    t0 = tuple(t)
    return t0, tuple(1 - b for b in t0)


def words(n: int, seed: int, k: int = K_LEN, exclude=()):
    rng = random.Random(seed)
    out, seen = [], set(exclude)
    while len(out) < n:
        c = tuple(rng.choice(A) for _ in range(k))
        if c not in seen:
            seen.add(c)
            out.append(c)
    return out


TRAIN = words(32, 0)
HELD = words(500, 1, exclude=TRAIN)


def metrics(props: list, held: list) -> dict:
    """props[i] = masks of word i in decreasing probability."""
    w2 = b4 = g1 = 0
    for c, ps in zip(held, props):
        v = set(valid_pair(c))
        g1 += ps[0] in v
        w2 += any(p in v for p in ps[:2])
        b4 += len(v & set(ps[:4])) == 2
    n = len(held)
    return {"n": n, "valid_at_1": g1 / n, "valid_within_2": w2 / n, "both_within_4": b4 / n}


def beam(next_lp, k: int, width: int = 8) -> list:
    """Most probable sequences of a causal model given by next_lp(prefix) -> (log p0, log p1)."""
    cur = [((), 0.0)]
    for _ in range(k):
        nxt = []
        for pre, s in cur:
            l0, l1 = next_lp(pre)
            nxt.append((pre + (0,), s + l0))
            nxt.append((pre + (1,), s + l1))
        nxt.sort(key=lambda z: -z[1])
        cur = nxt[:width]
    return cur


# ------------------------------------------------------------------------------------------------ P30 controls

def cmd_controls(a):
    rows_both = [(c, t) for c in TRAIN for t in valid_pair(c)]
    rows_one = [(c, valid_pair(c)[0]) for c in TRAIN]
    res = {"written": K.now(), "k": K_LEN, "train_words": len(TRAIN), "held_words": len(HELD)}

    def per_node(rows, with_pos, smooth):
        cnt = {}

        def cell(c, j):
            f = (c[j - 1] if j else -1, c[j], c[j + 1] if j + 1 < len(c) else -1)
            return (j,) + f if with_pos else f

        for c, t in rows:
            for j in range(len(c)):
                cnt.setdefault(cell(c, j), [0, 0])[t[j]] += 1
        mass = 0.0
        for c in HELD:
            for t in valid_pair(c):
                lp = 0.0
                for j in range(len(c)):
                    n0, n1 = cnt.get(cell(c, j), (0, 0))
                    lp += math.log(((n1 if t[j] else n0) + smooth) / (n0 + n1 + 2 * smooth))
                mass += math.exp(lp)
        return mass / len(HELD)

    best = 0.0
    for name, rows in (("both objects", rows_both), ("one object", rows_one)):
        for with_pos in (True, False):
            for smooth in (0.5, 0.01):
                v = per_node(rows, with_pos, smooth)
                res[f"per_node|{name}|pos={with_pos}|smooth={smooth}"] = v
                best = max(best, v)
    res["per_node_best_mean_valid_mass"] = best
    res["per_node_bound"] = 2.0 ** -(K_LEN // 7)
    pool = {t for c in TRAIN for t in valid_pair(c)}
    res["retrieval_words_settled"] = sum(1 for c in HELD if set(valid_pair(c)) & pool)
    # tabular sequential control: K(t_j | t_{j-1}, c_{j-1}, c_j), pi(t_1)
    for name, rows in (("both objects", rows_both), ("one object", rows_one)):
        cnt, pi = {}, [0.1, 0.1]
        for c, t in rows:
            pi[t[0]] += 1
            for j in range(1, len(c)):
                cnt.setdefault((t[j - 1], c[j - 1], c[j]), [0.1, 0.1])[t[j]] += 1

        props, mass = [], 0.0
        for c in HELD:
            def nlp(pre, c=c):
                j = len(pre)
                n0, n1 = pi if j == 0 else cnt.get((pre[-1], c[j - 1], c[j]), (0.1, 0.1))
                return math.log(n0 / (n0 + n1)), math.log(n1 / (n0 + n1))

            bs = beam(nlp, len(c))
            props.append([p for p, _ in bs])
            for t in valid_pair(c):
                lp = 0.0
                for j in range(len(c)):
                    lp += nlp(t[:j])[t[j]]
                mass += math.exp(lp)
        res[f"ar_tabular|{name}"] = dict(metrics(props, HELD), mean_valid_mass=mass / len(HELD),
                                         cells_seen=len(cnt))
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "controls.json").write_text(json.dumps(res, indent=1))
    print(json.dumps(res, indent=1))
    return 0


# ------------------------------------------------------------------------------------------------ the adapter

class Render:
    def __init__(self, m, fmt: str):
        enc = m.encode
        self.fmt = fmt
        self.D = []
        sp = None
        for dg in "0123":
            z = enc(" " + dg)
            assert len(z) == 2 and (sp is None or z[0] == sp), (dg, z)
            sp = z[0]
            self.D.append(z[1])
        self.SP = sp
        nl = enc("\n")
        assert len(nl) == 1
        self.NL = nl[0]
        self.head, self.mid, self.pairs = enc("Word:"), enc("\nMask:"), enc("Pairs:")

    def seq(self, c, t):
        """(ids, positions of the bit tokens).  Every sequence of one format has the same length."""
        dec = []
        if self.fmt == "after":
            ids = list(self.head)
            for x in c:
                ids += [self.SP, self.D[x]]
            ids += self.mid
            for b in t:
                ids.append(self.SP)
                dec.append(len(ids))
                ids.append(self.D[b])
        else:
            ids = list(self.pairs)
            for x, b in zip(c, t):
                ids += [self.SP, self.D[x], self.SP]
                dec.append(len(ids))
                ids += [self.D[b], self.NL]
        return ids, dec


class Runner:
    def __init__(self, model: str, fmt: str, r: int, seed: int):
        import torch
        from src import qwen5
        self.torch = torch
        torch.manual_seed(seed)
        self.m = qwen5.Qwen3(model, torch.bfloat16)
        if r:
            self.m.add_lora(r, 2 * r, 0.05)
        self.R = Render(self.m, fmt)
        _, dec = self.R.seq(TRAIN[0], valid_pair(TRAIN[0])[0])
        self.dec = torch.tensor(dec, device="cuda")
        self.T = len(self.R.seq(TRAIN[0], valid_pair(TRAIN[0])[0])[0])
        self.causal = torch.ones(self.T, self.T, dtype=torch.bool, device="cuda").tril()[None, None]
        self.cand = torch.tensor([self.R.D[0], self.R.D[1]], device="cuda")

    def bit_logp(self, ids):
        """[B, k, 2] log-probabilities of the two bit tokens at every decision of the id tensor [B, T]."""
        torch = self.torch
        B = ids.shape[0]
        pos = torch.arange(self.T, device="cuda")[None].expand(B, self.T)
        h = self.m.hidden(ids, pos, self.causal)
        hb = h[:, self.dec - 1].float()
        W = self.m.lm[self.cand].float()
        return (hb @ W.t()).log_softmax(-1)

    def ids_of(self, rows):
        return self.torch.tensor([self.R.seq(c, t)[0] for c, t in rows], dtype=self.torch.long, device="cuda")

    def logq(self, rows, chunk=250, with_acc=False):
        """log q(t|c) of every row (no gradient); with_acc: also the number of bits j >= 2 whose more probable value
        (teacher forcing) is the row's bit."""
        torch = self.torch
        out, acc = [], []
        with torch.no_grad():
            for s in range(0, len(rows), chunk):
                part = rows[s:s + chunk]
                lp = self.bit_logp(self.ids_of(part))
                bits = torch.tensor([t for _, t in part], device="cuda")
                out.append(lp.gather(2, bits[:, :, None]).squeeze(2).sum(1))
                acc.append((lp.argmax(-1) == bits)[:, 1:].sum(1))
        lq = torch.cat(out).double().cpu().tolist()
        return (lq, torch.cat(acc).cpu().tolist()) if with_acc else lq

    def beam(self, ws, width=4, chunk=128):
        """The `width` most probable masks of every word, in decreasing probability."""
        torch = self.torch
        k = len(ws[0])
        res = []
        dtok = self.cand
        with torch.no_grad():
            for s in range(0, len(ws), chunk):
                part = ws[s:s + chunk]
                Wn = len(part)
                base = self.ids_of([(c, (0,) * k) for c in part])                       # [Wn, T]
                pre = torch.zeros(Wn, width, k, dtype=torch.long, device="cuda")
                score = torch.full((Wn, width), -1e30, device="cuda")
                score[:, 0] = 0.0
                for j in range(k):
                    ids = base[:, None, :].repeat(1, width, 1)
                    ids[:, :, self.dec] = dtok[pre]
                    lp = self.bit_logp(ids.view(Wn * width, self.T))[:, j].view(Wn, width, 2)
                    cand = (score[:, :, None] + lp).view(Wn, width * 2)
                    top, ix = cand.topk(width, dim=1)
                    par, bit = ix // 2, ix % 2
                    pre = pre.gather(1, par[:, :, None].expand(Wn, width, k)).clone()
                    pre[:, :, j] = bit
                    score = top
                for i in range(Wn):
                    res.append([tuple(pre[i, b].tolist()) for b in range(width)])
        return res

    def evaluate(self, held, full=True):
        v = [valid_pair(c) for c in held]
        l0, a0 = self.logq([(c, p[0]) for c, p in zip(held, v)], with_acc=True)
        l1, a1 = self.logq([(c, p[1]) for c, p in zip(held, v)], with_acc=True)
        mass = [math.exp(a) + math.exp(b) for a, b in zip(l0, l1)]
        k = len(held[0])
        out = {"mean_valid_mass": sum(mass) / len(mass),
               "mean_min_object_mass": sum(min(math.exp(a), math.exp(b)) for a, b in zip(l0, l1)) / len(mass),
               "mean_coverage_4": sum((1 - (1 - math.exp(a)) ** N_DRAWS) + (1 - (1 - math.exp(b)) ** N_DRAWS)
                                      for a, b in zip(l0, l1)) / len(mass),
               "bit_accuracy": (sum(a0) + sum(a1)) / (2 * len(held) * (k - 1)),
               # max valid mass > 1/3 puts a valid mask among the two most probable: a bound that needs no search
               "frac_max_mass_over_third": sum(max(math.exp(a), math.exp(b)) > 1 / 3 for a, b in zip(l0, l1)) / len(mass)}
        props = None
        if full:
            sub = held[:BEAM_WORDS]
            props = self.beam(sub)
            out.update(metrics(props, sub))
        return out, mass, props


def train_arm(model, fmt, arm, steps, batch, lr, r, seed, round_steps):
    import torch
    t0 = time.time()
    Rn = Runner(model, fmt, r, seed)
    rng = random.Random(seed)
    rows = [(c, t) for c in TRAIN for t in valid_pair(c)]
    if arm == "single":
        rows = [(c, valid_pair(c)[0]) for c in TRAIN]
    law_of = [TRAIN.index(c) for c, _ in rows]
    params = [p for p in Rn.m.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=lr, weight_decay=0.0)
    hist, curve, order, wlog = [], [], [], []
    sub = HELD[:100]
    weights = None
    for step in range(steps):
        if step % 60 == 0:
            Rn.m.eval()
            e, _, _ = Rn.evaluate(sub, full=False)
            curve.append({"step": step, **e})
            K.log(f"  [{arm}/{fmt}] step {step}: held-out(100) mean valid mass {e['mean_valid_mass']:.4f} "
                  f"coverage@4 {e['mean_coverage_4']:.3f}")
        if arm == "eq" and step % round_steps == 0:
            Rn.m.eval()
            lq = Rn.logq(rows)
            Q = {}
            for i, v in enumerate(lq):
                Q[law_of[i]] = Q.get(law_of[i], 0.0) + math.exp(v)
            weights = [N_DRAWS * max(0.0, 1.0 - min(1.0, Q[law_of[i]])) ** (N_DRAWS - 1) * math.exp(v)
                       for i, v in enumerate(lq)]
            tot = sum(weights)
            if tot <= 0:
                weights = [1.0] * len(rows)
                tot = float(len(rows))
            weights = [w / tot for w in weights]
            eff = 1.0 / sum(w * w for w in weights)
            wlog.append({"step": step, "effective_rows": eff, "max_weight": max(weights),
                         "mean_Q_train": sum(Q.values()) / len(Q)})
        Rn.m.train()
        lr_t = lr * min(1.0, (step + 1) / 10) * 0.5 * (1 + math.cos(math.pi * step / steps))
        for g in opt.param_groups:
            g["lr"] = lr_t
        if arm == "eq":
            idx = rng.choices(range(len(rows)), weights=weights, k=batch)
        else:
            if len(order) < batch:
                order = list(range(len(rows)))
                rng.shuffle(order)
            idx, order = order[:batch], order[batch:]
        part = [rows[i] for i in idx]
        lp = Rn.bit_logp(Rn.ids_of(part))
        bits = torch.tensor([t for _, t in part], device="cuda")
        loss = -lp.gather(2, bits[:, :, None]).squeeze(2).sum(1).mean()
        loss.backward()
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        opt.zero_grad(set_to_none=True)
        hist.append(float(loss.detach()))
    Rn.m.eval()
    train_secs = time.time() - t0
    e, mass, props = Rn.evaluate(HELD, full=True)
    tr, _, _ = Rn.evaluate(TRAIN, full=True)
    rec = {"written": K.now(), "model": model, "fmt": fmt, "arm": arm, "steps": steps, "batch": batch, "lr": lr, "r": r,
           "seed": seed, "round_steps": round_steps, "rows": len(rows), "N": N_DRAWS, "k": K_LEN,
           "loss_first10": sum(hist[:10]) / 10, "loss_last10": sum(hist[-10:]) / 10, "curve": curve,
           "eq_weights": wlog, "held": e, "train": tr, "secs_train": round(train_secs, 1),
           "secs_total": round(time.time() - t0, 1),
           "held_mass": [round(x, 6) for x in mass],
           "held_props": ["".join(map(str, p)) for ps in props for p in ps[:4]]}
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / f"{model}_{fmt}_{arm}_s{seed}.json").write_text(json.dumps(rec))
    K.log(f"[{arm}/{fmt}] held-out: {json.dumps({k: round(v, 4) for k, v in e.items()})}  train: valid@1 "
          f"{tr['valid_at_1']:.3f}  ({rec['secs_total']} s)")
    del Rn
    torch.cuda.empty_cache()
    return rec


def cmd_adapter(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    for fmt in a.fmts.split(","):
        for arm in a.arms.split(","):
            f = OUT / f"{a.model}_{fmt}_{arm}_s{a.seed}.json"
            if f.exists() and not a.redo:
                K.log(f"{f.name} exists: skipped")
                continue
            train_arm(a.model, fmt, arm, a.steps, a.batch, a.lr, a.r, a.seed, a.round_steps)
    return 0


def cmd_table(a):
    f = OUT / "controls.json"
    if f.exists():
        c = json.loads(f.read_text())
        print(f"P30 controls ({c['written']}): per-node best mean valid mass {c['per_node_best_mean_valid_mass']:.6f} "
              f"(bound {c['per_node_bound']}); retrieval words settled {c['retrieval_words_settled']} of "
              f"{c['held_words']}")
        for k, v in c.items():
            if k.startswith("ar_tabular"):
                print(f"  {k}: valid within 2 {v['valid_within_2']:.3f}, both within 4 {v['both_within_4']:.3f}, "
                      f"mean valid mass {v['mean_valid_mass']:.3f}")
    print("\n| model | format | arm | rows | steps | loss first/last | bit accuracy | valid mass | min-object mass | "
          "coverage@4 (of 2) | max mass > 1/3 | valid@1 | valid within 2 | both within 4 | train valid@1 | s |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for g in sorted(OUT.glob("*_s*.json")):
        r = json.loads(g.read_text())
        h = r["held"]
        print(f"| {r['model']} | {r['fmt']} | {r['arm']} | {r['rows']} | {r['steps']} | {r['loss_first10']:.2f} / "
              f"{r['loss_last10']:.3f} | {h['bit_accuracy']:.3f} | {h['mean_valid_mass']:.3f} | "
              f"{h['mean_min_object_mass']:.3f} | {h['mean_coverage_4']:.3f} | {h['frac_max_mass_over_third']:.3f} | "
              f"{h['valid_at_1']:.3f} | {h['valid_within_2']:.3f} | {h['both_within_4']:.3f} | "
              f"{r['train']['valid_at_1']:.3f} | {r['secs_total']} |")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["controls", "adapter", "table"])
    ap.add_argument("--model", default="Qwen3-0.6B")
    ap.add_argument("--arms", default="uniform,eq,single")
    ap.add_argument("--fmts", default="after,alt")
    ap.add_argument("--steps", type=int, default=300)
    ap.add_argument("--batch", type=int, default=16)
    ap.add_argument("--lr", type=float, default=2e-4)
    ap.add_argument("--r", type=int, default=16)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--round-steps", dest="round_steps", type=int, default=20)
    ap.add_argument("--redo", action="store_true")
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
