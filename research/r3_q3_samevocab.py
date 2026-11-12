"""Phase 7, session R3, prediction Q3: EXPLORATORY, dev setting only, one seed, about 6 GPU minutes.
A new task written in the OLD vocabulary: half of the clusters of the old families' held-out fold (REL3, FUN4, ENDO24
fold B) as training tasks, the other half as test. Protected set and theta_0 as in the dev setting.
Prediction (written before the run, research/PHASE7_R3_FREE_RETENTION.md §9.5): the null-space LoRA at tol 1e-4 gains
< 0.02 nats, because its only free input directions are token types absent from the protected prompts and this task
has none (research/r3_checks.json). PLAIN (unshrunk, no retention) shows how much there is to gain.
Run from lab/:  python research/r3_q3_samevocab.py  -> research/r3_q3_samevocab.json"""
import json, os, sys, time
import numpy as np
import torch

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from src import lm, ret7 as R
from tools import v7

T0 = time.time()
log = lambda *a: print(time.strftime("%H:%M:%S"), *a, flush=True)
S = R.setting("dev")
tr = [t for t in S["old_test"] if int(R.hk("Q3", t["cluster"]), 16) % 2 == 0]
te = [t for t in S["old_test"] if int(R.hk("Q3", t["cluster"]), 16) % 2 == 1]
out = {"note": "exploratory, dev, seed 0, same-vocabulary new task", "n_train": len(tr), "n_test": len(te),
       "clusters_train": len({t["cluster"] for t in tr}), "clusters_test": len({t["cluster"] for t in te}), "arms": {}}
model, tok = R.load_theta0("dev")
ids_P, ids_te = lm.encode(tok, v7.prompts_of(S["P"])), lm.encode(tok, v7.prompts_of(te))
KM_P = R.kmask(S["P"])
eigs = torch.load(v7.rdir("dev", "deep") / "null_eigs.pt")
base_P = np.load(v7.rdir("dev", "deep") / "base.npz")["P"]
base_te = None
for arm, knob in (("null", 1e-4), ("plain", 1.0), ("null", 1e-3)):
    pm = R.make_lora(model, R.DEEP["r"], R.DEEP["alpha"], R.DEEP["targets"], 0)
    pm.eval()
    if base_te is None:
        base_te = R.forward(pm, tok, None, ids=ids_te)
        st0 = R.task_stats(base_te, te)
        out["base_test"] = R.summary(st0)
        log("base", out["base_test"])
    npj = R.NullProj(pm, eigs, knob) if arm == "null" else None
    t1 = time.time()
    hist = R.train_deep(pm, tok, tr, None, None, None, arm, knob, 0.05, 0, v7.DEEPC["steps"], v7.DEEPC["lr"],
                        R.DEEP["batch"], log=lambda *a: None)
    if npj is not None:
        npj.fold()
    Zt = R.forward(pm, tok, None, ids=ids_te)
    r = {"gain_unshrunk": float(st0["lnrank"].mean() - R.task_stats(Zt, te)["lnrank"].mean()),
         "max_abs_logit_change_test": float(np.abs(Zt - base_te).max()),
         "loss_first10": float(np.mean([h["task"] for h in hist[:10]])), "loss_last10": float(np.mean([h["task"] for h in hist[-10:]])),
         "train_s": round(time.time() - t1, 1)}
    if arm == "null":
        o = R.osc(R.forward(pm, tok, None, ids=ids_P) - base_P, KM_P)
        r.update(osc_max_protected=float(o.max()), free_dims_by_layer=[int(x) for x in npj.free[::2]][:6])
    out["arms"][f"{arm}_{knob:g}"] = r
    log(arm, knob, json.dumps(r))
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "r3_q3_samevocab.json"), "w"), indent=1)
    model = pm.unload()
    del pm
    torch.cuda.empty_cache()
out["seconds"] = round(time.time() - T0, 1)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "r3_q3_samevocab.json"), "w"), indent=1)
log("done", out["seconds"])
