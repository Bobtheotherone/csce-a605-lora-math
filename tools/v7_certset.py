"""Phase 7 validation, added analysis V6 (pre-registration amendment A7): head adapters at the CERTIFIED-SET floor.
  python -m tools.v7_certset --setting dev     --mode grid     (lambda grid for CERT and CERT-W, selection, edge rule)
  python -m tools.v7_certset --setting confirm --mode final    (frozen lambdas, seeds 0-4, statistics)
Floor: min over protected prompts of the change L_j of the log-odds of the certified set V_j is >= -eps.
Uses the cached final hidden states only; the backbone is not run."""
from __future__ import annotations

import argparse
import json
import time

import numpy as np

from src import ret7 as R
from tools import v7

EPS = 0.05
SGRID = np.logspace(-4, 0, 80)
LAMS = [0.1, 1.0, 10.0]
CERT_ARMS = ["cert", "certw"]


def lse(z, mask):
    zz = np.where(mask, z, -np.inf)
    m = zz.max(1, keepdims=True)
    return (m + np.log(np.exp(zz - m).sum(1, keepdims=True)))[:, 0]


def L_change(Z_base, D, KM, VM):
    """change of the log-odds of the certified set at each prompt under the logit shift D."""
    V, Vc = VM & KM, (~VM) & KM
    return (lse(Z_base + D, V) - lse(Z_base + D, Vc)) - (lse(Z_base, V) - lse(Z_base, Vc))


def cert_scale(DP, Z0P, KMP, VMP, eps=EPS) -> float:
    """largest grid scale at which the adapter is certified at the certified-set floor (0 if none)."""
    best = 0.0
    for s in SGRID:
        if L_change(Z0P, s * DP, KMP, VMP).min() >= -eps:
            best = float(s)
    return best


def train_cert(D, lam, whiten_delta, seed, eps=EPS, steps=None, lr=None, batch=256):
    import torch
    steps, lr = steps or v7.HEAD["steps"], lr or v7.HEAD["lr"]
    t = lambda x, dt=None: torch.as_tensor(x, device="cuda", dtype=dt)
    Xn, Xp = D.X["new_train"], D.X["P"]
    Pw = None
    if whiten_delta is not None:
        Pw = R.head_whitener(Xp, whiten_delta)
        Xn, Xp = Xn @ Pw, Xp @ Pw
    Zn, Zp = t(D.Z0["new_train"]), t(D.Z0["P"])
    KMn, VMn, KMp, VMp = t(D.KM["new_train"]), t(D.VM["new_train"]), t(D.KM["P"]), t(D.VM["P"])

    def lodds(z, KM, VM):
        zz = z.masked_fill(~KM, float("-inf"))
        return torch.logsumexp(zz.masked_fill(~VM, float("-inf")), 1) - torch.logsumexp(zz.masked_fill(VM, float("-inf")), 1)

    g = torch.Generator(device="cpu").manual_seed(1000 + seed)
    G = torch.zeros((R.N_LET, Xn.shape[1]), dtype=torch.float64, device="cuda", requires_grad=True)
    opt = torch.optim.Adam([G], lr=lr)
    for step in range(steps):
        for gp in opt.param_groups:
            gp["lr"] = R._lr_at(step, steps, lr)
        i = torch.randint(0, Xn.shape[0], (batch,), generator=g).cuda()
        j = torch.randint(0, Xp.shape[0], (batch,), generator=g).cuda()
        loss = R.validset_loss(Zn[i] + Xn[i] @ G.T, KMn[i], VMn[i])
        Lj = lodds(Zp[j] + Xp[j] @ G.T, KMp[j], VMp[j]) - lodds(Zp[j], KMp[j], VMp[j])
        loss = loss + lam * (torch.relu(-Lj - 0.5 * eps) / eps).pow(2).mean()
        opt.zero_grad(set_to_none=True)
        loss.backward()
        opt.step()
    with torch.no_grad():
        return (G @ Pw if Pw is not None else G).cpu().numpy()


def at_floor(D, dW):
    Xp = D.X["P"].cpu().numpy()
    DP = Xp @ dW.T
    s = cert_scale(DP, D.Z0["P"], D.KM["P"], D.VM["P"])
    o1 = float(R.osc(DP, D.KM["P"]).max())
    s_ee = min(1.0, EPS / o1) if o1 > 0 else 1.0           # the every-event floor of the main pre-registration, for context
    out = {"s": s, "minL": float(L_change(D.Z0["P"], s * DP, D.KM["P"], D.VM["P"]).min()),
           "osc_max": float(R.osc(s * DP, D.KM["P"]).max()), "s_ee": s_ee}
    for g in ("new_test", "old_test"):
        out["Z_" + g] = D.Z0[g] + s * (D.X[g].cpu().numpy() @ dW.T)
    out["Z_new_test_ee"] = D.Z0["new_test"] + s_ee * (D.X["new_test"].cpu().numpy() @ dW.T)
    return out


def ext_file():
    return R.RUNS / "dev" / "certset_ext.json"


def lam_grid(arm):
    e = json.loads(ext_file().read_text()) if ext_file().exists() else {}
    return sorted(set(LAMS) | set(e.get(arm, [])))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--setting", default="dev", choices=["dev", "confirm"])
    ap.add_argument("--mode", default="grid", choices=["grid", "final"])
    a = ap.parse_args(argv)
    if a.setting == "confirm":
        fz = R.require_frozen()
        if a.mode != "final":
            raise SystemExit("the confirm setting runs the frozen choices only")
    D = v7.HeadData(a.setting)
    S = D.S
    test, old = S["new_test"], S["old_test"]
    base_ln = R.task_stats(D.Z0["new_test"], test)["lnrank"]
    so0 = R.task_stats(D.Z0["old_test"], old)
    out_dir = v7.rdir(a.setting, "certset")

    if a.mode == "grid":
        ch = v7.dev_choice("head")
        res = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "grid": {}, "choice": {}, "edge_extension_needed": {}}
        for _ in range(2):                                   # second pass picks up an edge extension
            for arm in CERT_ARMS:
                rows = {}
                for lam in lam_grid(arm):
                    f = out_dir / f"{arm}_l{lam:g}_s0.npy"
                    if not f.exists():
                        np.save(f, train_cert(D, lam, ch["oscw"] if arm == "certw" else None, 0))
                    r = at_floor(D, np.load(f))
                    rows[f"{lam:g}"] = {"s": r["s"], "minL": r["minL"], "osc_max": r["osc_max"],
                                        "gain": float(base_ln.mean() - R.task_stats(r["Z_new_test"], test)["lnrank"].mean())}
                res["grid"][arm] = rows
                g = lam_grid(arm)
                best = max(g, key=lambda l: (rows[f"{l:g}"]["gain"], -g.index(l)))
                res["choice"][arm] = best
            e = json.loads(ext_file().read_text()) if ext_file().exists() else {}
            need = {}
            for arm, best in res["choice"].items():
                g = lam_grid(arm)
                if not e.get(arm) and g.index(best) in (0, len(g) - 1):
                    need[arm] = best / 10 if g.index(best) == 0 else best * 10
            if not need:
                break
            for arm, v in need.items():
                e.setdefault(arm, []).append(v)
            ext_file().write_text(json.dumps(e))
        res["choice"]["certw_delta"] = ch["oscw"]
        # control without any retention term: the plain objective in the whitened coordinates (lambda = 0)
        f = out_dir / "plainw_l0_s0.npy"
        if not f.exists():
            np.save(f, train_cert(D, 0.0, ch["oscw"], 0))
        r = at_floor(D, np.load(f))
        gn = lambda Z: float(base_ln.mean() - R.task_stats(Z, test)["lnrank"].mean())
        res["plainw_control"] = {"s_certset": r["s"], "gain_certset_floor": gn(r["Z_new_test"]), "s_every_event": r["s_ee"],
                                 "gain_every_event_floor": gn(r["Z_new_test_ee"]),
                                 "gain_unshrunk": gn(D.Z0["new_test"] + D.X["new_test"].cpu().numpy() @ np.load(f).T),
                                 "minL_unshrunk": float(L_change(D.Z0["P"], D.X["P"].cpu().numpy() @ np.load(f).T, D.KM["P"], D.VM["P"]).min())}
        # the V3 arms of the dev grid at the certified-set floor (seed 0), for context
        res["v3_arms_at_certset_floor"] = {}
        for arm in v7.ARMS:
            d = np.load(v7.rdir("dev", "head") / (v7.tag(arm, ch[arm], EPS, 0, ch.get("oscw_lambda")) + ".npz"))
            r = at_floor(D, d["dW"])
            res["v3_arms_at_certset_floor"][arm] = {"s": r["s"], "gain": float(base_ln.mean() - R.task_stats(r["Z_new_test"], test)["lnrank"].mean())}
        (R.RUNS / "dev" / "certset_select.json").write_text(json.dumps(res, indent=1))
        print(json.dumps(res, indent=1))
        return

    ch = fz["choices"]
    cs, hd = ch["certset"], ch["head"]
    seeds = v7.HEAD["seeds"]
    clusters = np.array([t["cluster"] for t in test])
    arms = {}
    cs = dict(cs, plainw=0.0)                                # control: plain objective in whitened coordinates
    for arm in v7.ARMS + CERT_ARMS + ["plainw"]:
        rows = []
        for s in seeds:
            if arm in CERT_ARMS + ["plainw"]:
                f = out_dir / f"{arm}_l{cs[arm]:g}_s{s}.npy"
                if not f.exists():
                    np.save(f, train_cert(D, cs[arm], cs["certw_delta"] if arm in ("certw", "plainw") else None, s))
                dW = np.load(f)
            else:
                dW = np.load(v7.rdir(a.setting, "head") / (v7.tag(arm, hd[arm], EPS, s, hd.get("oscw_lambda")) + ".npz"))["dW"]
            rows.append(at_floor(D, dW))
        arms[arm] = rows
    res = {"setting": a.setting, "time": time.strftime("%Y-%m-%d %H:%M:%S"), "eps": EPS, "choices": cs, "arms": {}}
    ln = {arm: np.stack([R.task_stats(r["Z_new_test"], test)["lnrank"] for r in rows]) for arm, rows in arms.items()}
    for arm, rows in arms.items():
        b = R.two_level_boot(base_ln[None, :] - ln[arm], clusters)
        so = [R.task_stats(r["Z_old_test"], old) for r in rows]
        Lold = [L_change(D.Z0["old_test"], r["Z_old_test"] - D.Z0["old_test"], D.KM["old_test"], D.VM["old_test"]) for r in rows]
        res["arms"][arm] = {"gain": b["mean"], "gain_ci95": [b["q025"], b["q975"]], "gain_p": b["p_le0"],
                            "gain_per_seed": [float((base_ln - l).mean()) for l in ln[arm]],
                            "gain_every_event_floor": float(np.mean([base_ln.mean() - R.task_stats(r["Z_new_test_ee"], test)["lnrank"].mean() for r in rows])),
                            "s_every_event": [r["s_ee"] for r in rows],
                            "s_c": [r["s"] for r in rows], "minL_P": [r["minL"] for r in rows], "osc_max_P": [r["osc_max"] for r in rows],
                            "old_heldout": {"dMLR": float(np.mean([s_["lnrank"].mean() - so0["lnrank"].mean() for s_ in so])),
                                            "rho_ret": {f"B{B}": float(np.mean([R.rho_ret(so0["Q"], s_["Q"], B) for s_ in so])) for B in (1, 8, 64)},
                                            "share_L_below_minus_eps": float(np.mean([(l < -EPS).mean() for l in Lold])),
                                            "min_L": float(np.min([l.min() for l in Lold]))}}
    comp, pv, pm_ = {}, {}, {}
    for c in ("kl", "null", "plain", "osc", "oscw", "cert", "plainw"):
        b = R.two_level_boot(ln[c] - ln["certw"], clusters)
        comp[c] = {"D": b["mean"], "ci95": [b["q025"], b["q975"]], "p_test_better": b["p_le0"], "p_control_better": b["p_ge0"],
                   "seed_signs_test_better": int(sum((ln[c][i] - ln["certw"][i]).mean() > 0 for i in range(len(seeds))))}
        if c in ("kl", "null", "plain"):
            pv[c], pm_[c] = b["p_le0"], b["p_ge0"]
    h, hm = R.holm(pv), R.holm(pm_)
    for c in pv:
        comp[c]["holm_test_better"], comp[c]["holm_control_better"] = h[c], hm[c]
    g = res["arms"]["certw"]
    if g["gain"] >= 0.05 and g["gain_p"] <= 0.05 and all(comp[c]["holm_test_better"] and comp[c]["D"] > 0 for c in pv):
        v = "CONFIRMED"
    elif g["gain"] < 0.05 or any(comp[c]["holm_control_better"] for c in pv):
        v = "REFUTED"
    else:
        v = "PARTIAL"
    res["H6"] = {"comparisons": comp, "verdict": v}
    (R.LAB / "research" / f"v7_certset_{a.setting}.json").write_text(json.dumps(res, indent=1))
    for arm, x in res["arms"].items():
        print(f"{arm:6s} gain {x['gain']:.4f} CI [{x['gain_ci95'][0]:.4f}, {x['gain_ci95'][1]:.4f}] (every-event floor {x['gain_every_event_floor']:.4f}) s_c {min(x['s_c']):.4f}..{max(x['s_c']):.4f} "
              f"minL {min(x['minL_P']):.4f} osc {max(x['osc_max_P']):.3f} | old dMLR {x['old_heldout']['dMLR']:.4f} rho1 {x['old_heldout']['rho_ret']['B1']:.4f} "
              f"rho64 {x['old_heldout']['rho_ret']['B64']:.4f} share<-eps {x['old_heldout']['share_L_below_minus_eps']:.4f} minLold {x['old_heldout']['min_L']:.3f}")
    print("H6", v)
    for c, x in comp.items():
        print(f"  certw vs {c:5s} D {x['D']:.4f} CI [{x['ci95'][0]:.4f}, {x['ci95'][1]:.4f}] p {x['p_test_better']:.4f} holm {x.get('holm_test_better')} seeds {x['seed_signs_test_better']}")


if __name__ == "__main__":
    main()
