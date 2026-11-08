"""Phase-3 artifacts for paper v2, generated ONLY from stored lab files (never typed by hand).

    python paper_tools/make_p3_artifacts.py        (cwd = lab)

Inputs: protected class enumeration (counts), runs3/analysis/task_counts.txt (printout of the protected task build),
runs3/*/search-*/summary_*.json, state.json["phase3"]["bursts"], runs3/analysis/{compare,power,lean,transport,ledger}_*.json,
protected/phase3/ledger3/select_queries.jsonl (gate verdicts only), protected.phase3.decide3 (P1-P3), corpus/facts.
Outputs: ../paper_v2/latex/gen/p3_numbers.tex (macros), gen/tab_p3_*.tex (tabulars), gen/p3_sources.json,
../paper_v2/latex/fig/p3_*.pdf (vector)."""
from __future__ import annotations

import ast
import collections
import json
import re
import sys
from pathlib import Path

import numpy as np

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))
GEN = LAB.parent / "paper_v2" / "latex" / "gen"
FIG = LAB.parent / "paper_v2" / "latex" / "fig"
GEN.mkdir(parents=True, exist_ok=True)
FIG.mkdir(parents=True, exist_ok=True)
AN = LAB / "runs3" / "analysis"

MACROS, SOURCES = {}, {}


def mac(name, value, src):
    assert re.fullmatch(r"[A-Za-z]+", name), name
    MACROS[name] = value
    SOURCES[name] = src


def fmt(x, d=3):
    if x is None:
        return "n/a"
    if isinstance(x, (int, np.integer)):
        return f"{int(x):,}".replace(",", "{,}")
    return f"{x:.{d}f}"


def jload(p):
    p = Path(p)
    return json.loads(p.read_text(encoding="utf-8")) if p.exists() else None


def esc(s):
    return s.replace("_", r"\_").replace("&", r"\&").replace("%", r"\%").replace("#", r"\#")


def law_tex(s):
    """a G3 law string -> LaTeX math (x*y -> x\\cdot y, '->' -> \\Rightarrow)."""
    t = s.replace("->", r"\;\Rightarrow\;").replace("*", r"{\cdot}")
    return f"${t}$"


def write(name, text):
    (GEN / name).write_text(text, encoding="utf-8")


# ------------------------------------------------------------------ classes and tasks
def classes_and_tasks():
    from protected.phase3.algebra3 import HOLD3, SIZES, TRAIN3, build_all
    from protected.phase3.tasks3 import corpus, pool
    cl = build_all()
    rows = []
    for c in TRAIN3 + HOLD3:
        counts = [len(cl[c][n]) for n in SIZES[c]]
        rows.append((c, SIZES[c], counts))
    lines = [r"\begin{tabular}{@{}llrl@{}}", r"\toprule", r"class & role & sizes & structures up to isomorphism, by size\\",
             r"\midrule"]
    role = {c: "train" for c in TRAIN3} | {"LOOP": "held out (near)", "QND": "held out", "AFF": "held out (far)"}
    tot = 0
    for c, sizes, counts in rows:
        tot += sum(counts)
        sz = f"{sizes[0]}--{sizes[-1]}"
        lines.append(f"{c} & {role[c]} & {sz} & {', '.join(str(x) for x in counts)}\\\\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    write("tab_p3_classes.tex", "\n".join(lines) + "\n")
    mac("pThreeStructuresTotal", fmt(tot), "protected.phase3.algebra3.build_all (sum over classes and sizes)")
    cp = corpus()
    mac("pThreeCorpusTotal", fmt(sum(len(v) for v in cp.values())), "protected.phase3.tasks3.corpus()")
    for c in TRAIN3:
        mac(f"pThreeCorpus{c.title()}", fmt(len(cp[c])), f"corpus()['{c}']")
    mac("pThreePoolSize", fmt(len(pool())), "protected.phase3.tasks3.pool()")
    # task counts from the protected build printout
    txt = (AN / "task_counts.txt").read_text(encoding="utf-8-sig")
    m_t = re.search(r"held tasks Counter\((\{.*?\})\)", txt)
    m_c = re.search(r"held clusters Counter\((\{.*?\})\)", txt)
    m_tr = re.search(r"train tasks Counter\((\{.*?\})\)", txt)
    tasks = ast.literal_eval(m_t.group(1))
    clus = ast.literal_eval(m_c.group(1))
    train = ast.literal_eval(m_tr.group(1))
    pools = ["W-search", "U-search", "W-select", "U-select", "W1", "U1", "W2", "U2"]
    lines = [r"\begin{tabular}{@{}l" + "r" * len(pools) + r"r@{}}", r"\toprule",
             "class & " + " & ".join(pools) + r" & total\\", r"\midrule"]
    for c in HOLD3:
        cells = [f"{tasks.get((c, p), 0)}/{clus.get((c, p), 0)}" for p in pools]
        lines.append(f"{c} & " + " & ".join(cells) +
                     f" & {sum(tasks.get((c, p), 0) for p in pools)}/{sum(clus.get((c, p), 0) for p in pools)}\\\\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    write("tab_p3_tasks.tex", "\n".join(lines) + "\n")
    mac("pThreeTrainTasks", fmt(sum(train.values())), "runs3/analysis/task_counts.txt train tasks")
    for p in pools:
        nm = p.replace("-", "").replace("1", "One").replace("2", "Two")
        mac(f"pThreeTasks{nm}", fmt(sum(tasks.get((c, p), 0) for c in HOLD3)), f"task_counts.txt held tasks, pool {p}")
        mac(f"pThreeClusters{nm}", fmt(sum(clus.get((c, p), 0) for c in HOLD3)), f"task_counts.txt held clusters, pool {p}")
    SOURCES["tab_p3_tasks.tex"] = "runs3/analysis/task_counts.txt (protected.phase3.tasks3 printout)"
    # figure: structures per size
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.family": "serif", "font.size": 8})
    fig, ax = plt.subplots(figsize=(3.3, 2.2))
    for (c, sizes, counts), mk in zip(rows, "os^vDxP*"):
        ax.plot(sizes, counts, marker=mk, ms=3, lw=0.8, label=c)
    ax.set_yscale("log")
    ax.set_xlabel("size $n$")
    ax.set_ylabel("structures (iso classes)")
    ax.legend(ncol=2, fontsize=6, frameon=False)
    fig.tight_layout()
    fig.savefig(FIG / "p3_classes.pdf")
    plt.close(fig)


# ------------------------------------------------------------------ systems: full-search and burst-subset results
def systems():
    rows = []
    for d in sorted((LAB / "runs3").glob("*/search-full")):
        s = next(iter(d.glob("summary_*.json")), None)
        if s:
            j = jload(s)
            rows.append(("full", j["system"], j))
    for d in sorted((LAB / "runs3").glob("*/search-b10")):
        s = next(iter(d.glob("summary_*.json")), None)
        if s:
            j = jload(s)
            rows.append(("b10", j["system"], j))
    st = jload(LAB / "state.json")
    bursts = st["phase3"]["bursts"]
    lines = [r"\begin{tabular}{@{}rllrrrrrr@{}}", r"\toprule",
             r"\# & system & direction & tasks & parse & $Y_{\mathrm{iv}}$ & $Y$ & rule-set gain & s\\", r"\midrule"]
    for b in bursts:
        g = b.get("ruleset_gain")
        lines.append(f"{b['burst']} & {esc(b['spec'])} & {esc(b['direction'])} & {b['work_tasks']} & "
                     f"{b['parse_rate']:.2f} & {b['Y_iv']} & {b['Y']} & {fmt(g, 4) if g is not None else 'n/a'} & "
                     f"{int(b['seconds'])}\\\\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    write("tab_p3_bursts.tex", "\n".join(lines) + "\n")
    SOURCES["tab_p3_bursts.tex"] = "state.json phase3.bursts"
    lines = [r"\begin{tabular}{@{}llrrrrr@{}}", r"\toprule",
             r"split & system & proposals & $Y_{\mathrm{iv}}$ & not novel & $Y$ & s\\", r"\midrule"]
    for split, name, j in rows:
        sc = j.get("status_counts", {})
        lines.append(f"{'full search' if split == 'full' else 'burst subset'} & {esc(name)} & {fmt(j['proposals'])} & "
                     f"{j['certified_i_iv']} & {sc.get('not_novel', 0)} & {j['yield']} & {j.get('seconds', 'n/a')}\\\\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    write("tab_p3_controls.tex", "\n".join(lines) + "\n")
    SOURCES["tab_p3_controls.tex"] = "runs3/*/search-full|search-b10/summary_*.json"
    mac("pThreeBursts", fmt(len(bursts)), "state.json phase3.bursts")
    mac("pThreeMaxYield", fmt(max([b["Y"] for b in bursts] + [j["yield"] for _, _, j in rows] + [0])),
        "max Y over all search runs")
    for split, name, j in rows:
        if split == "full":
            nm = re.sub(r"[^A-Za-z]", "", name.replace("C-", "C"))
            mac(f"pThreeFull{nm}Yiv", fmt(j["certified_i_iv"]), f"runs3/{name}/search-full summary certified_i_iv")
            mac(f"pThreeFull{nm}Prop", fmt(j["proposals"]), f"runs3/{name}/search-full summary proposals")


# ------------------------------------------------------------------ power analysis, oracle ceiling
def power():
    a = jload(AN / "power_single_allmaps_usearch.json")
    b = jload(AN / "power_identities_usearch.json")
    s = jload(AN / "power_single_usearch.json")
    if not a:
        return
    lines = [r"\begin{tabular}{@{}lrrrrrr@{}}", r"\toprule",
             r"class & targeted laws & certified & rank moved & bridges & bridges in POOL3 & certified bridges\\",
             r"\midrule"]
    tot = collections.Counter()
    for c in ("AFF", "QND", "LOOP"):
        x, y = a.get(c, {}), (b or {}).get(c, {})
        lines.append(f"{c} & {fmt(x.get('candidates', 0))} & {x.get('certified', 0)} & {x.get('max_tasks_changed', 0)} & "
                     f"{y.get('bridges', 0)} & {y.get('status', {}).get('in_pool', 0)} & {y.get('certified', 0)}\\\\")
        tot["cand"] += x.get("candidates", 0)
        tot["cert"] += x.get("certified", 0)
        tot["br"] += y.get("bridges", 0)
        tot["brpool"] += y.get("status", {}).get("in_pool", 0)
    lines += [r"\bottomrule", r"\end{tabular}"]
    write("tab_p3_power.tex", "\n".join(lines) + "\n")
    SOURCES["tab_p3_power.tex"] = "runs3/analysis/power_single_allmaps_usearch.json, power_identities_usearch.json"
    mac("pThreePowerCandidates", fmt(tot["cand"]), "sum candidates power_single_allmaps_usearch.json")
    mac("pThreePowerCertified", fmt(tot["cert"]), "sum certified power_single_allmaps_usearch.json")
    mac("pThreePowerBridges", fmt(tot["br"]), "sum bridges power_identities_usearch.json")
    mac("pThreePowerBridgesPool", fmt(tot["brpool"]), "sum in_pool power_identities_usearch.json")
    if s:
        mac("pThreePowerSharedCandidates", fmt(sum(v["candidates"] for v in s.values())),
            "sum candidates power_single_usearch.json")
    sl = jload(AN / "structure_level_usearch.json")
    if sl:
        mac("pThreeStructPairs", fmt(sum(v["violator_pairs"] for v in sl.values())), "structure_level_usearch.json")
        mac("pThreeStructPairsMoving", fmt(sum(v["pairs_changing_a_rank"] for v in sl.values())),
            "structure_level_usearch.json pairs_changing_a_rank")
        mac("pThreeStructMaxClusters", fmt(max(v["max_clusters_helped_by_one_pair"] for v in sl.values())),
            "structure_level_usearch.json max_clusters_helped_by_one_pair")
        mac("pThreeStructAffClusters", fmt(sl["AFF"]["clusters"]), "structure_level_usearch.json AFF clusters")
        mac("pThreeStructAffMax", fmt(sl["AFF"]["max_clusters_helped_by_one_pair"]), "structure_level_usearch.json")
        mac("pThreeStructUseful", fmt(sum(v["useful_alpha05_D2"] for v in sl.values())),
            "structure_level_usearch.json useful_alpha05_D2")
        mac("pThreeStructOneCluster", fmt(sum(v["clusters_helped_histogram"].get("1", 0) for v in sl.values())),
            "structure_level_usearch.json histogram['1']")
    from protected.phase3 import rules3 as R
    from protected.phase3.tasks3 import load_held3
    U = load_held3("U-search")
    oc = {c: R.oracle_ceiling([t for t in U if t["class"] == c]) for c in ("AFF", "QND", "LOOP")}
    oc["all"] = R.oracle_ceiling(U)
    for c, v in oc.items():
        nm = c.title() if c != "all" else "All"
        mac(f"pThreeOracle{nm}", fmt(v["max_gain"], 2), f"rules3.oracle_ceiling(U-search {c}).max_gain")
        mac(f"pThreeBase{nm}", fmt(v["mlr_base"], 3), f"rules3.oracle_ceiling(U-search {c}).mlr_base")
    imp = sum(int(R._prep(t)[3].sum()) for t in U)
    eqeq = sum(int(sum(1 for j, H in enumerate(R._prep(t)[2]) if R._prep(t)[3][j] and H[0] == "EQ"
                       and R._prep(t)[1][0] == "EQ")) for t in U)
    mac("pThreeImplyItems", fmt(imp), "sum implies_mask over U-search menus")
    mac("pThreeImplyEqEq", fmt(eqeq), "implying items with EQ H and EQ Q")
    mac("pThreeUsearchTasks", fmt(len(U)), "len(load_held3('U-search'))")


# ------------------------------------------------------------------ certified (i)-(iv) laws across search runs
def laws():
    recs = {}
    for f in sorted((LAB / "runs3").glob("*/search-*/certified_*.json")) + sorted((LAB / "runs3").glob("*/burst-*/certified_*.json")):
        sysname = f.parent.parent.name
        for k, r in jload(f).items():
            if r.get("status") == "certified":
                e = recs.setdefault(k, {"systems": set(), "rec": r})
                e["systems"].add(sysname)
    lean_f = {}
    for f in AN.glob("lean_*.json"):
        if not f.name.startswith("lean_ext_"):
            lean_f.update({k: v for k, v in jload(f).items() if k != "_meta"})
    lean_e = {}
    for f in AN.glob("lean_ext_*.json"):
        lean_e.update({k: v for k, v in jload(f).items() if k != "_meta"})
    tr = {(r["class"], r["law"]): r["status"] for r in (jload(AN / "transport_op.json") or {}).get("rows", [])}
    lines = [r"\begin{longtable}{@{}rp{0.31\linewidth}lp{0.14\linewidth}p{0.10\linewidth}ll@{}}",
             r"\caption{Every certified (i)--(iv) law found on the free search split of phase~3 (new to this system; "
             r"none claimed new to mathematics). $K$: class (* = cross-domain re-certification); corpus: training classes "
             r"whose frozen corpus already contains the law; Lean: lifted by the frozen / corrected portfolio "
             r"(Appendix~\ref{app:lean3}); dual: status of the opposite-operation image.}\label{tab:p3laws}\\",
             r"\toprule",
             r"\# & law $\lambda$ & $K$ & found by & corpus & Lean (frozen / ext.) & dual\\", r"\midrule",
             r"\endhead"]
    n_lifted_e = n_lifted_f = 0
    for i, k in enumerate(sorted(recs, key=lambda k: (k.split("||")[0], len(k), k)), 1):
        c, s = k.split("||")
        r = recs[k]["rec"]
        lf, le = lean_f.get(k, {}).get("lifted"), lean_e.get(k, {}).get("lifted")
        n_lifted_f += bool(lf)
        n_lifted_e += bool(le)
        cc = ", ".join(r.get("corpus_classes") or []) or "--"
        found = ", ".join(sorted(s_.replace("-0.6B", "") for s_ in recs[k]["systems"]))
        lines.append(f"{i} & {law_tex(s)} & {c}{'*' if r.get('cross_domain') else ''} & {esc(found)} & {cc} & "
                     f"{'yes' if lf else ('no' if lf is not None else '--')} / {'yes' if le else ('no' if le is not None else '--')} & "
                     f"{tr.get((c, s), '--')}\\\\")
    lines += [r"\bottomrule", r"\end{longtable}"]
    write("tab_p3_laws.tex", "\n".join(lines) + "\n")
    SOURCES["tab_p3_laws.tex"] = "runs3/*/search-*|burst-*/certified_*.json; runs3/analysis/lean_*.json; transport_op.json"
    mac("pThreeLawsTotal", fmt(len(recs)), "distinct certified (i)-(iv) records over all search runs")
    by = collections.Counter(k.split("||")[0] for k in recs)
    for c in ("AFF", "QND", "LOOP"):
        mac(f"pThreeLaws{c.title()}", fmt(by.get(c, 0)), "distinct certified records by class")
    mac("pThreeLeanFrozenLifted", fmt(n_lifted_f), "runs3/analysis/lean_cstat_search.json lifted")
    mac("pThreeLeanExtLifted", fmt(n_lifted_e), "runs3/analysis/lean_ext_*.json lifted")
    mac("pThreeLeanFrozenItems", fmt(len([k for k in lean_f if k != '_meta'])), "lean_cstat_search.json items")
    mac("pThreeLeanExtItems", fmt(len(lean_e)), "lean_ext_*.json items")
    t = jload(AN / "transport_op.json")
    if t:
        n = sum(v.get("transported", 0) for v in t["by_class"].values())
        ok = sum(v.get("image_certified", 0) for v in t["by_class"].values())
        mac("pThreeTransportN", fmt(n), "transport_op.json transported")
        mac("pThreeTransportOk", fmt(ok), "transport_op.json image_certified")


# ------------------------------------------------------------------ comparisons, ledger, gate, decisions
def comparisons():
    for f in sorted(AN.glob("compare_*.json")):
        j = jload(f)
        name = f.stem.replace("compare_", "")
        lines = [r"\begin{tabular}{@{}lrrl@{}}", r"\toprule", r"system & $Y_{\mathrm{iv}}$ & by class & 95\% CI\\", r"\midrule"]
        for s, v in j["systems"].items():
            bc = ", ".join(f"{c} {n}" for c, n in sorted(v["by_class"].items())) or "--"
            lines.append(f"{esc(s)} & {v['Y_iv']} & {bc} & [{v['ci95'][0]:.0f}, {v['ci95'][1]:.0f}]\\\\")
        lines += [r"\midrule", r"paired difference & mean & 95\% CI & Pr$[>0]$\\", r"\midrule"]
        keep = {"C-base - C-act", "C-act - C-shuf", "C-act - B1", "C-tot - B1", "C-act - C-stat", "C-tot - B1-uniform",
                "C-act - B1-uniform", "B1-uniform - C-stat", "B1-uniform - C-rand", "B1-uniform - C-brute",
                "C-act - RL1", "C-act - S-1.7B", "RL1 - C-stat", "S-1.7B - C-stat", "B1-uniform - RL1",
                "B1-uniform - S-1.7B", "C-shuf - B1-uniform"}
        for k, v in j["paired"].items():
            if name == "final" and k not in keep:
                continue
            lines.append(f"{esc(k)} & {v['mean']:.1f} & [{v['q025']:.1f}, {v['q975']:.1f}] & {v['frac_pos']:.2f}\\\\")
        lines += [r"\bottomrule", r"\end{tabular}"]
        write(f"tab_p3_compare_{re.sub(r'[^A-Za-z0-9]', '', name)}.tex", "\n".join(lines) + "\n")
        SOURCES[f"tab_p3_compare_{name}.tex"] = str(f.relative_to(LAB))
        if name == "final":
            def nm(s):
                return re.sub(r"[^A-Za-z]", "", s.replace("1.7", "OneSeven").replace("0.6", "").replace("1", "One"))
            for s, v in j["systems"].items():
                mac(f"pThreeCmp{nm(s)}Yiv", fmt(v["Y_iv"]), f"{f.name} systems.{s}.Y_iv")
                mac(f"pThreeCmp{nm(s)}Corpus", fmt(v["in_other_corpus"]), f"{f.name} systems.{s}.in_other_corpus")
            for k, v in j["paired"].items():
                a, b = [x.strip() for x in k.split(" - ")]
                base = f"pThreeCmp{nm(a)}Minus{nm(b)}"
                mac(base + "Mean", fmt(v["mean"], 1), f"{f.name} paired[{k}].mean")
                mac(base + "Lo", fmt(v["q025"], 0), f"{f.name} paired[{k}].q025")
                mac(base + "Hi", fmt(v["q975"], 0), f"{f.name} paired[{k}].q975")
            mac("pThreeCmpTasks", fmt(j["n_tasks"]), f"{f.name} n_tasks")
            mac("pThreeCmpClusters", fmt(j["n_clusters"]), f"{f.name} n_clusters")
            import matplotlib
            matplotlib.use("Agg")
            import matplotlib.pyplot as plt
            plt.rcParams.update({"font.family": "serif", "font.size": 8})
            names = list(j["systems"])
            y = [j["systems"][s]["Y_iv"] for s in names]
            lo = [j["systems"][s]["ci95"][0] for s in names]
            hi = [j["systems"][s]["ci95"][1] for s in names]
            known = [j["systems"][s]["in_other_corpus"] for s in names]
            fig, ax = plt.subplots(figsize=(3.3, 2.3))
            xs = np.arange(len(names))
            ax.bar(xs, y, color="0.75", edgecolor="0.2", lw=0.6, label="certified (i)–(iv)")
            ax.bar(xs, known, color="0.35", edgecolor="0.2", lw=0.6, label="of which in a training corpus")
            ax.vlines(xs + 0.28, lo, hi, colors="k", lw=0.8, label="bootstrap 95% range")   # distinct counts: biased low
            ax.plot(xs + 0.28, lo, "k_", ms=4)
            ax.plot(xs + 0.28, hi, "k_", ms=4)
            ax.set_xticks(xs, names, rotation=45, ha="right")
            ax.set_ylabel(r"$Y_{\mathrm{iv}}$ on the burst subset")
            ax.legend(fontsize=6, frameon=False, loc="lower center", bbox_to_anchor=(0.5, 1.0), ncol=2)
            fig.set_size_inches(3.3, 2.6)
            fig.tight_layout()
            fig.savefig(FIG / "p3_yields.pdf")
            (GEN / "_preview").mkdir(exist_ok=True)
            fig.savefig(GEN / "_preview" / "p3_yields.png", dpi=200)
            plt.close(fig)


def ledger():
    files = [(f, "absolute", "") for f in [AN / "ledger_B1-0.6B.json"] if f.exists()] + \
            [(f, "standardised", "Z") for f in [AN / "ledger_B1-0.6B_z.json"] if f.exists()]
    if not files:
        return
    lines = [r"\begin{tabular}{@{}llrrrrr@{}}", r"\toprule",
             r"evidence rule & & \textsf{T} & \textsf{F} & \textsf{B} & \textsf{N} & total\\", r"\midrule"]
    for f, name, z in files:
        j = jload(f)
        bl = j["by_label"]
        lines.append(f"{name} ($\\theta={j['theta']}$) & laws & " + " & ".join(str(bl[x]["n"]) for x in "TFBN") +
                     f" & {j['n_laws']}\\\\")
        lines.append(" & fraction valid & " + " & ".join("--" if bl[x]["frac_valid"] is None else f"{bl[x]['frac_valid']:.2f}"
                                                          for x in "TFBN") + " & " + f"{j['verification_order_mean_score']['valid_overall']:.2f}\\\\")
        lines.append(" & certified & " + " & ".join(str(bl[x]["n_certified"]) for x in "TFBN") +
                     f" & {j['ledger_fde']['accepted']}\\\\")
        lines.append(r"\midrule")
        a, m = j["classical_any_support"], j["classical_majority"]
        mac(f"pThreeLedger{z}Laws", fmt(j["n_laws"]), f"{f.name} n_laws")
        for x in "TFBN":
            mac(f"pThreeLedger{z}{x}", fmt(bl[x]["n"]), f"{f.name} by_label.{x}.n")
            if bl[x]["frac_valid"] is not None:
                mac(f"pThreeLedger{z}{x}Valid", fmt(bl[x]["frac_valid"], 2), f"{f.name} by_label.{x}.frac_valid")
        mac(f"pThreeLedger{z}Accepted", fmt(j["ledger_fde"]["accepted"]), f"{f.name} ledger_fde.accepted")
        mac(f"pThreeLedger{z}AnyAcc", fmt(a["accepted"]), f"{f.name} classical_any_support.accepted")
        mac(f"pThreeLedger{z}AnyInvalid", fmt(a["accepted_invalid"]), f"{f.name} classical_any_support.accepted_invalid")
        mac(f"pThreeLedger{z}MajAcc", fmt(m["accepted"]), f"{f.name} classical_majority.accepted")
        mac(f"pThreeLedger{z}MajInvalid", fmt(m["accepted_invalid"]), f"{f.name} classical_majority.accepted_invalid")
        mac(f"pThreeLedger{z}TopValid", fmt(j["verification_order_mean_score"]["valid_in_first_10pct"], 2),
            f"{f.name} verification_order_mean_score.valid_in_first_10pct")
        mac(f"pThreeLedger{z}AllValid", fmt(j["verification_order_mean_score"]["valid_overall"], 2),
            f"{f.name} verification_order_mean_score.valid_overall")
        lines.append(f" & \\multicolumn{{6}}{{l}}{{accepted (invalid): certificate-only ledger {j['ledger_fde']['accepted']} (0);"
                     f" any-support {a['accepted']} ({a['accepted_invalid']}); majority {m['accepted']} "
                     f"({m['accepted_invalid']})}}\\\\")
        lines.append(r"\midrule")
    lines[-1] = r"\bottomrule"
    lines.append(r"\end{tabular}")
    write("tab_p3_ledger.tex", "\n".join(lines) + "\n")
    SOURCES["tab_p3_ledger.tex"] = "runs3/analysis/ledger_B1-0.6B.json, ledger_B1-0.6B_z.json"


def gate_and_decisions():
    q = LAB / "protected" / "phase3" / "ledger3" / "select_queries.jsonl"
    rows = [json.loads(l) for l in q.read_text().splitlines()] if q.exists() else []
    mac("pThreeGateQueries", fmt(len(rows)), "ledger3/select_queries.jsonl lines")
    mac("pThreeGatePass", fmt(sum(1 for r in rows if r["result"] == "PASS")), "select_queries PASS count")
    from protected.phase3 import decide3
    d = {"P1": decide3.decide_p1(), "P2": decide3.decide_p2(budget_spent=False), "P3": decide3.decide_p3()}
    (GEN / "p3_decide3.json").write_text(json.dumps(d, indent=1))
    for k, v in d.items():
        mac(f"pThreeDecide{k.replace('1', 'One').replace('2', 'Two').replace('3', 'Three')}", v["verdict"], f"decide3 {k}")


def environment():
    """software versions captured by script (no hand-typed versions)."""
    import importlib
    import subprocess
    vers = {}
    for m in ("torch", "transformers", "peft", "z3", "numpy", "matplotlib"):
        try:
            mod = importlib.import_module(m)
            v = getattr(mod, "__version__", None)
            if v is None and m == "z3":
                v = mod.get_version_string()
            vers[m] = v
        except Exception as e:                                   # noqa: BLE001
            vers[m] = f"unavailable ({type(e).__name__})"
    try:
        out = subprocess.run([r"C:\Users\dimen\.elan\bin\lake.exe", "env", "lean", "--version"],
                             cwd=r"C:\Users\dimen\mdtools\lean\MDProofs", capture_output=True, text=True, timeout=120)
        m = re.search(r"version (\S+?),", out.stdout)
        vers["lean"] = m.group(1) if m else out.stdout.strip().split("\n")[0]
    except Exception as e:                                       # noqa: BLE001
        vers["lean"] = f"unavailable ({type(e).__name__})"
    try:
        out = subprocess.run([r"C:\Users\dimen\mdtools\tectonic\tectonic.exe", "--version"], capture_output=True,
                             text=True, timeout=60)
        vers["tectonic"] = out.stdout.strip().split("\n")[0]
    except Exception as e:                                       # noqa: BLE001
        vers["tectonic"] = f"unavailable ({type(e).__name__})"
    import platform
    vers["python"] = platform.python_version()
    (GEN / "env.json").write_text(json.dumps(vers, indent=1))
    names = {"torch": "Torch", "transformers": "Transformers", "peft": "Peft", "z3": "Zthree", "numpy": "Numpy",
             "matplotlib": "Matplotlib", "lean": "Lean", "tectonic": "Tectonic", "python": "Python"}
    for k, v in vers.items():
        mac(f"env{names[k]}", esc(str(v)), "gen/env.json (captured by make_p3_artifacts.environment)")


def gpu_and_timing():
    g = jload(AN / "gpu_state.json")
    if g:
        rows = [[x.strip() for x in s.split(",")] for _, s in g["samples"]]
        pw = [float(r[5].split()[0]) for r in rows]
        mac("gpuPstate", rows[0][0], "runs3/analysis/gpu_state.json (nvidia-smi samples under load)")
        mac("gpuPower", fmt(float(np.mean(pw)), 1), "mean power.draw over gpu_state.json samples")
        mac("gpuMemClock", rows[0][3].split()[0], "clocks.mem, gpu_state.json")
        mac("gpuMemClockMax", rows[0][4].split()[0], "clocks.max.mem, gpu_state.json")
        mac("gpuSamples", fmt(len(rows)), "gpu_state.json")
        mac("gpuSampleTime", g["samples"][0][0], "gpu_state.json first sample")
    ti = jload(LAB / "runs3" / "C-act-0.6B" / "train_info.json")
    if ti:
        t = ti["train"]
        mac("trainSecPerStep", fmt(t["seconds"] / t["steps"], 2), "runs3/C-act-0.6B/train_info.json seconds/steps")
    st = jload(LAB / "state.json")
    secs = [b["seconds"] for b in st["phase3"]["bursts"] if b.get("spec", "").startswith(("C-", "B1", "RL", "S-1"))]
    if secs:
        mac("burstMinMinutes", fmt(min(secs) / 60, 0), "state.json phase3.bursts seconds (LLM systems)")
        mac("burstMaxMinutes", fmt(max(secs) / 60, 0), "state.json phase3.bursts seconds (LLM systems)")


ASCII = [("∀", "forall "), ("∃!", "exists! "), ("→", "->"), ("↔", "<->"), ("⟨", "<<"), ("⟩", ">>"), ("·", "."),
         ("⊢", "|-"), ("≤", "<="), ("≠", "!=")]


def appendix_lean():
    """Appendix B: per-law Lean record (frozen vs corrected portfolio) and the proof portfolios, ASCII-rendered."""
    import hashlib
    from protected.phase3.lean3 import PORTFOLIO
    from tools.lean_ext3 import AFF_TAC, CANCEL, IDENT
    rows = []
    frozen = {}
    for f in AN.glob("lean_*.json"):
        if f.name.startswith("lean_ext_"):
            continue
        frozen.update({k: v for k, v in jload(f).items() if k != "_meta"})
    ext = {}
    for f in AN.glob("lean_ext_*.json"):
        ext.update({k: v for k, v in jload(f).items() if k != "_meta"})
    keys = sorted(set(frozen) | set(ext), key=lambda k: (k.split("||")[0], len(k), k))
    lines = [r"\begin{longtable}{@{}rp{0.46\linewidth}llll@{}}", r"\toprule",
             r"\# & law & class & declaration & frozen & corrected\\", r"\midrule", r"\endhead"]
    for i, k in enumerate(keys, 1):
        c, s = k.split("||")
        fz, ex = frozen.get(k, {}), ext.get(k, {})
        lines.append(f"{i} & {law_tex(s)} & {c} & {esc(ex.get('name', fz.get('name', '--')))} & "
                     f"{'lifted' if fz.get('lifted') else ('no' if fz else '--')} & "
                     f"{'lifted' if ex.get('lifted') else ('no' if ex else '--')}\\\\")
    lines += [r"\bottomrule", r"\end{longtable}"]
    write("tab_p3_lean.tex", "\n".join(lines) + "\n")
    SOURCES["tab_p3_lean.tex"] = "runs3/analysis/lean_*.json"

    def asc(s):
        for a, b in ASCII:
            s = s.replace(a, b)
        return s
    port = ["-- frozen portfolio (protected/phase3/lean3.py), tried in order with `first`:"]
    for cls, tacs in PORTFOLIO.items():
        port.append(f"--   {cls}:")
        port += [f"--     | {x}" for x in tacs]
    port += ["", "-- corrected portfolio (tools/lean_ext3.py), AFF:"] + [f"--     | {x}" for x in AFF_TAC]
    port += ["", "-- corrected portfolio, LOOP / QG: lemmas derived inside each proof,",
             "--     | (simp_all [lemmas]; done)", "--     | (simp_all [lemmas]; grind)",
             "--     | (subst_vars; simp_all [lemmas]; done)", "--     | grind [lemmas]", "--     | (aesop; done)",
             "-- derived lemmas (LOOP; QG uses lc, rc only):"]
    for x in (CANCEL + IDENT).rstrip().split("\n"):
        x = asc(x).rstrip()
        while len(x) > 96:                                       # wrap long lines for the page
            cut = x.rfind(" ", 0, 96)
            port.append(x[:cut])
            x = "      " + x[cut + 1:]
        port.append(x)
    write("lean_portfolios.tex", "\\begin{verbatim}\n" + "\n".join(port) + "\n\\end{verbatim}\n")
    for f in sorted(AN.glob("lean_ext_*/Ext3.lean")):
        h = hashlib.sha256(f.read_bytes()).hexdigest()
        mac("leanExtFileHash", h[:16], f"sha256 of {f.relative_to(LAB)} (first 16 hex)")
        mac("leanExtFile", esc(str(f.relative_to(LAB)).replace("\\", "/")), "path")
    ex1 = next((v for k, v in ext.items() if k.startswith("LOOP||") and v.get("lifted")), None)
    if ex1:
        mac("leanExampleAxioms", esc(", ".join(ex1.get("axioms", [])) or "none"), "axioms of the first lifted LOOP law")


def repro():
    """Appendix C/D: commits of the lab branch and the protected manifests (generated from git and the files)."""
    import subprocess
    log = subprocess.run(["git", "log", "--reverse", "--format=%h|%ci|%s"], cwd=LAB, capture_output=True, text=True,
                         encoding="utf-8").stdout.strip().split("\n")
    lines = [r"\begin{longtable}{@{}llp{0.62\linewidth}@{}}", r"\toprule", r"commit & time & subject\\", r"\midrule",
             r"\endhead"]
    for row in log:
        h, t, s = row.split("|", 2)
        lines.append(f"\\texttt{{{h}}} & {t[:16]} & {esc(s)}\\\\")
    lines += [r"\bottomrule", r"\end{longtable}"]
    write("tab_commits.tex", "\n".join(lines) + "\n")
    mac("nCommits", fmt(len(log)), "git log (lab repository)")
    br = subprocess.run(["git", "branch", "--show-current"], cwd=LAB, capture_output=True, text=True).stdout.strip()
    mac("labBranch", esc(br), "git branch --show-current")
    rows = []
    for m in ("protected/MANIFEST.sha256", "protected/MANIFEST2.sha256", "protected/phase3/MANIFEST3.sha256"):
        p = LAB / m
        for line in p.read_text().splitlines():
            h, f = line.split("  ", 1)
            rows.append((m.split("/")[-1], f, h[:16]))
    lines = [r"\begin{longtable}{@{}lp{0.50\linewidth}l@{}}", r"\toprule",
             r"manifest & protected file & SHA-256 (prefix)\\", r"\midrule", r"\endhead"]
    for m, f, h in rows:
        lines.append(f"{esc(m)} & \\nolinkurl{{{f}}} & \\texttt{{{h}}}\\\\")
    lines += [r"\bottomrule", r"\end{longtable}"]
    write("tab_manifests.tex", "\n".join(lines) + "\n")
    mac("nProtectedFiles", fmt(len(rows)), "lines of the three manifests")


def specs():
    """specification constants, read from the frozen code and spec files (never typed)."""
    from protected.phase3 import laws3 as L3
    from protected.phase3.check3 import facts, small_magmas
    from protected.phase3.run3 import K_SLOTS
    rc = L3.raw_counts()
    mac("pThreeRawEq", fmt(rc["raw_eq"]), "laws3.raw_counts()")
    mac("pThreeRawImp", fmt(rc["raw_imp"]), "laws3.raw_counts()")
    sm = small_magmas()
    mac("pThreeMagTwo", fmt(len(sm[2])), "check3.small_magmas()[2]")
    mac("pThreeMagThree", fmt(len(sm[3])), "check3.small_magmas()[3]")
    mac("pThreeFacts", fmt(len(facts())), "protected/phase3/facts3.json")
    mac("pThreeK", fmt(K_SLOTS), "run3.K_SLOTS")
    inc = jload(LAB / "protected" / "phase3" / "ledger3" / "incumbent_D3.json")
    mac("specTemperature", str(inc["temperature"]), "ledger3/incumbent_D3.json")
    mac("specTopP", str(inc["top_p"]), "ledger3/incumbent_D3.json")
    mac("specMaxTokens", str(inc["max_new_tokens"]), "ledger3/incumbent_D3.json")


def surprise():
    s = jload(AN / "surprise.json")
    if not s:
        return
    llm_sys = ("C-act", "C-tot", "C-shuf", "B1", "RL1", "S-1.7B", "C-base")
    found = {}
    for f in list((LAB / "runs3").glob("*/search-*/certified_*.json")) + list((LAB / "runs3").glob("*/burst-*/certified_*.json")):
        for k, r in jload(f).items():
            if r.get("status") == "certified" and not r.get("cross_domain"):
                found.setdefault(k, set()).add(f.parent.parent.name)
    llm = [k for k in s if any(x.startswith(llm_sys) for x in found.get(k, ()))]
    mac("pThreeSurpriseLaws", fmt(len(s)), "runs3/analysis/surprise.json")
    mac("pThreeSurpriseSamples", fmt(max(v["stat_samples"] for v in s.values())), "surprise.json stat_samples (max)")
    mac("pThreeSurpriseNever", fmt(sum(1 for v in s.values() if v["stat_count"] == 0)), "surprise.json stat_count == 0")
    mac("pThreeSurpriseLlmLaws", fmt(len(llm)), "laws found by an LLM system (surprise.json x certified files)")
    mac("pThreeSurpriseLlmNever", fmt(sum(1 for k in llm if s[k]["stat_count"] == 0)),
        "LLM-found laws never sampled by C-stat")
    lp = [s[k]["llm_logp_per_token"] for k in s if "llm_logp_per_token" in s[k]]
    if lp:
        mac("pThreeSurpriseLlmLogp", fmt(float(np.median(lp)), 2), "median llm_logp_per_token (untrained model)")


def rl_and_size():
    rl = jload(LAB / "runs3" / "RL1-0.6B" / "train_info.json")
    if rl and rl.get("rl"):
        h = rl["rl"]
        k = max(1, min(5, len(h) // 2))
        mac("pThreeRlSteps", fmt(len(h)), "runs3/RL1-0.6B/train_info.json rl")
        mac("pThreeRlB", fmt(rl["cfg"]["B"]), "train_info.json cfg.B")
        mac("pThreeRlG", fmt(rl["cfg"]["G"]), "train_info.json cfg.G")
        mac("pThreeRlRewardFirst", fmt(float(np.mean([x["mean_reward"] for x in h[:k]])), 3), f"mean of first {k} steps")
        mac("pThreeRlRewardLast", fmt(float(np.mean([x["mean_reward"] for x in h[-k:]])), 3), f"mean of last {k} steps")
        mac("pThreeRlCertified", fmt(sum(x["certified"] for x in h)), "sum of certified samples over RL steps")
        mac("pThreeRlSamples", fmt(len(h) * rl["cfg"]["B"] * rl["cfg"]["G"]), "steps x B x G")
        mac("pThreeRlMinutes", fmt(h[-1]["seconds"] / 60, 0), "train_info.json last seconds / 60")
    s17 = jload(LAB / "runs3" / "S-1.7B-r16" / "train_info.json")
    if s17:
        t = s17["train"]
        mac("pThreeSizeSteps", fmt(t["steps"]), "runs3/S-1.7B-r16/train_info.json")
        mac("pThreeSizeMinutes", fmt(t["seconds"] / 60, 0), "runs3/S-1.7B-r16/train_info.json seconds/60")
        mac("pThreeSizeLossFirst", fmt(t["loss_first10"], 2), "train_info.json loss_first10")
        mac("pThreeSizeLossLast", fmt(t["loss_last10"], 2), "train_info.json loss_last10")


def main():
    environment()
    rl_and_size()
    surprise()
    gpu_and_timing()
    appendix_lean()
    repro()
    specs()
    classes_and_tasks()
    systems()
    power()
    laws()
    comparisons()
    ledger()
    gate_and_decisions()
    body = "\n".join(f"\\newcommand{{\\{k}}}{{{v}}}" for k, v in sorted(MACROS.items()))
    write("p3_numbers.tex", "% generated by lab/paper_tools/make_p3_artifacts.py -- do not edit\n" + body + "\n")
    (GEN / "p3_sources.json").write_text(json.dumps(SOURCES, indent=1))
    print(f"{len(MACROS)} macros; files:", sorted(p.name for p in GEN.glob("*p3*")))


if __name__ == "__main__":
    main()
