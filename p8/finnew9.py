"""finite-model search for the accepted NEW laws of the generator runs (runs8/lawgen/*/certified.json), appended to
runs8/trust/fin.jsonl (same format as p8.trust9); prints how many have no exact finite model (Austin-type candidates)."""
import json, glob, sys, multiprocessing as mp
from p8 import trust9, common as K
if __name__ == "__main__":
    rec = trust9.records()
    laws = []
    for f in glob.glob("runs8/lawgen/*/certified.json"):
        for a in json.load(open(f))["artifacts"]:
            laws.append(a["G"])
    laws = sorted(set(laws))
    todo = [g for g in laws if g not in rec]
    print("accepted new laws of the generator runs:", len(laws), "; to search:", len(todo), flush=True)
    with mp.Pool(5) as pool, open(trust9.OUT / "fin.jsonl", "a") as fh:
        for n, r in enumerate(pool.imap_unordered(trust9._one, [(g, 0.6) for g in todo], chunksize=4)):
            fh.write(json.dumps(r) + "\n"); fh.flush()
            if (n + 1) % 400 == 0: print("  ", n + 1, flush=True)
    rec = trust9.records()
    nofin = [g for g in laws if not trust9.trusted(rec.get(g))]
    print("without an exact finite model:", len(nofin), "of", len(laws))
    json.dump({"written": K.now(), "laws": nofin}, open(trust9.OUT / "generated_nofin.json", "w"))
