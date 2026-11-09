"""Phase 6 record updates (dated), on top of phase 5's record5 (which stays frozen).

2026-11-09 ~10:05, record check by a web agent (public pages only):
  * E5834 / E40037 (Table 20.2): Twee proved them to force x = y -- stated only in the Trace-Tree repository's
    same_resource_atp_baselines_20260904/README.md (the blueprint still lists them as open).  RESOLVED (trivial).
  * E5833 / E40070: open in every source checked (blueprint, Trace-Tree v3 + repo web UI, ALPS + repo, web search,
    Zulip archive up to Feb 2026).  Our symbolic baseline S-mask certified a clause model at 09:47 -- credited to the
    symbolic engine, not to the LoRA.

2026-11-09 10:12-11:06, independent verification (one agent per class, own code, did not read the lab; exhaustive +
adversarial concrete tests; complete core-Lean-4.35.0 proofs, no sorry / native_decide; every Lean file re-compiled
by the lab agent, exit 0, standard axioms only).  Files: proofs/phase6/<law>/.  Each model is a least-fixed-point
trace-tree clause model (free magma on one atom with exceptional products); the dual law holds in the opposite magma.
  E5833  / E40070  S-mask  S(z,x,w) & S(w,y,u) => C(y,<x,<y,u>>,x)                       E5833Trace.lean 8deb127f
  E36514 / E9603   S-mask  S(y,x,w) & S(x,z,u) => C(<<w,y>,u>,y,x)                       E36514.lean     1e9c7b46
  E11205 / E35100  S-mask  S(x,y,w) & S(z,y,u) => C(y,<<y,w>,u>,x)                       E11205_TraceTree e2c6814d
  E11280 / E34778  S-mask  S(z,y,w) & S(x,y,u) => C(y,<<y,w>,u>,x)                       E11280.lean     77f81d4c
  E21714 / E24200  S-mask  S(y,x,w) & S(x,z,u) => C(<y,w>,<x,u>,x)                       E21714.lean     97173d40
  E5837  / E40221  S-patch 2 clauses (main mask clause + one patch clause, see NOTEBOOK)  E5837.lean      2532adea
Table 20.2 pairs (finite models trivial per the ETP): with these infinite models they are AUSTIN laws.
E21714/E24200 is a Table 20.3 pair: the result is "a nontrivial (infinite) model exists"; the finite side stays open.
ALL SIX CLASSES: SYMBOLIC credit (S-mask / S-patch = Trace-Tree's published method re-implemented with our checker).
None is credited to the LoRA.

2026-11-09 11:25-11:30, record check (web agents, public Markdown pages only, STATUS ONLY -- no construction read):
  The public, unrefereed repository github.com/YanbiaoLab/Order5-Austin-Law-Proofs (same GitHub org as Trace-Tree;
  batches archived 2026-09-09..09-17, README status "as of 2026-09-15/17") CLAIMS, for the 130 order-5 laws:
  122 nontrivial infinite models archived, 4 proved impossible, 4 awaiting certificates; 10 laws open on the finite
  side.  All six classes above are among its claims (E5833/E40070 in the "Aurora-56" batch of 2026-09-09;
  E21714/E24200 also with a Lean finite-triviality proof, i.e. claimed Austin, 2026-09-11).  The ETP blueprint still
  lists all of them as open.  => Our six results are INDEPENDENT RE-DERIVATIONS (with independent Lean proofs) of
  unrefereed Sep-2026 claims, NOT new mathematics.  The 10:05 check (E5833 "open in every source") missed this repo.
  Still open in EVERY public record found (ETP + Trace-Tree + ALPS + Order5 repo), among the 84:
    infinite side (no model anywhere): E9663/E36487 (Table 20.2) and E23357/E23653 (Table 20.3)
    finite side (Table 20.3, nontrivial finite model unknown): E13102/E33273, E20911/E25087, E23337/E23354,
    E23357/E23653
  Claimed impossible (law forces x = y): E5834/E40037, E12294/E33856.
"""
RESOLVED_TRIVIAL_TWEE = [5834, 40037]
SYMBOLIC_PROVISIONAL = []
SYMBOLIC_VERIFIED_AUSTIN = [5833, 40070, 36514, 9603, 11205, 35100, 11280, 34778, 5837, 40221]
SYMBOLIC_VERIFIED_INFINITE_T203 = [21714, 24200]
SYMBOLIC_VERIFIED = SYMBOLIC_VERIFIED_AUSTIN + SYMBOLIC_VERIFIED_INFINITE_T203
# Status-only snapshot of github.com/YanbiaoLab/Order5-Austin-Law-Proofs (unrefereed; read 2026-11-09 11:28)
ORDER5_REPO_IMPOSSIBLE = [5834, 40037, 12294, 33856]
OPEN_EVERYWHERE_INFINITE = [9663, 36487, 23357, 23653]
OPEN_EVERYWHERE_FINITE = [13102, 33273, 20911, 25087, 23337, 23354, 23357, 23653]
