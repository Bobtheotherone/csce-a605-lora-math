"""Phase 6 record updates (dated), on top of phase 5's record5 (which stays frozen).

2026-11-09 ~10:05, record check by a web agent (public pages only):
  * E5834 / E40037 (Table 20.2): Twee proved them to force x = y -- stated only in the Trace-Tree repository's
    same_resource_atp_baselines_20260904/README.md (the blueprint still lists them as open).  RESOLVED (trivial).
  * E5833 / E40070: open in every source checked (blueprint, Trace-Tree v3 + repo web UI, ALPS + repo, web search,
    Zulip archive up to Feb 2026).  Our symbolic baseline S-mask certified a clause model at 09:47 (PROVISIONAL,
    vetting in progress) -- credited to the symbolic engine, not to the LoRA.
"""
RESOLVED_TRIVIAL_TWEE = [5834, 40037]
SYMBOLIC_PROVISIONAL = [5833, 40070]
