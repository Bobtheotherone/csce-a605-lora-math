ultrathink. You are taking over a research project with a fresh start and a free hand.

**The goal.** A serendipitous mathematical discovery made by a LoRA-adapted language model, within the framework of
David Rathbun and Radames Mercado-Barbosa. The framework is the paper "Mathematical Discovery from Certified
Obstructions" and its implementation specification, both in `framework/`.

**What you are given.** A previous agent worked on this for seven phases and did not find a LoRA-made discovery.
Everything it learned is in this package: findings, code, data, proofs, and the few rules that hold whatever you
build.

**How to start.** Read `README.md`, then `INVARIANTS.md` and `HANDOFF.md`.
- `INVARIANTS.md` Part A is the only fixed set of rules. Part B lists verified facts, so you do not have to rediscover
  them.
- Everything else is your decision: the problem family, the model, the proposal language, how you train
  (supervised, expert iteration, RL, test-time training), how you search, and what you keep or discard from the
  previous work.
- The earlier plans, ladders and pre-registrations are history, not obligations.
- Apply rigour when you claim a result, not as a gate before you explore.

**What I ask of you.**
- **Before your first long GPU run,** send me a short plan: what you will try and why. Include, in one batch, any
  downloads or installs you need, each with its name, source and size.
- **Report back** in any of these cases:
  - you have a certified result on an open entry;
  - you have a clear negative result;
  - every few GPU-hours, with a short status.
- For every result, say what is checker-accepted and what is Lean-verified. Say what is open in today's public
  record. Say whether the LoRA or a control gets the credit.

**The machine.** It is a laptop. It stays plugged in, but it is shared with another LLM. When I say I need the GPU or
the CPU, stop your jobs at once, and start nothing until I say so.

**Where things are.** The project folder is `D:\Claude\Project_LoRA`, and the lab is in `lab/`. If you work
somewhere else, restore the lab with `git clone lab_repo.bundle lab`. `HANDOFF.md` §6 lists the large assets that are
not in this package.
