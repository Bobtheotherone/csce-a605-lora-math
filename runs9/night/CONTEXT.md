# Night of 2026-12-01: order-five Austin problems — shared context for the research agents

## The objects
A magma law `x = t` (variables x,y,z; product `*`). An AUSTIN law has a nontrivial (necessarily infinite) model but
every FINITE model is trivial (one element). The Equational Theories Project (ETP) left these order-5 laws open
(each line: law, its dual = mirror image, status). Duals have mirrored models, so one member of each pair suffices.
- E13102 `x = y*((z*(x*(x*z)))*y)` / E33273 `x = (y*(((z*x)*x)*z))*y` — finite side CLAIMED SOLVED 2026-11-27
  (GitHub teorth/equational_theories issue #1533, singlelektron; Lean-checked by the author: every finite model is
  trivial). Use this theorem as a BLACK BOX (see below).
- E20911 `x = (y*y)*(((z*x)*x)*z)` / E25087 `x = (y*(x*(x*y)))*(z*z)` — infinite model known; finite side open.
- E23337 `x = ((y*x)*x)*(z*(x*z))` / E23354 `x = ((y*x)*y)*(x*(x*z))` — infinite model known; finite side open.
- E17260 `x = (y*x)*(z*(x*(z*z)))` / E28740 `x = (((y*y)*x)*y)*(x*z)` — infinite model known (Knuth-Bendix
  completion is a 2-rule convergent system: `(y*x)*(z*(x*(z*z))) -> x`, `x*(y*((z*(x*(z*z)))*(y*y))) -> z*(x*(z*z))`);
  finite side open.
- E23357 `x = ((y*x)*y)*(x*(y*z))` / E23653 `x = ((y*z)*x)*(z*(x*z))` — BOTH sides open.
- E9663 `x = y*((z*y)*(x*(x*y)))` / E36487 `x = (((y*x)*x)*(y*z))*y` — finite side proved trivial publicly; INFINITE
  side open: a nontrivial model (necessarily infinite) would make them Austin laws.

## The black box: the E13102/E33273 theorem and the loop it uses
In a finite model of E13102 (operation p), A_y(x)=p(y,p(x,y)) and C_z(x)=p(z,p(x,p(x,z))) satisfy A_y∘C_z=id; finiteness
makes them bijections, all A_y equal one permutation B. Then all translations are bijections and x∘y := L_x^{-1}(y)
(left division of p) is a loop with identity e, satisfying:
 (CIP) crossed inverse (x∘y)∘B(x) = y   [so B(x) is the right inverse of x];
 (SQ)  x∘(x∘y) = θ(x)∘y and x∘x = θ(x), with θ = B^{-2};
 (AUT) B(x∘y) = B(x)∘B(y);  (ALT) left and right alternative laws;  only e has a two-sided inverse.
The group step: J(x,y)=(y,Bx), U(x,y)=(x,x∘y), A(x,y)=(θx,y), C(x,y)=(Bx,By) on M×M satisfy J²=(JU)³=C,
(AJ)²=C⁻¹, A⁻¹UA=U², C central; with SL₂(ℤ/m) presentations (Behr–Mennicke, Mennicke) and transfer this forces C²=1,
so B²=1, so x∘x=x, so x=e.  CONSEQUENCE YOU MAY USE: if every finite model of law L carries a binary operation, definable
from * (and from inverse maps of bijections that exist because the model is finite), that satisfies E13102 or E33273,
then every finite model of L is trivial.  Also: any finite loop with an automorphism B satisfying (CIP), (SQ), (AUT)
is trivial (that is what the group step uses; check the precise hypotheses before relying on less).

## Worked example (Claude, 2026-12-01 evening): E20911 reduces to a loop identity
Finite model of E20911. (1) L_{y*y}∘h_z = id with h_z(x)=((z*x)*x)*z ⇒ h_z bijective, independent of z (=h), all L_{yy}
equal L=h⁻¹. (2) h(x)=L(x)*x (z:=x). (3) z:= a square a gives h(x)*a=h(x); h onto ⇒ every square is a right identity ⇒
there is ONE square e: y*y=e, m*e=m. (4) x:=L(c) in ((z*x)*x)*z=h(x) ⇒ every R_z onto ⇒ bijective. (5) c/z=((z*L(c))*L(c))
is a bijection of z ⇒ every L_a injective ⇒ M is a quasigroup. (6) x∘y := x*(e\y) is a loop with identity e,
x*y = x∘ρ(y) (ρ = right inverse), and the law becomes (★) ((z∘u)∘u)∘ρ(z) = λ(λ(u)) (λ = left inverse), which gives
u∘u = λλ(u). Conversely any loop with (★) gives a model of E20911 via x*y = x∘ρ(y).
E20911-finite-model ⊨ E33273 (⇒ trivial by the black box) ⟺ the loop has (CIP) with B=ρ ⟺ (given ★) right alternative.
Twee/Vampire jobs on "(★) ⊢ CIP" were started at 20:00 (results in runs9/vmrun/e20911_*).

## Machine results already in (do not repeat blindly)
- Vampire 5.1.2 with Dedekind axioms (injective⇔surjective for translations, squaring, subterm maps, pair maps; 900 s)
  and with idempotent-power axioms (3000 s): no proof for any of the ten open laws. For E17260 the three axioms for
  L_a, R_a, squaring SATURATE: they do not suffice.
- Certified Python provers (finite inverse rule, conditional injectivity, Twee as engine): no proof.
- Finite models: none in a*b = a·f(a⁻¹b) on groups of order ≤ 40, none of shape φ(a)·ψ(b) on groups ≤ 11, none
  linear of any dimension; Vampire finite-model building: no model of size ≤ 9 (E23337, E23354, E23357, E23653),
  ≤ 10 (E20911, E25087), ≤ 11 (E13102, E17260, E28740, E33273).

## Tools (all from the lab directory, after `. ../../labenv.sh`; Python is "$PY")
- Provers on the cloud VM (16 cores, shared by everybody tonight; at most 14 jobs run at once, extra jobs queue):
    "$PY" -m p9.vmrun submit FILE.p --prover twee|vampire|eprover|vfmb --secs 900 --tag YOURID_name
    "$PY" -m p9.vmrun wait --tag YOURID_name --prover twee --max-wait 1200 --lines 200
    "$PY" -m p9.vmrun collect --prefix YOURID          (statuses)
  TPTP CNF, product written m(X,Y), variables capitalised, e.g.
    cnf(law, axiom, X = m(m(Y,Y),m(m(m(Z,X),X),Z))).   cnf(goal, negated_conjecture, a != b).
  Twee: unit equalities only (good for loops/quasigroups with division operators ld, rd). Vampire/E: full FOL (fof),
  so you can state "if this map is onto then it is one-to-one" axioms (sound in finite models).  vfmb = finite model
  building (sizes 2,3,...): its "Satisfiable" output contains a finite model.
  "Unsatisfiable"/"Theorem" = the goal is proved; "Satisfiable"/"CounterSatisfiable" with saturation = NOT provable from
  those axioms (useful information too).
- Light local Python only (see rules).

## RULES (binding; the machine was crashed by memory once — the user: "DO NOT CRASH THIS COMPUTER AGAIN")
1. Local commands: single process, small: prefix every local Python run with `ulimit -v 2000000; timeout 300 nice -n 19`.
   No loops over thousands of cases locally, no numpy arrays above 100 MB, no multiprocessing, no GPU.
2. Heavy work (provers, model search) only on the VM via p9.vmrun; at most 3 of YOUR jobs submitted at a time; at most
   1200 s each.
3. Write only inside your own folder runs9/night/<YOURID>/ (and runs9/vmrun/ which the tool writes). Do not edit any
   code under p9/, p8/, protected/; do not touch other processes; never kill anything you did not start; no installs,
   no sudo, no git, no web downloads.
4. Do not spawn further agents.
5. Soundness: an axiom you give a prover must hold in EVERY finite model of the law (say why), otherwise the "proof" is
   worthless. Keep every TPTP file you used, with a one-line comment per axiom saying why it is sound.
6. Write your findings to runs9/night/<YOURID>/REPORT.md as you go (so nothing is lost if you are stopped).
