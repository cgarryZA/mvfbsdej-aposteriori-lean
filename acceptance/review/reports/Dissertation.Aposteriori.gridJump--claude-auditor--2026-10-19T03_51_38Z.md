### B:abstract, B:def:incr-adm, B:lem:kw, B:rem:finiteinf, B:sec3:kw-unique, B:sec8:lsmc-identities, B:sec:scheme: Dissertation.Aposteriori.gridJump
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9fdaa46d9b9994999f57a196fa0ee1e2 (pl-fp-v1:fa3af5b3ca1026a51ecc664dd69b60aafe3fe108aca4190f893434104b0f56af)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:38Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:30Z):
# Reading (locked): def gridJump

Paper notion: Definition 3.3: DeltaNt_i(de) := Nt((t_i,t_{i+1}], de), and the one-step jump
integral int_E a DeltaNt_i = int_{(t_i,t_{i+1}] x E} a(e) Nt(ds,de) for an F_{t_i}-measurable
square-integrable L^2(nu)-integrand a (or a deterministic a in L^2(nu)), with
E_i[int a DeltaNt_i]=0 and conditional isometry E_i[(int a DeltaNt_i)(int a' DeltaNt_i)^T]
= tau int a a'^T dnu. For sigma-finite nu (nu(E)=inf allowed), int a DeltaNt_i is NOT
int a dN - tau int a dnu in general (a need not be in L^1(nu)); it must be the compensated-Poisson
L^2 integral (limit of integrals over sets of finite nu-measure, or isometric extension).
Faithful Lean definition: for the cell (t_i,t_{i+1}] of the uniform grid t_i = iT/N, the
compensated Poisson integral of the integrand over that cell, valued in R^m (componentwise for
vector integrands), defined for all a in L^2(nu) (deterministic) or a in L^2(Omega,F_{t_i};
L^2(nu;R^m)) (random, F_{t_i}-measurable, constant in time on the cell), agreeing with
sum-over-jumps minus compensator for a in L^1 cap L^2(nu). Junk risk: a definition by
uncompensated Bochner integrals that silently gives 0 when a is not nu-integrable (e.g. the
infinite-activity case) would be wrong at nu(E)=inf.
Comparison (verdict recorded 2026-10-19T03:45:44Z):
# Comparison: def gridJump (Dissertation/Aposteriori/Def33.lean:82-87)

Lean: gridJump i (ha : MemLp a 2 P) (ham : StronglyMeasurable[F_{t_i}] a) for a : Omega -> L^2(nu)
:= ((step_i).restrict jumpIntegrand).I (toLpMeas a) as a function (coeFn of an L^2(P) class), where
step_i = levyL2GridStepOver at node i of levyL2GridDriversEnl: the L2IncrementStep from
F_{i tau} to F_{(i+1) tau} with step tau, built (levyL2StepOver = L2IncrementStep.ofIsonormal) as the
continuous linear extension of sum_k 1_{B_k} h_k |-> sum_k 1_{B_k} levyCellMap h_k from simple
F_{t_i}-measurable integrands to all square-integrable F_{t_i}-measurable integrands in
R^d x_2 L^2(nu); restrict along jumpIntegrand (u |-> (0,u)) takes the jump component.
levyCellMap (0,u) =ae compensatedProfile D.N u t_i t_{i+1} (LevyStochCalc: L^2(P)-limit of
compensated simple-profile step integrals for u in L^2(nu); sigma-finite nu, any total mass).
gridJump_indicator_ae_eq: gridJump(1_s u) =ae 1_s * int_{(t_i,t_{i+1}]} int u dNt.
Against my reading:
* Compensated-Poisson L^2 integral over (t_i,t_{i+1}] of a random F_{t_i}-measurable L^2(nu)
  integrand, by isometric extension (L2IncrementStep.norm_sq: ||I U||^2 = tau ||U||^2): matches; no
  reliance on int a dN - tau int a dnu, so valid at nu(E) = inf.
* Conditional mean zero / isometry identities are proved theorems (condExp_gridJump, step
  properties), consistent with Definition 3.3.
* Scalar profiles a : Omega -> L^2(nu) (R^m-valued integrals componentwise): representation.
* Value is a representative of an L^2(P) class (a.e.-defined) and depends on a through its a.e.
  class: harmless, all uses are a.e.
* Requires a strongly F_{t_i}-measurable representative (not just a.e.): harmless (augmented
  filtration; representatives exist).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) The integral of a random F_{t_i}-measurable integrand over the cell is
the continuous linear extension, isometric up to the factor tau, of 1_B u |-> 1_B * (compensated
integral of u over (t_i, t_{i+1}]) from simple integrands. That is the standard L^2 construction
and valid for sigma-finite nu with nu(E) = inf. (2) The profiles are scalar a : Omega -> L^2(nu),
with vector integrals taken componentwise. (3) The value is a representative of an L^2(P) class,
determined a.e., and a must be strongly F_{t_i}-measurable as a function. Both are harmless
because every use is a.e.
Disagreements with the author's review (shown 2026-10-19T03:51:32Z): none
