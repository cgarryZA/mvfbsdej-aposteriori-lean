### B:sec2:progressive: Dissertation.WellPosedness.System.CrossEval
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash c32e743968a018740000000000000000 (pl-fp-v1:7da7095ff71fcad22444215e5622f225b575148af29e77b2341a322f849929fc)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:53:27Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
# Reading: def:Dissertation.WellPosedness.System.CrossEval
Paper notion (B §2.4, body.tex:207-232, and §2.2): coefficient evaluations psi(t, Theta, mu) at an
input tuple and a law, "along D_t", with the law argument possibly NOT the tuple's own law (cross
evaluation: in the Lipschitz/stability splittings one evaluates psi(t, Theta, mu') with mu' the law
of another tuple; at the process level along a law flow s -> mu_s). The measurability content of
§2.4 is: for a progressive (resp. predictable) tuple process Theta and a Borel deterministic law flow
mu: [0,T] -> P_2(H), the evaluation (t, omega) |-> psi(t, Theta_t(omega), mu_t) is progressive
(resp. predictable for h at Theta^-).
A faithful CrossEval must therefore be either
 (a) the evaluated process itself: (t, omega) |-> psi(t, Theta_t(omega), mu_t) for psi in
     {b, sigma, h, f}, with Theta a tuple process and mu a law flow (any flow, not necessarily the
     law of Theta) - exact evaluation, no modification; or
 (b) a structure bundling a tuple process with a law flow (and the flow's Borel measurability,
     t |-> mu_t Borel into P_2(H)), whose use evaluates the coefficients as in (a).
Edge cases: the law flow must be deterministic (a function of t only), measurable for the Borel
sigma-algebra of P_2(H); the evaluation time must be the same t as the tuple's time; for h the
evaluation should be at the predictable version Theta^- when the predictable claim is made. If
CrossEval carries extra hypotheses (integrability, the flow being the law of Theta), they must be
harmless for the propositions that use it.
Comparison (verdict recorded 2026-10-19T03:48:54Z):
# Comparison: def:Dissertation.WellPosedness.System.CrossEval (CrossEval.lean, structure)
Lean: CrossEval ℱ P T C X Y Z U γ : Prop with fields jump_rep (for a.e. s ∈ [0,T], a.s.,
e ↦ γ(s, ω, e) = C.h s (tupleAt s ω) (lawP2 P (tupleAt s)) in L²(ν)); b_meas/b_prog, σ_meas/σ_prog,
f_meas/f_prog (driftProc, diffusionProc, driverProc — the evaluations
1_{[0,T]}(s) ψ(s, Θ_s(ω), Law Θ_s) — jointly and progressively measurable); h_meas/h_prog
(jumpProc = 1_{[0,T]} γ jointly measurable and marked progressive).
- My reading: either the evaluated processes or a bundle of tuple + law flow; evaluation exact; law
  flow deterministic Borel (any flow), extra conditions harmless if the flow is the tuple's law.
- The Lean is the measurability predicate "(2.5) for the coefficients C along the tuple Θ" (C need
  not be the system Θ solves — hence "cross"). Evaluation is exact (no modification), at the same
  time s, with the tuple's own law Law Θ_s (the D_t convention of the paper; the junk Dirac 0 only
  where Θ_s ∉ L²); the law is deterministic in s. Matches the paper's notion.
- Jump part as a jointly measurable marked-progressive representative at (Θ_s, Law Θ_s), for a.e.
  s — the paper's Fubini-isometry representative convention; it is weaker than predictability at
  Θ⁻ but defines the same compensated-Poisson integrand class for the paper's tuples (see
  CoeffRegular); predictability is the separate claim sec2_predictable_jump.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. CrossEval is a Prop (the measurability (2.5) of C's evaluations along a given tuple), not a data
   bundle; the evaluated processes are driftProc/diffusionProc/driverProc, exact evaluations with 0
   off [0,T].
2. The law argument is the tuple's actual law at each time (D_t diagonal), the paper's convention;
   lawP2's Dirac 0 appears only at times where the slice is not square integrable.
3. The jump coefficient is represented by a jointly measurable, marked-progressive γ equal to
   h(s, Θ_s, ·, Law Θ_s) in L²(ν) for a.e. s, a.s. (the Fubini-isometry representative), instead of
   a predictable evaluation at Θ⁻; same L²(dt⊗dP⊗ν) class for the paper's tuples.
4. Joint measurability is asserted in addition to progressive measurability (redundant).
Disagreements with the author's review (shown 2026-10-19T03:53:20Z): No disagreement with the description. Additions the review should carry: μ_s is the tuple's actual
law lawP2 P Θ_s (Dirac 0 where Θ_s is not square integrable), not CWP Lemma A.1's Borel
representative; and the jump part (a marked-progressive representative at Θ_s, μ_s) is weaker than
CWP (2.5)'s predictability at (Θ_{s−}, μ⁻_s), harmless because both give the same
L²(dt⊗dP⊗ν) integrand for the paper's tuples and the predictable form is stated separately.
