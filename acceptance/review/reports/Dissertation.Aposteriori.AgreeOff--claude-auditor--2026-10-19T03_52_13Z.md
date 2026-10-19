### B:rem:nodewise: Dissertation.Aposteriori.AgreeOff
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 61bc3a3e2f46c5460000000000000000 (pl-fp-v1:a69d5996317f38243ff7b0e458e080ab0ea830382e33ef2a49c2e6f6856e2d09)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:13Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:40Z):
# Reading: def:Dissertation.Aposteriori.AgreeOff
Paper notion (Remark 3.2, body.tex:372-406): two coefficient choices that differ only on an
exceptional (Lebesgue-null) time-set "define the same continuous-time model but may give different
discrete ones". AgreeOff (by its name) must be the relation "coefficient system c' agrees with c off
a time set S": for every time t NOT in S (in [0,T], or in the Lean time domain), every point
theta in H and every law mu in P_2(H),
  c'.b t theta mu = c.b t theta mu, c'.sigma ... = c.sigma ..., c'.h ... = c.h ..., c'.f ... = c.f ...
and the time-free data are untouched: c'.g = c.g (terminal datum g(x,rho)) and, if the Lean
coefficient record carries it, the initial datum xi0 too. (The jump coefficient h is L^2(nu)-valued:
equality in L^2(nu), i.e. nu-a.e. in e, is the right notion; equality as Lp elements is fine.)
Edge cases that would make it wrong: requiring agreement only a.e. in t (then it is no longer
"off S"), omitting g (then the continuous model is not the same), quantifying only over diagonal
inputs (weaker, but still harmless for the remark's purpose if it covers every theta,mu), or
building "S is Lebesgue-null" into it or not: the paper's use is with S null; nullness may be a
separate hypothesis where AgreeOff is used. Either is acceptable if the propositions using it add
nullness where the paper means it.
Faithful Lean definition: a Prop (structure) with fields per interior coefficient
  forall t, t notin S -> forall theta mu, c'.psi t theta mu = c.psi t theta mu  (psi in {b,sigma,h,f})
and c'.g = c.g (and xi0, if present).
Comparison (verdict recorded 2026-10-19T03:39:01Z):
# Comparison: def:Dissertation.Aposteriori.AgreeOff (RedefineInvariant.lean:67-75)
Reading: c' agrees with c off S: for t ∉ S, all θ, μ, the interior coefficients b, σ, h, f agree;
g agrees; (ξ0 if in the record); nullness may be separate.
Lean: structure AgreeOff S C C' : Prop with fields
  b/σ/h/f : ∀ t ∉ S, ∀ θ μ, C'.ψ t θ μ = C.ψ t θ μ;   g : C'.g = C.g.
- Every interior coefficient, every t ∉ S (t ranges over ℝ, the Lean time type), every θ ∈ H and
  every μ ∈ P2(H): matches.
- g equal: matches. The Coeffs record has no ξ0 (the initial datum is a separate argument
  elsewhere), so nothing is missing.
- h equality is equality of Lp elements (ν-a.e. classes): the right notion.
- Nullness of S is not built in; where the paper uses it (rem_nodewise_redefine) it is a separate
  conjunct `volume S = 0`. Fine.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:52:08Z): none
