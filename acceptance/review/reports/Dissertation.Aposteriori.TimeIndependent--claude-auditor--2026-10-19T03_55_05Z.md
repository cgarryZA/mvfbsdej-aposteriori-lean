### B:rem:omega-verify: Dissertation.Aposteriori.TimeIndependent
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 51b1adb7b9fcc201030863ee1c63f7b8 (pl-fp-v1:968d15641cf738ca2046744ad93be1e42e07fe19993eceff8a3c30a08e3f98bb)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:55:05Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:40Z):
Reading of def:Dissertation.Aposteriori.TimeIndependent
Paper notion (Remark 6.5, App. D.3 joint admissibility): "the coefficients are
time-independent": psi(t,theta,mu) = psi(s,theta,mu) for all s, t in [0,T], theta in H,
mu in P2(H), for psi in {b, sigma, h, f} (g has no time argument).
A faithful Lean definition: a predicate on the coefficient record stating that b, sigma, h, f do
not depend on t (equality at all pairs of times; all points and laws). If the Lean coefficients are
defined for t in R, requiring independence on all of R is slightly stronger than the paper's
[0,T] notion; harmless when every consumer reads only [0,T] (constant extension). It should not
constrain g, nor require anything else (e.g. no law-independence).
Comparison (verdict recorded 2026-10-19T03:42:28Z):
Comparison: def:Dissertation.Aposteriori.TimeIndependent (Aposteriori/TimeModulusExamples.lean:128-132)

Lean: TimeIndependent T C := ∀ t, s ∈ [0,T], ∀ θ μ, C.b t θ μ = C.b s θ μ ∧ C.σ … ∧ C.h … ∧
C.f t θ μ = C.f s θ μ.
Against my reading: exactly the paper's notion — the four interior coefficients do not depend on
time on [0,T] (the coefficient domain); g unconstrained (it has no time argument); nothing else
(no law-independence) required. Since it reads only [0,T], no stronger-than-paper condition outside
the horizon. ✓
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:54:58Z): none
