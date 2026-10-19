### B:rem:omega-verify: Dissertation.PaperSpec.B.rem_omega_independent
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1ebdaaa645513bdc0 (pl-fp-v1:835541924c071f2cca8929012e5b4787632f0b4006bf706439486f11a67d9e07)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:54:54Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:40Z):
Reading of spec:Dissertation.PaperSpec.B.rem_omega_independent
Clause: "Remark 6.5: time independence makes the time modulus identically zero."
Paper: omega(tau) := max_{psi in {b,sigma,h,f}} sup_{|t-s|<=tau} sup_{theta in H, mu in P2(H)}
||psi(t,theta,mu) - psi(s,theta,mu)|| / (1 + |theta| + W2(mu, delta_0)) (eq. 6.3), with s, t in
[0,T]. "If the coefficients are time-independent then omega ≡ 0".

A faithful formal statement must contain:
- Setting: coefficients b, sigma, h, f on [0,T] x H x P2(H) (full-tuple law; or a general
  coefficient record) — any such coefficients.
- Hypothesis: time independence of b, sigma, h, f: psi(t,theta,mu) = psi(s,theta,mu) for all
  s,t in [0,T] (all theta, mu). Requiring it for all real s,t would be harmless if omega only
  looks at [0,T] (any coefficient on [0,T] has a time-independent extension with the same
  omega) — but if the Lean coefficient domain is all of R and omega reads [0,T] only, a
  hypothesis "for all t, s in R" is technically a stronger hypothesis; acceptable as a
  representation choice only if omega depends on [0,T] values alone.
- Conclusion: omega(tau) = 0 for every tau (every tau >= 0; or every tau > 0), i.e. omega
  identically zero as a function. The definition of omega in Lean must be the paper's (growth
  weight 1 + |theta| + W2(mu,delta_0), sup over |t-s| <= tau within [0,T], max over the four
  interior coefficients). Conventions: sup of an empty/unbounded set (Real.sSup junk) irrelevant
  here since all quotients are 0.
- Need not state the second sentence (remainder reduces to Reg) — that is a separate claim.
Comparison (verdict recorded 2026-10-19T03:41:58Z):
Comparison: spec:Dissertation.PaperSpec.B.rem_omega_independent (PaperSpec/B/Sec6.lean:173-177)

Lean: ∀ E, ν σ-finite on a countably generated E, n m d, T, C : Coeffs ν n m d,
TimeIndependent T C → ∀ τ : ℝ, timeModulus T C τ = 0.
- Hypothesis TimeIndependent T C (TimeModulusExamples.lean:128): ψ(t,θ,μ) = ψ(s,θ,μ) for all
  s, t ∈ [0,T], all θ, μ, for ψ ∈ {b, σ, h, f} — exactly the paper's notion on [0,T]; g not
  constrained. ✓
- Conclusion: timeModulus T C τ = 0 for every real τ (ω ≡ 0). ✓
- timeModulus (TimeModulus.lean:96) = max over b, σ, h, f of coeffModulus = ⨆ over t, s ∈ [0,T]
  with |t − s| ≤ τ, θ ∈ H, μ ∈ P₂(H) of ofReal(‖ψ(t,θ,μ) − ψ(s,θ,μ)‖ / (1 + ‖toL2 θ‖ + w2H(μ, δ₀))),
  valued in ℝ≥0∞ (no Real-sSup junk), with ‖toL2 θ‖ the Hilbert norm (nested WithLp 2) and w2H the
  W₂ of that norm; coefficient norms Euclidean/Frobenius/L²(ν). This is (6.3). ✓
- Setting: σ-finite, countably generated marks = §2.1's standing mark space. ✓
- Witness: TimeIndependent holds for the scalar linear benchmark (the instance App. D.3 cites). ✓
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:54:42Z): none
