### B:subsec:fulllaw: Dissertation.Aposteriori.coeffModulusSL
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash d42d3405737809f4bbe619bbc32974b5 (pl-fp-v1:309596d86a6b48b621a3b206d277b42a81d9036fcd95c760f33f8592e83cb5e5)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:56:24Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
Reading of def:Dissertation.Aposteriori.coeffModulusSL
Paper notion: the state-law version of the time modulus (6.3):
  omega(tau) = max over psi in {b, sigma, h, f} of sup_{s,t in [0,T], |t-s| <= tau}
     sup_{theta in H, rho in P2(R^n)} ||psi(t,theta,rho) - psi(s,theta,rho)|| / (1 + |theta| +
     W2(rho, delta_0)),
coefficient norms: Euclidean (b, f), Frobenius (sigma), L2(nu) (h); |theta| the Hilbert norm on H.
A faithful Lean definition must compute this quantity. Edge cases: in Lean, sSup of an unbounded
set of reals is 0 (junk) and sSup ∅ = 0; if the definition uses Real sSup/iSup without a
boundedness proviso, an unbounded modulus silently becomes 0 (then "omega -> 0" or
"omega <= C tau^a" could hold vacuously). Faithful options: values in ℝ≥0∞ / EReal, or a
definition used only together with a boundedness hypothesis, or the uses phrased so the junk
cannot help. The growth weight must be 1 + |theta| + W2(rho, delta_0) with W2 on P2(R^n),
and s,t restricted to [0,T] (or the coefficient domain).
Comparison (verdict recorded 2026-10-19T03:46:22Z):
Comparison: def:Dissertation.Aposteriori.coeffModulusSL (Aposteriori/StateLawTransfer.lean:311-318)

Lean: coeffModulusSL T ψ̃ τ = ⨆ over t, s ∈ [0,T] with |t − s| ≤ τ, θ ∈ H, ρ ∈ P₂(ℝⁿ) of
ofReal(‖ψ̃(t,θ,ρ) − ψ̃(s,θ,ρ)‖ / (1 + ‖toL2 θ‖ + W₂(ρ, δ₀))), in ℝ≥0∞.
Against my reading: the one-coefficient time modulus of (6.3) in the state-law case: s, t ∈ [0,T],
|t − s| ≤ τ, growth weight 1 + |θ|_H (Hilbert norm via toL2) + W₂(ρ, δ₀) with the Euclidean W₂ on
P₂(ℝⁿ), the coefficient's own norm (Euclidean/Frobenius/L²(ν)). ✓ The max over ψ is taken in
StateLawTimeRegular. Values in ℝ≥0∞ — no junk sup (the concern of my reading is avoided). For τ < 0
the index set is empty and the value 0 — irrelevant (only τ → 0⁺ is used).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:56:18Z): none
