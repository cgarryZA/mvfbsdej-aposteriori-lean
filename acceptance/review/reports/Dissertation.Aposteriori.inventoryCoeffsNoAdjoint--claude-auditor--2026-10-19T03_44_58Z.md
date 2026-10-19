### B:app:inv-admiss: Dissertation.Aposteriori.inventoryCoeffsNoAdjoint
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 42bc3ff7f4019d8ef9ce04674192f9ba (pl-fp-v1:5c090546fabab829feb55b1e2feb0dbd7e7cc0d0f9be361ed8c7c91a5648b1a1)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:58Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:18Z):
Reading of def:Dissertation.Aposteriori.inventoryCoeffsNoAdjoint
Paper notion: App D.2's counterfactual "without it [the mean-field adjoint term], an additional
restriction on abar would be required": the inventory coefficients with the backward mean term
-abar E[Y] removed from the driver, everything else unchanged:
  b = -kappa x - abar m_X(mu) - y/R, sigma = sigma0, h = h0,
  f = -kappa y + Q (x - m_X(mu)) + Qbar m_X(mu),   g = Q_T(x - m(rho)) + Qbar_T m(rho).
Then the pairing keeps the cross term -abar xbar ybar (no cancellation).
Faithful Lean: exactly inventoryCoeffs with the -abar m_Y(mu) term deleted from f (and nothing
else changed).
Comparison (verdict recorded 2026-10-19T03:41:41Z):
Lean (BenchmarkInventoryMonotone.lean:358-366): inventoryCoeffsNoAdjoint is inventoryCoeffs with
f _ θ μ := −κ y + Q (x − m_X(μ)) + Q̄ m_X(μ), i.e. the term −ā m_Y(μ) removed; b, σ, h, g
unchanged. Exactly my reading (the counterfactual "without the adjoint term"), with the same
generalisations as inventoryCoeffs (n-dimensional, h₀ ∈ L²(ν), Lean R⁻¹).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. Dimension: the definition is for ℝⁿ (m = n, any d) rather than scalar; the paper's model is
   the instance n = d = 1 (G = 1). Harmless: at n = d = 1 the maps are exactly the printed ones.
2. Jump coefficient: h₀ is any element of L²(ν;ℝⁿ); the paper's constant jump size on a
   finite-activity mark space is the instance h₀ = (constant function) with ν finite.
3. Means: m_X(μ), m_Y(μ) are components of the Bochner mean of μ on H (integrable for μ ∈ P₂);
   along the diagonal they are E[X], E[Y]; barycentre ρ = ∫ x dρ is m_T for g.
4. R⁻¹ uses Lean's 0⁻¹ = 0; only R > 0 is meaningful and is assumed wherever the coefficients
   are used.
5. The only difference from inventoryCoeffs is the deleted backward mean term -abar m_Y(mu) in f, as printed ("without it").
Disagreements with the author's review (shown 2026-10-19T03:44:02Z): none (same generalisations as inventoryCoeffs: n-dimensional, h₀ ∈ L²(ν) arbitrary; I recorded
them as representation choices).
