### B:ssec:sine: Dissertation.Aposteriori.sineCellRem
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 6d14f47a11e32656429f317dbc6be16d (pl-fp-v1:87032746f04bed8253643bdefeccf9b22261909f95072d219de733f26f2b9a2c)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:54:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
# Reading: def:Dissertation.Aposteriori.sineCellRem
Paper notion (body.tex:1338-1352): the sine benchmark's exact discrete solution has a nonzero
Kunita-Watanabe remainder M^pi (Lemma 3.4 projection); "cell remainder" = the one-step (one grid
cell [t_i, t_{i+1}]) remainder of the projection. With dX_i := sigma0 dW_i + h0 dNt_i,
phi := E e^{i k dX_i}, Gamma_i := Psi_i e^{i k X_i} (Psi_i = phi^{N-i}), the exact tuple is
  Y_i = A_i X_i + eps Im Gamma_i,  Z_i = A_{i+1} sigma0 + eps k sigma0 Re Gamma_i,
  U_i = A_{i+1} h0 + eps Im(Gamma_i (e^{i k h0} - 1))    (single mark of mass lambda = nu(E)),
and the KW remainder increment is
  dM_i = eps Im( Gamma_i * [ phi^{-1} e^{i k dX_i} - 1 - i k sigma0 dW_i - (e^{i k h0} - 1) dNt_i ] ).
A faithful sineCellRem must be this remainder (either the complex bracket
R(dW, dNt) := phi^{-1} e^{i k (sigma0 dW + h0 dNt)} - 1 - i k sigma0 dW - (e^{i k h0} - 1) dNt,
which is centred and orthogonal to dW and dNt, or its real-valued image dM_i) - i.e. the part of
the centred one-step increment of the exact Y orthogonal to the Brownian and compensated-Poisson
ranges, per Lemma 3.4. Edge cases: the projection coefficients must be the exact ones
(Z coefficient E[R dW]/tau, U coefficient E[R dNt]/(lambda tau)); for general nu the jump part is
int (e^{i k h0(e)} - 1) dNt(de).
Comparison (verdict recorded 2026-10-19T03:51:53Z):
# Comparison: def:Dissertation.Aposteriori.sineCellRem (BenchmarkSineRemainder.lean:284-297)
Lean: Rᵢ(ω) = e^{ik ξᵢ} − φ − φ (i k σ₀ ΔWᵢ + J(cos(kh₀) − 1) + i J(sin(kh₀))), with
ξᵢ = levyCellMap over (tᵢ, tᵢ₊₁] (tᵢ = gridNode τ i = iτ) of sineFwdIntegrand = σ₀ΔWᵢ + ∫h₀ dÑ,
ΔWᵢ = cell map of brownianUnit 0, J(u) = cell map of (0, u) = ∫_{(tᵢ,tᵢ₊₁]}∫ u dÑ, φ = sineStepChar
(exp(τψ(k))). So J(Re γ) + i J(Im γ) = J(γ), γ = e^{ikh₀} − 1.
- My reading: the one-cell KW remainder: the bracket
  φ⁻¹e^{ikξ} − 1 − ikσ₀ΔW − (e^{ikh₀} − 1)ΔÑ (complex), or its real image dMᵢ.
- The Lean's Rᵢ = φ · (my bracket) (for general ν, (e^{ikh₀}−1)ΔÑ is J(γ)); it is the centred
  e^{ikξᵢ} − φ minus its projection φ(ikσ₀ΔWᵢ + J(γ)) onto the Brownian and compensated-Poisson
  first chaos (E[e^{ikξ}ΔW] = ikσ₀τφ, E[e^{ikξ}J(u)] = τφ∫γu dν), i.e. the Lemma 3.4 remainder of
  e^{ikξᵢ}. The normalisation differs from my bracket by the deterministic nonzero factor φ, which
  sineDMbar compensates by using Ψᵢ₊₁ (= Ψᵢ φ⁻¹) instead of Ψᵢ: εIm(Ψᵢ₊₁e^{ikXᵢ}Rᵢ) =
  εIm(Ψᵢe^{ikXᵢ}·bracket), my dMᵢ. Exact projection coefficients: yes.
- Edge cases: φ = exp(·) ≠ 0; cell map uses a representative of the compensated integral (a.s.
  object); the cell (iτ, (i+1)τ] with the caller's τ = T/N.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. The remainder is normalised as Rᵢ = e^{ikξᵢ} − φ − φ(ikσ₀ΔWᵢ + J(γ)) = φ·[φ⁻¹e^{ikξᵢ} − 1 −
   ikσ₀ΔWᵢ − J(γ)], i.e. the Kunita–Watanabe remainder of e^{ikξᵢ} rather than of φ⁻¹e^{ikξᵢ}; the
   factor φ ≠ 0 is deterministic, and sineDMbar multiplies by Ψᵢ₊₁ = Ψᵢφ⁻¹, so ΔM̄ᵢ is the paper's
   remainder of the exact Y.
2. The jump part is J(γ) = ∫(e^{ikh₀(e)} − 1) Ñ(de) over the cell, split into J(Re γ) + i J(Im γ),
   for a general jump profile h₀ ∈ L²(ν); the printed single-mark (e^{ikh₀} − 1)ΔÑᵢ is the instance.
3. Cell maps are fixed representatives of the stochastic integrals (a.s. objects).
Disagreements with the author's review (shown 2026-10-19T03:53:54Z): No disagreement. Addition: the review could say that this Rᵢ is φ times the Kunita–Watanabe
remainder of φ⁻¹e^{ikξᵢ} (the normalisation of the printed Ψᵢ-based closed form), which is why
sineDMbar carries Ψᵢ₊₁ = Ψᵢφ⁻¹; with that, ε Im(Ψᵢ₊₁e^{ikXᵢ}Rᵢ) is exactly the remainder of the
exact Y given by Lemma 3.4.
