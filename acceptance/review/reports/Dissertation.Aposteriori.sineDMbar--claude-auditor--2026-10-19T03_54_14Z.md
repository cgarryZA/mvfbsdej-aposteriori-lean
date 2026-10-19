### B:ssec:sine: Dissertation.Aposteriori.sineDMbar
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 39123dbaca6cd6a0ce366762efc3da80 (pl-fp-v1:3209907ae1af8b7c14e8f6f4311522c2a2fbd2ee7f3049242d1fcdb655b5451d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:54:14Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
# Reading: def:Dissertation.Aposteriori.sineDMbar
Paper notion (body.tex:1338-1352): the exact discrete orthogonal-martingale increment dM^pi_i of the
sine benchmark (the Kunita-Watanabe remainder of Lemma 3.4 for the centred increment of the exact
Y), which the paper asserts is nonzero. With dX_i = sigma0 dW_i + h0 dNt_i, phi the one-step
characteristic factor, Gamma_i = Psi_i e^{i k X_i}:
  dM_i = Y_{i+1} - Y_i + f_i tau - Z_i dW_i - U_i dNt_i
       = eps Im( Gamma_i [ phi^{-1} e^{i k dX_i} - 1 - i k sigma0 dW_i - (e^{i k h0} - 1) dNt_i ] )
(the A-terms cancel: A_{i+1}(dX_i - sigma0 dW_i - h0 dNt_i) = 0). A faithful sineDMbar ("bar" = the
exact tuple's value) must be this random variable at step i as a function of X_i, dW_i, dNt_i
(and N, i via Psi_i, tau), in exactly this form (or an equal expression). Edge cases: phi != 0 (it
is exp(tau psi)); single mark of mass lambda: the U-coefficient is E[R dNt]/(lambda tau); for
general nu, int (e^{i k h0 (e)} - 1) dNt(de).
Comparison (verdict recorded 2026-10-19T03:51:53Z):
# Comparison: def:Dissertation.Aposteriori.sineDMbar (BenchmarkSineIntegrand.lean:117-123)
Lean: ΔM̄ᵢ(ω) = ε · Im(φ^{N−(i+1)} e^{ikXᵢ(ω)} Rᵢ(ω)), φ = sineStepChar at τ = T/N, Rᵢ = sineCellRem.
- My reading: dMᵢ = ε Im(Γᵢ [φ⁻¹e^{ikΔXᵢ} − 1 − ikσ₀ΔWᵢ − (e^{ikh₀} − 1)ΔÑᵢ]), Γᵢ = Ψᵢe^{ikXᵢ}.
- With Rᵢ = φ·bracket (see sineCellRem) and Ψᵢ₊₁φ = Ψᵢ, the Lean equals my formula, as a function
  of Xᵢ and the cell's increments, with N, i, τ = T/N. The A-terms cancel as I noted, so the only
  remainder is the sine part. Natural-number subtraction N − (i+1) is fine for i < N (i : Fin N).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:54:08Z): none
