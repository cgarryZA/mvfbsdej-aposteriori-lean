### B:subsec:fulllaw: Dissertation.PaperSpec.B.stateLawPairing
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash af745b75d3adc3060fc954a9f6a6af74 (pl-fp-v1:e5fcf59da8f48a1983d69753446609a3753b16d581db522f14da7352123400dd)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:56:51Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
Reading of def:Dissertation.PaperSpec.B.stateLawPairing
Paper notion: the left-hand side of the interior monotonicity inequality of Assumption 2.5, in the
state-law case, at time t for two diagonal inputs:
  E[<delta b, G^T delta Y> + <delta sigma, G^T delta Z>_F + <-delta f, G delta X> +
    ∫_E <delta h(e), G^T delta U(e)> nu(de)],
delta psi = psi(t, Theta, Law X) - psi(t, Theta', Law X'), delta h(e) = h(t,Theta,e,Law X) -
h(t,Theta',e,Law X'), <.,.>_F the Frobenius inner product, the jump term the L2(nu) inner product.
A faithful Lean definition: the expectation (Bochner integral over the probability space) of this
sum. Junk-value edge: Lean's integral of a non-integrable function is 0; for square-integrable
inputs and Lipschitz coefficients the integrand is integrable, so the definition is faithful on
the intended class; a statement using the pairing must ensure integrability or the class.
Sign of the f term: <-delta f, G delta X>.
Comparison (verdict recorded 2026-10-19T03:47:25Z):
Comparison: def:Dissertation.PaperSpec.B.stateLawPairing (PaperSpec/B/Sec2StateLawMono.lean:41-54)

Lean: stateLawPairing G b̃ σ̃ h̃ f̃ t θ θ' ρ ρ' = ⟨b̃(t,θ,ρ) − b̃(t,θ',ρ'), Gᵀ(y − y')⟩
+ ⟨σ̃(…) − σ̃(…), (Gᵀ ⊗ I)(z − z')⟩ + ⟨−(f̃(…) − f̃(…)), G(x − x')⟩
+ ∫_E ⟨h̃(t,θ,ρ)(e) − h̃(t,θ',ρ')(e), Gᵀ(u(e) − u'(e))⟩ ν(de), at points θ, θ' and state laws ρ, ρ'.
Against my reading: I expected the expectation; the Lean defines the pointwise integrand (the
expression inside E of Assumption 2.5's LHS), and StateLawMono27At takes its expectation at
(Θ(ω), Law X), (Θ'(ω), Law X') with integrability required. All four terms, the sign of the f-term
(⟨−δf, G δX⟩), the Frobenius inner product (EuclideanSpace on Fin n × Fin d) and the L²(ν) jump
pairing (integral of the a.e.-representatives, well defined) are as printed. ✓
Representation choice: the pairing as an integrand, the expectation (and its existence) imposed at
the use site — harmless, since the only use evaluates it along diagonal inputs and integrates.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — The definition is the pointwise integrand of the left-hand side of the interior inequality of
Assumption 2.5 (state-law case), at two points and two state laws; the expectation over diagonal
inputs, evaluated at (Θ(ω), Law X) and (Θ'(ω), Law X'), and its existence are imposed where it is
used (StateLawMono27At). This splitting is harmless: every use integrates it along diagonal
inputs, giving exactly the printed E[⟨δb,GᵀδY⟩ + ⟨δσ,GᵀδZ⟩_F + ⟨−δf,GδX⟩ + ∫⟨δh,GᵀδU⟩dν].
Disagreements with the author's review (shown 2026-10-19T03:56:45Z): none
