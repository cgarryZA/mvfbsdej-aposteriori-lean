### B:ssec:nonlinear-mean: Dissertation.PaperSpec.B.sec8_nonlinmean_lawterm
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba11ebd412f071792b1 (pl-fp-v1:4f6de04a0fd7332433e10bbe35320a434270f527e3837d8f55580c09993b91c2)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:53:52Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:39Z):
Reading of spec:Dissertation.PaperSpec.B.sec8_nonlinmean_lawterm
Clause: "the added law term is globally Lipschitz and contributes
-lam(m1-m2)[tanh(m1/0.5)-tanh(m2/0.5)] <= 0 to the monotonicity pairing" (body.tex 1605-1618).

Paper: scalar benchmark (n=m=d=1, G=1, unit-rate single-mark Poisson), m = E[X] (state mean),
f = x + 0.2 m + lam tanh(m/0.5), lam in {0,1}. The added law term is phi(mu) := lam tanh(m(mu)/0.5)
where m(mu) is the mean of the X-marginal of the law (state-law dependence).

A faithful formal statement must contain:
(a) Global Lipschitz: the added term, as a function of the law argument, is Lipschitz: there is a
    constant (2 lam suffices) with |lam tanh(m1/0.5) - lam tanh(m2/0.5)| <= K |m1 - m2|, and since
    |m1 - m2| <= W2(mu1, mu2) (mean of X-marginal), also <= K W2(mu1, mu2). Either form (in the mean
    or in W2 on the law) is acceptable; the W2 form is what Assumption 2.3 consumes. Global = for
    all m1, m2 in R (all laws in P2), no restriction.
(b) Pairing contribution: in the interior pairing term E<-delta f, G delta X> with G = 1, the added
    term contributes E[-(phi(mu1) - phi(mu2)) (X1 - X2)] for diagonal inputs (Theta_j, Law(Theta_j)),
    with m_j = E X_j; since phi is deterministic this equals
    -lam (m1 - m2)[tanh(m1/0.5) - tanh(m2/0.5)], and this is <= 0 (tanh increasing), for lam in
    {0,1} (or lam >= 0; for lam < 0 it fails, so lam >= 0 is required).
- The equality of the contribution with the displayed expression (with m_j the means of X_j under
  their own laws) and the sign are both part of the clause. A statement giving only the sign of
  -lam(m1-m2)(tanh..-tanh..) as a real inequality, without linking it to the pairing (the
  expectation over random inputs on the diagonal), states less than the clause (the "contributes"
  part), though the algebraic sign is the mathematical heart.
- Allowing general lam >= 0 is broader (lam in {0,1} is an instance).
Comparison (verdict recorded 2026-10-19T03:39:44Z):
Comparison: spec:Dissertation.PaperSpec.B.sec8_nonlinmean_lawterm (PaperSpec/B/Sec8NonlinearMean.lean:44-70)

- Quantifier over the strength: ∀ lam ≥ 0 (paper: lam ∈ {0,1}). Broader; lam ≥ 0 is exactly what
  the sign needs (my reading). ✓
- Global Lipschitz: ∃ K, LipschitzWith K (m ↦ lam tanh(m/(1/2))) on all of ℝ — the law term as a
  function of the state mean. My reading accepted this form (the W2 form follows from
  |m_X(μ) − m_X(μ')| ≤ W2, which is proved elsewhere in the repo for addMeanDriver). ✓
- Sign: ∀ m₁ m₂, −lam (m₁ − m₂)(tanh(m₁/0.5) − tanh(m₂/0.5)) ≤ 0. ✓
- "Contributes … to the monotonicity pairing": over any filtered probability space, any finite
  countably generated mark measure ν, any time t, any two diagonal inputs p, p' ∈ 𝒟_t (strongly
  ℱ_t-measurable, L², each with its own law): with base = benchCoeffs at G = 1, ā = c̄ = Ḡ = 1/5,
  β₁ = β₂ = 1, σ₀ = h₀ = 1/2 (the scalar linear benchmark, = the lam = 0 benchmark) and
  m_j = E[X_j] (∫ (p.1 ω).1 0 dP, the state mean), if the base pairing (2.7) is integrable then
  the nonlinear-mean pairing is integrable and E pairing(nonlin) = E pairing(base) +
  (−lam(m₁ − m₂)[tanh(m₁/0.5) − tanh(m₂/0.5)]). pairing27 is the paper's integrand
  ⟨δb, Gᵀ δY⟩ + ⟨δσ, Gᵀ δZ⟩_F + ⟨−δf, G δX⟩ + ∫⟨δh, Gᵀ δU⟩ dν; nonlinMeanCoeffs adds
  lam tanh(m_X(μ)/0.5) to f only (addMeanDriver with nonlinMeanDriver), so the contribution is
  −E[(φ(m₁) − φ(m₂))(X₁ − X₂)] = the displayed expression. ✓ The integrability premise on the base
  pairing is always met for L² inputs (linear coefficients) — it only guards Lean's junk integral.
- Setting: the paper's benchmark has unit-rate single-mark Poisson noise; the Lean allows any
  finite ν (h₀ = constant 1/2 in L²(ν)). Broader; the single mark with unit mass is an instance.
- Witness: zero inputs are diagonal inputs and the base pairing is integrable there; adequate
  since the conclusion is universally quantified over all diagonal inputs, which include the
  paper's random inputs.
Verdict: broader (lam ≥ 0 instead of {0,1}; any finite mark measure instead of the unit Dirac).
Witness: —
Verdict: broader — Broader than the printed clause in two parameters: lam ranges over [0, ∞) instead of {0, 1}, and
the mark measure ν is any finite countably generated measure instead of the unit-rate single mark.
The printed claim is the instance lam ∈ {0, 1}, E a one-point mark space with ν = δ_{e₀} (mass 1),
on the scalar benchmark G = 1, ā = c̄ = Ḡ = 0.2, β₁ = β₂ = 1, σ₀ = h₀ = 0.5 that the statement fixes.
Disagreements with the author's review (shown 2026-10-19T03:53:41Z): Only the label: the author records "faithful (broader: every λ ≥ 0 and every finite mark measure)";
I record the verdict "broader", since the proposition strictly exceeds the printed λ ∈ {0,1} with
unit-rate single-mark noise, the printed claim being the instance λ ∈ {0,1}, ν = unit Dirac. No
disagreement on substance (the correspondence, the integrability premise and the witness agree with
my comparison).
