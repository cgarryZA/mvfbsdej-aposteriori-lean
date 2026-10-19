### B:prop:benchreg, B:rem:benchreg-inf: Dissertation.PaperSpec.B.prop_benchreg_continuous
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba135bb35d2a6e457ce (pl-fp-v1:f1eff48c9325a833e009e88be1950defacfab836acc3a5aa1065b5aee423f9a0)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:47Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:37Z):
# Reading: prop_benchreg_continuous (Prop 8.2 body.tex:1241, and Remark D.1 appendices.tex:974)

Printed claims. Prop 8.2: "For the linear benchmark Reg(tau) = O(tau), so (6.5)=(B:eq:cont-rate)
holds on these instances." Remark D.1: on the weighted infinite-activity benchmark (§8.1.5:
E=(0,1], nu = Lambda e^{-2} de, h(e) = h0 chi_inf(e) - beta1 U(e), chi_inf(e) = e chi(e)),
Reg(tau) = O(tau), "Thus the continuous O(tau) remainder of Theorem 6.7 holds for this
benchmark."
Clause: "its continuous-error consequence for admissible affine benchmark data" (for both).

A faithful formal statement (the consequence, not the Reg = O(tau) claim itself):
* data: the linear benchmark (b = abar G^+G E X - beta1 G^T Y, sigma = sigma0 - beta1 G^T Z,
  h(e) = h0(e) - beta1 G^T U(e), f = beta2 G X + cbar G E X, g = G X + Gbar G E X), T (=1),
  G of full rank, parameters admissible (Assumptions 2.2-2.5 hold: the determinant condition of
  Remark D.2 suffices), jump profile h0: a single mark with finite nu(E) for Prop 8.2; the
  weighted infinite-activity profile for Remark D.1. A statement covering a general sigma-finite
  nu with h0 in L^2(nu) covers both (broader, fine). omega = 0 (time-homogeneous).
* the continuous solution Theta of the benchmark (existence via Paper A or a hypothesis met by a
  witness).
* conclusion: there exist c > 0, C < infinity, tau_0 > 0 such that for every N with
  0 < tau = T/N < tau_0 and every admissible candidate apTheta in S_pi (square-integrable,
  adapted, admissible M):
    (c E_pi - C tau)_+ <= D_c <= C (E_pi + tau),
  with E_pi from Def 3.7 (coefficients at the candidate's own law), D_c from Def 6.1.
  c, C, tau_0 chosen before N and the candidate (they may depend on the benchmark data).
* The paper's route: Thm 6.7 + Reg = O(tau) + omega = 0 via Remark 6.8. A formal statement may
  take Thm 6.7's hypotheses as derived facts but must not add hypotheses that are not part of
  "admissible affine benchmark data" (e.g. assuming Reg = O(tau) as a hypothesis would make it
  just Remark 6.8 and drop the content of Prop 8.2 -- narrower/mismatched; assuming the
  two-sided bound would be vacuous content).
* Narrower if only some candidates (e.g. only perturbations of the exact solution), or only a
  single parameter set when the claim is for "these instances" (all reported settings).
* Non-vacuity: the benchmark data must actually satisfy the hypotheses (witness).
Comparison (verdict recorded 2026-10-19T03:56:08Z):
# Comparison: prop_benchreg_continuous (Dissertation/PaperSpec/B/Sec8Regularity.lean:59-82)

Lean: for every standing basis, 0 < n, 0 < m, T > 0, admissible benchmark data (G full rank,
β₁ > 0, β₂ ≥ 0, n < m → β₂ > 0, c̄ ≥ 0, Ḡ ≥ 0, determinant condition ā²c_G/4 < (β₂+c̄)β₁),
σ₀ ∈ ℝ^{n×d}, h₀ ∈ L²(ν; ℝⁿ), ξ₀ ℱ₀-measurable in L², and every continuous solution in 𝒮 of
benchCoeffs: ∃ τ₀ > 0, ∃ c, K ∈ ℝ≥0∞ with 0 < c ≤ K < ⊤, such that for every N with T/N < τ₀ and
every candidate Θ ∈ 𝒮_π (HVecCand over the grid drivers of enlJoint):
  c · E_π(Θ) − K · τ ≤ D_c(Θ)   and   D_c(Θ) ≤ K (E_π(Θ) + τ),
with ℝ≥0∞ truncated subtraction (= (·)_+), E_π = HVecCand.Epi of benchCoeffs with ξ₀, D_c =
contErr.

Against my reading:
* data: the §8.1.1 benchmark coefficients (benchCoeffs) ✓; admissibility = Remark D.2's
  conditions, implying Assumptions 2.2-2.5 ✓; time-homogeneous (ω ≡ 0) ✓;
* jump profile: any σ-finite ν and any h₀ ∈ L²(ν) — covers Prop 8.2's single finite mark and
  Remark D.1's weighted infinite-activity measure ν = Λe^{-2}de on (0,1] with h₀ = h₀χ_∞ ✓ (broader
  than either);
* the continuous solution: hypothesis "every solution in 𝒮" (existence by Paper A; witness) ✓;
* candidate class: all of 𝒮_π (square-integrable adapted states, ℱ_{t_i}-measurable L² integrand
  pairs, admissible M with M₀ = 0) — no restriction ✓;
* E_π: boundary residuals E|X₀−ξ₀|², E|Y_N − g(X_N, Law X_N)|², max_{i<N} E|C^X_i|², max E|C^Y_i|²
  with coefficients at the candidate's own node laws and the L²-extension increments ✓. Junk
  check: E_π uses Bochner integrals of squares; for the benchmark coefficients (affine, Lipschitz
  at every t) every evaluation along a candidate in 𝒮_π is square integrable and
  ℱ_{t_j}-measurable, so the residual paths are L² and the integrals are true expectations (no
  silent zero) ✓;
* D_c: all terms of Def 6.1 (single sup of the X+Y sum, terminal, integrated Z/U, E|M_N|²) ✓;
* conclusion: exactly (6.5) = (B:eq:cont-rate) with remainder τ ✓; constants c, K, τ₀ chosen after
  the model and the solution, before N and the candidate ✓; "with c from Theorem 6.7" — the
  existential c is the faithful content.
* It states the consequence, not Reg = O(τ) (a separate clause, prop_benchreg_moduli), and does
  not assume Reg = O(τ) — so it carries Prop 8.2's content, not just Remark 6.8 ✓.
Witness: sec6_hypotheses (base benchmark at G = 1, ā = c̄ = Ḡ = 1/5, β = 1, σ₀ = h₀ = 1/2,
ν = Dirac, T = 1, determinant condition, Ass 2.2 for ξ₀, rank, a solution in 𝒮) meets every
hypothesis ✓. (No witness is given for the infinite-activity instance of Remark D.1; the
hypotheses there are of the same shape and the instance is covered by the quantifier over ν, h₀;
satisfiability of the hypotheses is already shown by the base instance.)
Claimed at this revision: Prop 8.2 ("so (6.5) holds on these instances") and Remark D.1 ("Thus
the continuous O(τ) remainder of Theorem 6.7 holds for this benchmark") ✓.
Verdict: broader (general admissible data, any σ-finite ν with any L² profile, any T, any L²
initial datum); the printed instances are specialisations.
Witness: —
Verdict: broader — Broader than both printed claims: it is stated for every admissible parameter set of Remark D.2
(G full rank, β₁ > 0, β₂ ≥ 0 with β₂ > 0 when m > n, c̄, Ḡ ≥ 0, determinant condition), any
σ-finite ν with any h₀ ∈ L²(ν; ℝⁿ), any T > 0 and any ℱ₀-measurable L² initial datum.
Instantiations: Prop 8.2 — ν = ν(E)·δ_{e₀} (one mark, ν(E) = 1 in the protocol), h₀ ≡ 0.5,
σ₀ = 0.5 (or 0), T = 1, the reported (β₁, β₂, ā, c̄, Ḡ, G) for the base, strong, weak and rank
settings; Remark D.1 — n = m = d = 1, G = 1, E = (0,1], ν = Λe^{-2}de (σ-finite, infinite mass),
h₀ = h₀·χ_∞ with χ_∞(e) = e(1 + (√2/2)cos πe) ∈ L²(ν), the base parameters. Each meets the
hypotheses, and the conclusion is (6.5): (cE_π − Kτ)_+ ≤ D_c ≤ K(E_π + τ) for all τ < τ₀ and all
candidates in 𝒮_π.
Disagreements with the author's review (shown 2026-10-19T04:00:34Z): Two points.
1. Verdict label: the author records "faithful, with the constants per instance". The printed
   claims concern the §8.1.1 benchmark at its reported settings (one finite mark, T = 1, h₀ = 0.5,
   the reported β's, ā = c̄ = Ḡ = 0.2, rank cases) and, for Remark D.1, the weighted
   infinite-activity benchmark of §8.1.5. The proposition is stated for all admissible data of
   Remark D.2, every σ-finite ν with any h₀ ∈ L²(ν), any T > 0 and any ℱ₀-measurable L² datum: it
   is broader, and the review should give the two instantiations (ν = ν(E)δ_{e₀}, h₀ ≡ 0.5, ...;
   and n = m = d = 1, E = (0,1], ν = Λe^{-2}de, h₀ = h₀χ_∞).
2. The same proposition is the clause of Remark D.1 (B:rem:benchreg-inf), but the author's entry
   cites only Prop 8.2 and appendices.tex:970-971; it does not record the correspondence for the
   infinite-activity claim (that the quantifier over σ-finite ν and h₀ ∈ L²(ν) covers ν(E) = ∞ with
   the profile χ_∞), and the witness exhibits only the finite single-mark base instance.
   Satisfiability of the hypotheses is shown by that instance, so this is a completeness gap in the
   review, not a vacuity.
I agree with the reading of (6.5) "on these instances" (constants after the data and the
solution, before N and the candidate) and with the existential c.
