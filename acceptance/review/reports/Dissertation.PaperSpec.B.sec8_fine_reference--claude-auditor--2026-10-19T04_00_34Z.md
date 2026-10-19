### B:sec8:fine-reference: Dissertation.PaperSpec.B.sec8_fine_reference
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba174728a650e8cbeaf (pl-fp-v1:8c4cdb748119ba87dbbbf1409271ad35e820c5f19de3dab4c983c619a085be16)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:34Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:36Z):
# Reading: sec8_fine_reference (body.tex:1259, §8.1.1 "Continuous-time comparison"; §9.1.4)

Printed text: "we approximate the continuous solution by a fine Euler tuple at N_fine ... On this
affine benchmark that reference is itself an O(tau_fine) approximation of the continuous
solution." §9.1.4: "The fine reference is itself an Euler tuple with its own continuous-time
error of order tau_fine = T/N_fine."
Clause: an exact fine Euler reference approximates the continuous affine solution at first order
in the squared continuous error.

Meaning. On the linear (affine) benchmark of §8.1.1 -- coefficients
  b = abar G^+G E X - beta1 G^T Y, sigma = sigma0 - beta1 G^T Z, h(e) = h0 - beta1 G^T U(e),
  f = beta2 G X + cbar G E X, g = G X + Gbar G E X, horizon T = 1, single jump mark of mass
  nu(E) (=1 in Table 8.1), X_0 = xi_0 (N(0,1) in the table; any F_0-measurable L^2 datum covers
  it), admissible parameters (Remark D.2-D.4: the determinant condition, all the reported
  settings beta1=beta2 in {1,2,0.3}, rank cases m<n, m=n, m>n, sigma0 = 0 case) --
the exact discrete Euler solution exTheta^{N} of (3.1)-(3.2) on the grid tau = T/N, viewed as a
candidate, has squared continuous error D_c (Def 6.1) of order tau:
  exists C (and tau_0 > 0) such that for all N with tau = T/N < tau_0 (or all N):
  D_c(exTheta^N) <= C tau,
with D_c measured against the continuous solution Theta of the benchmark. ("O(tau_fine)" is a
statement as N_fine -> infinity, so C is chosen before N; "first order in the squared error":
the bound is on D_c, a squared quantity, by tau, not tau^2.)
Note the derivation in the paper: E_pi(exTheta) = 0, Thm 6.7 upper bound + Prop 8.2
(Reg = O(tau), omega = 0). D_c includes the term E|exM_N|^2 (= 0 here since exM = 0 on the
affine benchmark) and the terminal terms.
A faithful formal statement must contain: the benchmark coefficients (at least the base
instance used in §8.1.1/§9.1.4; a statement for a general admissible parameter class is
broader and fine if the reported instances are members), the standing basis, the continuous
solution Theta (existence: either proved or a hypothesis "Theta solves" that the witness
meets), the exact discrete solution(s) on each grid (for all exact discrete solutions, or the
unique one), D_c with all its terms, and a constant C uniform in N. Narrower if it restricts
to e.g. sigma0 = 0 only, to specific dimensions only when the paper's settings include rank
cases (a statement only for the scalar base case would still cover the base instance used in
the continuous-time study: §9.1.4's tau-study is on the base benchmark; I would accept scalar
base instance as the printed claim's scope, with general parameters broader). Hypotheses that
can't be met (e.g. a solution that cannot exist) = vacuous.
Comparison (verdict recorded 2026-10-19T03:55:23Z):
# Comparison: sec8_fine_reference (Dissertation/PaperSpec/B/Sec8Regularity.lean:84-107)

Lean: for every standing basis (Lévy driver, σ-finite ν on countably generated E, independent
𝒢₀, filtration enlJoint), 0 < n, 0 < m, T > 0, every G ∈ ℝ^{m×n} of full rank and reals
ā, c̄, Ḡ, β₁, β₂, every σ₀ ∈ ℝ^{n×d}, h₀ ∈ L²(ν; ℝⁿ), with β₁ > 0, β₂ ≥ 0, (n < m → β₂ > 0), c̄ ≥ 0,
Ḡ ≥ 0 and the determinant condition ā² c_G/4 < (β₂ + c̄)β₁ (c_G = s_min(G)⁻²), every ξ₀
ℱ₀-measurable in L², every continuous solution (X,Y,Z,U) in 𝒮 of the benchmark
benchCoeffs (b = ā G⁺G E X − β₁Gᵀy, σ = σ₀ − β₁Gᵀz, h = h₀ − β₁Gᵀu, f = β₂Gx + c̄ G E X,
g = Gx + Ḡ G E X_T): ∃ τ₀ > 0, ∃ K < ⊤ such that for every N with T/N < τ₀ and every exact
discrete solution Θπ (IsScheme ∧ Follows benchCoeffs ∧ X_0 = ξ₀ a.e. — the DiscreteSolution
predicate written out), contErr T X Y Z U Θπ.cand ≤ K · T/N.

Against my reading:
* benchmark coefficients exactly those of §8.1.1 ✓ (benchCoeffs; the mean field through the
  state mean, terminal through the barycentre of Law X_T);
* admissible parameters: the conditions are those of Remark D.2/D.4 (favourable signs c̄, Ḡ ≥ 0,
  determinant condition with c_G, β₁ > 0 branch, β₂ > 0 when m > n), which make Assumptions
  2.2-2.5 hold; every reported setting (β₁ = β₂ ∈ {1, 2, 0.3}, ā = c̄ = Ḡ = 0.2, rank cases with
  their c_G, σ₀ = 0 case) satisfies them ✓;
* single mark of mass ν(E): the Lean allows any σ-finite ν and any h₀ ∈ L²(ν) — broader; the
  printed instance is ν = ν(E)·δ_{e₀}, h₀ the constant profile 0.5 ✓;
* T = 1 and X₀ ~ N(0,1) in the printed protocol: the Lean allows any T > 0 and any
  ℱ₀-measurable L² datum — broader ✓;
* the continuous solution: a hypothesis (∀ solution in 𝒮); existence is the companion paper's
  Theorem (sec6_continuous_wellposed) and the witness exhibits it ✓;
* every exact discrete solution on the grid (unique for small τ) ✓; D_c = contErr: max over
  i < N of sup_{t ∈ [t_i,t_{i+1}]} of the X+Y sum (single sup, as §8.1.1 says), terminal terms at
  X_T, Y_T, Σ_i E∫(|Ẑ_i − Z_t|²_F + ‖Û_i − U_t‖²) dt, and E|M̂_N|² — all terms of Def 6.1 ✓;
* order: K and τ₀ chosen after the model and the solution but before N and Θπ ✓; the bound is
  first order in the SQUARED continuous error, D_c ≤ K τ ✓ (consistent with Thm 6.7 + Prop 8.2,
  E_π(exΘ) = 0).
Witness: Acceptance.B.sec6_hypotheses gives the base benchmark (G = 1, ā = c̄ = Ḡ = 1/5,
β₁ = β₂ = 1, σ₀ = h₀ = 1/2, ν = Dirac, T = 1) with the determinant condition, Assumption 2.2
(ξ₀ ℱ₀-measurable, L²), the rank condition and a continuous solution in 𝒮 — every hypothesis of
the proposition at the instance the paper uses in §8.1.1/§9.1.4 ✓.
Claimed at this revision: body.tex:1259 and §9.1.4 ("its own continuous-time error of order
τ_fine") ✓.
Verdict: broader (general admissible benchmark data, σ-finite ν with any L² jump profile, any T
and any L² initial datum); the printed claim is the instance at the reported settings.
Witness: —
Verdict: broader — Broader than the printed sentence, which concerns the §8.1.1 benchmark at its protocol settings
(T = 1, one jump mark of mass ν(E) = 1, h₀ = σ₀ = 0.5, β₁ = β₂ = 1 (and the other reported
settings), ā = c̄ = Ḡ = 0.2, the rank cases, X₀ ~ N(0,1)). The proposition is stated for every
admissible parameter set of Remark D.2 (G full rank, β₁ > 0, β₂ ≥ 0 with β₂ > 0 when m > n,
c̄, Ḡ ≥ 0, determinant condition), every σ-finite ν with any h₀ ∈ L²(ν; ℝⁿ), any T > 0 and any
ℱ₀-measurable L² datum. Instantiation giving the printed claim: ν = ν(E)·δ_{e₀} (finite single
mark), h₀ ≡ 0.5 (as an element of L²(ν)), σ₀ = 0.5 (or 0), T = 1, ξ₀ ~ N(0,1) ℱ₀-measurable,
and the reported (β₁, β₂, ā, c̄, Ḡ, G); each meets the determinant condition (Remark D.2), so
the hypotheses hold, and the conclusion is D_c(exΘ^{N}) ≤ K τ for all N with τ < τ₀ —
the O(τ_fine) statement.
Disagreements with the author's review (shown 2026-10-19T04:00:26Z): One disagreement, on the verdict label. The author records "faithful". The printed sentence is
about "this affine benchmark" of §8.1.1 at its protocol settings: one jump mark of mass ν(E) (= 1),
T = 1, h₀ = σ₀ = 0.5 (σ₀ = 0 also reported), the reported (β₁, β₂, ā, c̄, Ḡ, G), X₀ ~ N(0,1). The
proposition quantifies over every admissible parameter set of Remark D.2, every σ-finite ν with
any h₀ ∈ L²(ν; ℝⁿ) (including infinite activity), any T > 0 and any ℱ₀-measurable L² datum. That
is broader; the review should record the instantiation (ν = ν(E)δ_{e₀}, h₀ ≡ 0.5, T = 1, the
reported parameters, each meeting the determinant condition). I agree with the reading of
"O(τ_fine)" as D_c ≤ K τ (first order in the squared error), with per-instance constants chosen
before N, and with the witness.
