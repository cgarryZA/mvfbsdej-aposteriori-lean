### B:thm:cont, B:rem:finiteinf, B:abstract, B:discussion: Dissertation.PaperSpec.B.thm_cont
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba157eda91ad6365ebe (pl-fp-v1:9b4971e24271df784f54093e8e4f22386787c25f40a49397a35e0a2f6a7861ed)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:01:26Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:37Z):
# Reading: thm_cont (Theorem 6.7, body.tex:928; also Remark 6.10, abstract, §10)

Printed claim. Under Assumptions 2.2-2.5 and 6.4 and the standing Brownian-Poisson basis, there
are 0 < c <= C < infinity and tau_0 > 0 such that, for every 0 < tau < tau_0,
  (c E_pi - C(omega(tau)^2 + Reg(tau)))_+ <= D_c <= C (E_pi + omega(tau)^2 + Reg(tau)),
omega and Reg both vanishing as tau -> 0 (Ass 6.4, Lemma 6.3). Constants depend on those of
Thm 4.3 and on the continuous solution's L^2-moment bound. Remark 6.10: valid when nu(E) = inf
(sigma-finite nu). Clause: the two-sided continuous error bound and the vanishing remainder.

A faithful formal statement:
* setting: standing basis with sigma-finite nu (no finiteness of nu(E)); deterministic Borel
  coefficients b, sigma, h, f on [0,T] x H x P_2(H), g on R^n x P_2(R^n); xi_0 in L^2(F_0).
* hypotheses: Ass 2.2, 2.3 (dt-a.e., diagonal), 2.4, 2.5 (with branch conditions), 6.4. No
  extra hypothesis (nodewise conditions are automatic under 6.4 by Remark 3.2; adding them
  separately is narrower unless already implied by how the Lean states 2.3/2.5).
* Theta: the (unique) continuous solution in S; "for every solution Theta" equivalent.
* quantifiers: exists c, C with 0 < c <= C < infinity and tau_0 > 0 -- chosen after the model
  data (and Theta's moment bound) but before the grid and the candidate -- such that for every
  N with 0 < T/N < tau_0 and every candidate apTheta in S_pi (square-integrable, F_{t_i}-adapted,
  Z,U indexed i < N, M admissible with M_0 = 0), both inequalities hold with E_pi of Def 3.7
  (coefficients evaluated at the candidate's own laws; boundary residuals, cumulative residual
  maxima over i <= N-1) and D_c of Def 6.1 (sup over t in [t_i,t_{i+1}] for i <= N-1 of the X+Y
  sum, terminal terms at X_T,Y_T, integrated Z,U errors, E|apM_N|^2).
* "the vanishing remainder": omega(tau)^2 + Reg(tau) -> 0 as tau -> 0 (N -> infinity) for the
  continuous solution -- the clause includes this conclusion (Reg -> 0 is Lemma 6.3's content;
  omega -> 0 is the hypothesis).
* the constants c <= C (the printed claim has c <= C; harmless but it is stated).
* Non-vacuity: witness for the hypotheses with an intended instance (e.g. the linear benchmark).
* Narrower if: candidates restricted (e.g. requiring extra integrability or measurability beyond
  S_pi), nu finite, extra regularity of Theta, constants depending on N or on the candidate.
Comparison (verdict recorded 2026-10-19T03:57:45Z):
# Comparison: thm_cont (Dissertation/PaperSpec/B/Sec6.lean:79-106)

Lean: ∃ τ₀(L,T,‖G‖,c_G,α,β₁,β₂,rank), ∃ c, K(same, moment constant), chosen first; ∀ standing
basis (σ-finite ν, no finiteness of ν(E)), n, m > 0, T > 0, L, α, β₁, β₂, G, C, ξ₀ with
JointBorel, Ass 2.2, 2.3, rank G = min m n, Ass 2.5, Ass 6.4; ∀ continuous solution in 𝒮:
(i) τ₀ > 0, 0 < c ≤ K < ⊤; (ii) ω(T/N)² + Reg(T/N) → 0 as N → ∞; (iii) ∀ N with T/N < τ₀,
∀ Θ ∈ 𝒮_π: c·E_π(Θ) − K·(ω² + Reg) ≤ D_c(Θ) (ℝ≥0∞ truncated subtraction = (·)_+) and
D_c(Θ) ≤ K·(E_π(Θ) + ω² + Reg).

Against my reading:
* setting and hypotheses: exactly Ass 2.2, 2.3, 2.4, 2.5 (with admissible constants), 6.4 on the
  standing basis with σ-finite ν (Remark 6.10: valid at ν(E) = ∞) ✓; no nodewise hypothesis
  added ✓; Θ every solution in 𝒮 ✓;
* constants: 0 < c ≤ C < ∞ and τ₀ > 0 chosen after the model data as functions of the
  structural constants and the moment constant — the printed dependence ("depend on those of
  Theorem 4.3 and on the continuous solution's L²-moment bound") — and before N and the
  candidate ✓; the same C in the lower-bound remainder and the upper bound, as printed ✓;
* candidates: all of 𝒮_π (HVecCand: square-integrable adapted states, ℱ_{t_i}-measurable L²
  integrand pairs, admissible M with M₀ = 0) ✓;
* E_π = HVecCand.Epi with C and ξ₀: boundary residuals, max_{i<N} of the cumulative residual
  paths, coefficients at the node, the candidate's node state and ITS law ✓. Junk check: the
  residual paths contain `incr` of the coefficient evaluations (0 if not L² and ℱ_{t_j}-measurable)
  and Bochner integrals of squares (0 if not integrable). Under the hypotheses the evaluations
  along any candidate in 𝒮_π are measurable (JointBorel) and square integrable (the node
  Lipschitz bound with the same L, which follows from Ass 2.3 + 6.4 at every t < T, Remark 3.2,
  compared against the input (0, δ₀)); so no junk branch is reachable and E_π is the printed one;
* D_c = contErr, all terms of Def 6.1 ✓;
* "the vanishing remainder": Tendsto (ω(T/N)² + Reg(T/N)) → 0 along N → ∞ (τ = T/N → 0) — the
  printed "both vanishing as τ → 0" ✓;
* (·)_+ via ℝ≥0∞ truncated subtraction ✓.
Witness: sec6_hypotheses (base benchmark with every hypothesis and a solution in 𝒮) ✓.
Claimed at this revision: Thm 6.7 (and Remark 6.10's σ-finite validity, abstract, §10) ✓.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) τ₀, c, K are existential functions of (L, T, ‖G‖, c_G, α, β₁, β₂,
rank case) and, for c and K, of the solution's moment constant, quantified before everything —
the printed dependence; (2) the positive part (cE_π − C(ω² + Reg))_+ is ℝ≥0∞ truncated
subtraction, with E_π = ofReal of the real estimator; (3) "as τ → 0" is N → ∞ along τ = T/N, the
only grids on which Reg is defined; (4) coordinatewise encoding of candidates and integrands.
E_π's junk branches (incr = 0, Bochner = 0) are unreachable under the hypotheses since the node
coefficient evaluations are measurable and square integrable. Harmless.
Disagreements with the author's review (shown 2026-10-19T04:01:12Z): No disagreement with the verdict or the correspondence. One omission: the review does not check
that E_π (HVecCand.Epi) cannot be silently understated by Lean junk values. Its residual paths
contain `HGridDrivers.incr` of the node coefficient evaluations (0 if they are not square
integrable and ℱ_{t_j}-measurable) and Bochner integrals of squares (0 if not integrable); a junk
branch would lower E_π and so weaken the lower bound / strengthen the upper bound in a way the
paper does not intend. Under the hypotheses the branches are unreachable: (2.3) gives
measurability, and Ass 2.3 + 6.4 give the interior Lipschitz bound at every node t_j < T with the
same L (Remark 3.2), which with the input (0, δ₀) makes every evaluation along a candidate in 𝒮_π
square integrable. The review should record this.
