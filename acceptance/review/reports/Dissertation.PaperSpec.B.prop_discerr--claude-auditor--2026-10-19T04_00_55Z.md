### B:prop:discerr: Dissertation.PaperSpec.B.prop_discerr
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba11156b0b475ab1253 (pl-fp-v1:73f76c054b9fd8aad1cb96d1656e9e269b4b51a9c796c4fdfbcb6a50a6f04698)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:55Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:37Z):
# Reading: prop_discerr (Proposition 6.6, body.tex:912)

Printed claim. Under Assumptions 2.2-2.5 and 6.4 and the standing Brownian-Poisson basis, with
Theta = (X,Y,Z,U) the unique continuous solution and exTheta the exact discrete Euler solution,
for all sufficiently small tau,
  max_i (E|X_{t_i} - exX_i|^2 + E|Y_{t_i} - exY_i|^2)
  + sum_i tau (E|smZ_i - exZ_i|_F^2 + E||smU_i - exU_i||_{L^2(nu)}^2) + E|exM_N|^2
  <= C (omega(tau)^2 + Reg(tau)).
Clause: bounded uniformly over all sufficiently fine grids and every exact discrete solution.

A faithful formal statement:
* setting: standing basis (W, Poisson random measure with sigma-finite nu on countably generated
  E, independent; usual augmentation with an independent F_0); deterministic Borel coefficients
  on [0,T] x H x P_2(H); xi_0 in L^2(F_0).
* hypotheses: Ass 2.2 (integrability at origin), 2.3 (Lipschitz, dt-a.e. on the diagonal),
  2.4 (G full rank), 2.5 (monotonicity with the constant/branch conditions), 6.4 (omega(tau) -> 0).
  Convention 3.1 (nodewise) is NOT a separate hypothesis here: Remark 3.2 says it is automatic
  under Ass 6.4; adding nodewise Lipschitz/monotonicity as extra hypotheses would be narrower
  unless the Lean's assumptions are already everywhere-in-t.
* Theta: the continuous solution in S (unique by Paper A); stating it for any solution Theta in S
  is equivalent.
* quantifiers: exists C < infinity and tau_0 > 0 (C independent of N; may depend on structural
  constants and the solution's moment bound), for all N with tau = T/N < tau_0, for every exact
  discrete solution exTheta in S_pi of (3.1)-(3.2) on that grid (unique for small tau anyway):
  the displayed inequality.
* LHS details: max over 0 <= i <= N of the SUM of the X and Y terms (equivalently up to factor 2
  the sum of separate maxima -- a constant-level representation choice); X_{t_N} = X_T;
  sum over i < N; smZ_i, smU_i the conditional averages (Def 6.2); E|exM_N|^2 included.
* RHS: omega from (6.3), Reg from (6.2) (single sup over t of the X+Y sum; Z,U projection
  terms).
* Non-vacuity: the hypotheses must be satisfiable by an intended instance (witness), including
  existence of a continuous solution and of exact discrete solutions (else "for every exact
  discrete solution" is empty -- which by itself is fine for the claim, but the witness should
  show the instance).
Comparison (verdict recorded 2026-10-19T03:57:01Z):
# Comparison: prop_discerr (Dissertation/PaperSpec/B/Sec6.lean:51-77)

Lean: ∃ τ₀(L, T, ‖G‖, c_G, α, β₁, β₂, rank case), ∃ K(same, moment constant), chosen before
everything; ∀ standing basis (Lévy driver, σ-finite ν, countably generated E, independent 𝒢₀,
enlJoint), 0 < n, 0 < m, T > 0, L, α, β₁, β₂, G, C, ξ₀ with JointBorel, Ass 2.2, Ass 2.3,
G.rank = min m n, Ass 2.5 (with its admissible constants), Ass 6.4; ∀ continuous solution in 𝒮:
τ₀ > 0, K < ⊤, and ∀ N with T/N < τ₀, ∀ exact discrete solution Θπ (IsScheme ∧ Follows C T ∧
X_0 = ξ₀ a.e.), ofReal(discErr) ≤ K · (ω(T/N)² + Reg(T/N)).

Against my reading:
* setting = standing basis ✓; coefficients deterministic jointly Borel ✓;
* hypotheses exactly Ass 2.2, 2.3, 2.4 (full rank; c_G = s_min⁻², ‖G‖ the operator norm), 2.5 and
  6.4 — no nodewise hypothesis (Convention 3.1 is not added; the paper says it follows from 6.4,
  Remark 3.2) and no stability/existence estimate assumed ✓;
* Θ: every solution in 𝒮 (= the unique one) ✓;
* quantifiers: τ₀ and K chosen before the grid and the discrete solution ✓ — and in fact as
  functions of the structural constants (τ₀) and of those plus the solution's moment constant (K),
  which is the dependence the paper gives for τ_stab/C_stab (Prop 3.4), for Thm 4.2 and for the
  continuous constants (Thm 6.7: "depend on those of Theorem 4.3 and on the continuous solution's
  L²-moment bound"); a stronger, paper-backed quantifier order, not a change of claim;
* "for every exact discrete solution": IsScheme ∧ Follows ∧ initial datum = the DiscreteSolution
  predicate (compared separately: Euler equations (3.1)-(3.2) with node coefficients at the
  tuple's own laws, terminal condition, admissible M) ✓;
* LHS = discErr: max_{0≤k≤N} of the SUM of the X and Y terms (as printed), Σ_{i<N} τ (E|Ž_i −
  Zπ_i|²_F + E‖Ǔ_i − Uπ_i‖²), E|Mπ_N|² ✓ (compared separately); under the hypotheses every
  integrand is square integrable, so the Bochner integrals are true expectations ✓;
* RHS: ω of (6.3) at τ = T/N, Reg of (6.2) on grid N ✓; ℝ≥0∞ arithmetic with K < ⊤ asserted ✓.
Witness: sec6_hypotheses — the base linear benchmark with JointBorel, Ass 2.2, 2.3, rank,
2.5, 6.4 and a continuous solution in 𝒮: an intended instance meeting every hypothesis ✓.
Claimed at this revision: Prop 6.6 as printed ✓.
Verdict: faithful with representation choices (constants as functions of the structural data and
the moment constant; coordinates; the exact discrete solution as IsScheme ∧ Follows ∧ initial
datum).
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) τ₀ and K are existential functions of (L, T, ‖G‖, c_G, α, β₁, β₂,
rank case) and, for K, of the solution's moment constant, quantified before everything — the
dependence the paper attributes to the discrete stability threshold/constant (Prop 3.4) and to
the continuous constants (Thm 6.7); it implies "for all sufficiently small τ, ≤ C(ω² + Reg)"
for each model; (2) "the exact discrete Euler solution" is "every tuple with IsScheme, Follows C T
and X_0 = ξ₀", which is the DiscreteSolution predicate (unique for small τ anyway);
(3) coordinatewise encoding and ℝ≥0∞ arithmetic (ofReal of a real discErr whose integrands are
all square integrable under the hypotheses). Harmless.
Disagreements with the author's review (shown 2026-10-19T04:00:47Z): none
