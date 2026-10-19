### B:app:wp: Dissertation.PaperSpec.B.app_wp_matrix_riccati
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba196fb0dc9c9c36e1a (pl-fp-v1:f6385b0d790868c5856a5b730676843592d6507246cb087cb85e2bfe130c1b59)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:53:41Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:39Z):
Reading of spec:Dissertation.PaperSpec.B.app_wp_matrix_riccati
Clause: "The inverted block is positive definite on every mesh" (App. A.3 step (ii), appendices.tex ~455-480).

Paper: linear base case E_0. Semi-implicit backward Riccati recursion
  P_N = G,  P_i = (I + beta1 tau P_{i+1} G^T)^{-1} (P_{i+1} + beta2 tau G),
G in R^{m x n}, beta1, beta2 >= 0 (Assumption 2.5 constants). Via the SVD G = V Sigma Q^T,
P_{i+1} = V D_{i+1} Q^T with d^(k) >= 0 (backward induction, no mesh condition), so
I + beta1 tau P_{i+1} G^T = V (I + beta1 tau D_{i+1} Sigma^T) V^T is symmetric with eigenvalues
1 + beta1 tau sigma_k d^(k)_{i+1} >= 1; "the inverted block exists unconditionally".
"Valid in every rank case" (zero singular values allowed).

A faithful formal statement must contain:
- Setting: dimensions m, n (any), G : R^{m x n} arbitrary (full rank not needed; the standing
  full-rank G is a special case, so dropping it is broader and harmless), beta1 >= 0, beta2 >= 0,
  step tau > 0 (any mesh: tau = T/N for any N >= 1, or any tau > 0), horizon index N.
- P defined by the displayed recursion (Lean's total matrix inverse is fine provided the
  statement concerns the matrices actually produced by the recursion; invertibility at every
  step makes the junk value irrelevant).
- Conclusion: for every index i < N (i.e. every block I + beta1 tau P_{i+1} G^T that the
  recursion inverts), that matrix is positive definite (Hermitian/symmetric and x^T A x > 0 for
  x != 0; the paper even gives eigenvalues >= 1). Something weaker (only invertible, or only
  x^T A x > 0 without symmetry) would still capture "positive definite" if it is PosDef in
  Mathlib's sense; "invertible" alone would be narrower than the clause name.
- No mesh restriction (no tau||G||sqrt(beta1 beta2) <= 1, no tau < tau_wp): "on every mesh".
- Should not require beta1 > 0 or beta2 > 0 (beta1 = 0 gives the identity, trivially PD).
Comparison (verdict recorded 2026-10-19T03:38:35Z):
Comparison: spec:Dissertation.PaperSpec.B.app_wp_matrix_riccati (PaperSpec/B/AppARiccati.lean:47-60)

Item by item against the locked reading:
- Setting: ∀ n m, G : Matrix (Fin m) (Fin n) ℝ arbitrary (no full-rank premise: broader than the
  standing Assumption 2.4, matching "valid in every rank case"), β₁ β₂ ≥ 0, T > 0, every N ≥ 1
  ([NeZero N]); mesh τ = T/N. "Every mesh" = every N, T: no mesh restriction on the PD part. ✓
- Recursion: ∃ Pr with Pr(last) = G and Pr i.castSucc = (1 + β₁τ • (Pr i.succ * Gᵀ))⁻¹ *
  (Pr i.succ + β₂τ • G). The recursion determines Pr uniquely backwards from Pr N = G, so the ∃ is
  equivalent to a statement about the paper's P. Lean's junk inverse is harmless because the
  conclusion proves each inverted block is PosDef (invertible). ✓
- Conclusion for every i : Fin N (blocks with P_{i+1}, i+1 ≤ N): (Pr i.succ * Gᵀ).PosSemidef;
  (1 + β₁τ (P_{i+1}Gᵀ)).PosDef (Mathlib: Hermitian + positive quadratic form) — the clause; and
  spectrum ⊆ [1, ∞) — the paper's "eigenvalues 1 + β₁τσ_k d^(k) ≥ 1". ✓
- Extra conjunct: under exactly the printed mesh condition τ‖G‖√(β₁β₂) ≤ 1, ∀ k, ‖P_k‖ ≤ K_P with
  K_P = max{‖G‖, √(β₂/β₁)} (β₁ > 0) or (1+β₂T)‖G‖ (β₁ = 0); the norm is the Euclidean operator norm
  (GX G = toEuclideanLin G as a CLM). This matches the paper's K_P display (App. A.3 (ii)), which is
  a claim of the same B:app:wp; I checked it is true (scalar map increasing under
  β₁β₂τ²σ_k² ≤ 1 and below the identity above √(β₂/β₁); β₁ = 0 gives P_i = (1+β₂(T−t_i))G). So
  the proposition states the clause plus another printed claim of the same result, nothing the
  paper does not claim.
- Hypotheses satisfiable (only β ≥ 0, T > 0); the witness exhibits 0 ≤ 1, 0 < 1 — trivial but
  sufficient since the statement is universally quantified over all instances, including the
  paper's (G = 1, β₁ = β₂ = 1, T = 1).
Verdict: faithful (the K_P conjunct is an additional printed claim, correctly stated).
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:53:31Z): none
