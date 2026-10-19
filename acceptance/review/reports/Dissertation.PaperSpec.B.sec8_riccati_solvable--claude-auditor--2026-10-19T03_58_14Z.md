### B:sec8:riccati-ref: Dissertation.PaperSpec.B.sec8_riccati_solvable
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1ba8d4b667c6cf2db (pl-fp-v1:21df424845d82a6e8e6cd800751e52097eb83bbbead40730635386cac10342dd)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:58:14Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
Reading of spec:Dissertation.PaperSpec.B.sec8_riccati_solvable
Clause: "I + b1 P_{i+1} G^T has eigenvalues at least 1 and both systems are uniquely solvable".
Paper (§8.1.1, body.tex 1198-1214): P_N = G, P_i = (I + beta1 tau P_{i+1} G^T)^{-1}(P_{i+1} + beta2
tau G); the systems (I + beta1 P_{i+1} G^T) Z_i = P_{i+1} sigma0 and (I + beta1 P_{i+1} G^T) U_i =
P_{i+1} h0 "are uniquely solvable along the positive Riccati branch, since I + beta1 P_{i+1} G^T
has eigenvalues at least 1 (Appendix A)".

A faithful formal statement must contain:
- Setting: G in R^{m x n} (any rank; rank regimes m<n, m=n, m>n), beta1, beta2 >= 0 (benchmark
  beta1 = beta2 > 0, but the claim holds for >= 0), tau > 0 (any mesh), N; P from the recursion.
- Conclusion for every i < N (the blocks used, i.e. P_{i+1} with i+1 <= N):
  (a) every eigenvalue of I + beta1 P_{i+1} G^T is >= 1 (the matrix is symmetric, so its
      eigenvalues are real; a statement as "x^T A x >= |x|^2 for all x" (with symmetry) is an
      equivalent formulation);
  (b) for every sigma0 in R^{n x d} the system (I + beta1 P_{i+1} G^T) Z = P_{i+1} sigma0 has a
      unique solution Z in R^{m x d}, and for every h0 (in R^n, or in L2(nu;R^n) mark-dependent)
      the system for U has a unique solution. Stating (b) as invertibility of the matrix plus
      existence/uniqueness for arbitrary right-hand side is fine.
- No mesh condition, no full-rank assumption needed (broader is harmless).
Comparison (verdict recorded 2026-10-19T03:51:29Z):
Comparison: spec:Dissertation.PaperSpec.B.sec8_riccati_solvable (PaperSpec/B/Sec8Riccati.lean:121-141)

Lean: for any mark space and ν, any grid τ = T/N > 0, any G ∈ ℝ^{m×n}, β₁, β₂ ≥ 0, σ₀ ∈ ℝ^{n×d},
h₀ ∈ L²(ν; ℝⁿ), and Pr satisfying P_N = G and the printed recursion, for every i < N:
(P_{i+1}Gᵀ) positive semidefinite; every x ∈ spectrum_ℝ(I + β₁P_{i+1}Gᵀ) has x ≥ 1; ∃! Z ∈ ℝ^{m×d}
with (I + β₁P_{i+1}Gᵀ)Z = P_{i+1}σ₀; ∃! U ∈ L²(ν; ℝᵐ) with (I + β₁P_{i+1}Gᵀ)U(e) = P_{i+1}h₀(e) for
ν-a.e. e.
Against my reading:
- Setting: any G (all rank regimes), β₁, β₂ ≥ 0, every mesh, no mesh restriction ✓ (broader than the
  benchmark's β₁ = β₂ > 0 but exactly the paper's "along the positive Riccati branch" argument).
- Recursion: ∀ Pr satisfying it — the recursion determines Pr uniquely from P_N = G, and the inverted
  blocks are genuinely invertible (positive definite, cf. app_wp_matrix_riccati), so Lean's total
  inverse gives the paper's P. ✓
- (a) eigenvalues ≥ 1: stated on the real spectrum; P_{i+1}Gᵀ is symmetric PSD (stated), so
  I + β₁P_{i+1}Gᵀ is symmetric and its eigenvalues are real — the real spectrum is all of them ✓.
- (b) unique solvability of both systems, with arbitrary right-hand sides σ₀ and h₀; the jump
  system mark-dependent in L²(ν) (covers the single-mark case and the continuous-mark profile) ✓.
- Witness: the scalar benchmark instance (G = 1, β₁ = β₂ = 1) with a recursion-satisfying Pr.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:04Z): none
