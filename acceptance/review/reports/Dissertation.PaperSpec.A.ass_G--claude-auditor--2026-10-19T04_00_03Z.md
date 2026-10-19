### B:ass:G: Dissertation.PaperSpec.A.ass_G
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1654da9b84ef073af (pl-fp-v1:53a36f2c0365002ff30b6f6d705b85e44d5c8e691adb6475a4b4c6392d32b4c7)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:03Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:20Z):
Reading for spec:Dissertation.PaperSpec.A.ass_G (Assumption 2.4, clause "main"). Source
body.tex:272-282.

Content: a fixed G ∈ R^{m×n} of full rank (rank G = min(m, n)); G* ∈ R^{n×m} its Euclidean
adjoint (transpose); ||G|| the operator norm (Euclidean), so |Gv| <= ||G|| |v| and
|G*v| <= ||G|| |v|; s_min(G) > 0 its smallest singular value (the min(m,n)-th singular value);
c_G := s_min(G)^{-2}. Then
  (1) m >= n ⟹ |x|^2 <= c_G |Gx|^2 for all x ∈ R^n;
  (2) n >= m ⟹ |y|^2 <= c_G |G*y|^2 for all y ∈ R^m;
  (3) when G* is injective: |Z|_F^2 <= c_G |G*Z|_F^2 for Z ∈ R^{m×d} and
      ||U||^2_{L^2(ν)} <= c_G ||G*U||^2_{L^2(ν)} for U ∈ L^2(ν; R^m).
As a proposition ("main" clause) it states: for every m, n (>= 1) and G of full rank: s_min(G) > 0,
the two operator-norm bounds, (1), (2), (3) (with the Frobenius norm on matrices and the
L^2(ν) norm, for any d and any measure ν (σ-finite)). If the assumption part is a structure/
predicate "G is full rank", the consequences must be proved for all such G. Edge cases: the
definition of s_min must be the smallest of the min(m,n) singular values (e.g. √λ_min(G^T G)
when m >= n, √λ_min(G G^T) when n >= m); defining it as √λ_min(G^T G) in all cases would give
s_min = 0 for m < n, c_G = 0^{-2} = 0 in Lean (junk), making (2) false or vacuous; c_G must be
s_min^{-2} with s_min > 0 established. Norms: Euclidean on vectors (not Lean's sup norm on
Fin n → R), operator norm = ℓ^2 operator norm (not Frobenius, not entrywise sup).
Comparison (verdict recorded 2026-10-19T03:57:08Z):
Comparison for spec:Dissertation.PaperSpec.A.ass_G (PaperSpec/A/Sec2.lean:33-52).

Lean: ∀ m n ≥ 1, ∀ G : Matrix (Fin m) (Fin n) ℝ, G.rank = min m n →
  0 < sMin G
  ∧ (∀ v, ‖G v‖ ≤ ‖GX G‖ ‖v‖) ∧ (∀ v, ‖Gᵀ v‖ ≤ ‖GX G‖ ‖v‖)            [Gᵀ as adjoint (GX G)]
  ∧ (n ≤ m → ∀ x, ‖x‖² ≤ (sMin G²)⁻¹ ‖G x‖²) ∧ (m ≤ n → ∀ y, ‖y‖² ≤ (sMin G²)⁻¹ ‖Gᵀ y‖²)
  ∧ (Gᵀ injective → (∀ d Z, ‖Z‖² ≤ (sMin G²)⁻¹ ‖Gᵀ Z‖²) ∧ ∀ E ν U ∈ L²(ν;ℝᵐ), ‖U‖² ≤ (sMin G²)⁻¹ ‖Gᵀ U‖²),
with vectors in EuclideanSpace (Euclidean norm), ‖GX G‖ the operator norm of x ↦ Gx between Euclidean
spaces, Z ∈ EuclideanSpace (Fin m × Fin d) (Frobenius norm) acted on by the adjoint of GZ (Z ↦ GᵀZ),
U ∈ Lp (EuclideanSpace (Fin m)) 2 ν acted on mark by mark (adjoint of GU = GU Gᵀ), and
sMin G = √λ_min(GᵀG) if n ≤ m, √λ_min(GGᵀ) if m < n (WellPosedness/System/FullRank.lean:107-111).
Against my reading:
- Full rank as rank = min(m, n); m, n ≥ 1. ✔
- s_min: the smallest of the min(m, n) singular values in both shapes (the junk issue my reading
  flagged — √λ_min(GᵀG) = 0 when m < n — is avoided by the case split); s_min > 0 asserted, so
  c_G = s_min⁻² is genuine. ✔
- Operator-norm bounds for G and Gᵀ with ‖G‖ the ℓ² operator norm. ✔
- (1) m ≥ n ⇒ |x|² ≤ c_G|Gx|²; (2) n ≥ m ⇒ |y|² ≤ c_G|Gᵀy|². ✔
- (3) Gᵀ injective ⇒ Frobenius bound for every d and Z ∈ ℝ^{m×d}, and the L²(ν) bound for every
  measure ν (broader than σ-finite) and U ∈ L²(ν;ℝᵐ). ✔
No hypotheses that could fail beyond full rank (e.g. G = 1 meets them). Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:24Z): none
