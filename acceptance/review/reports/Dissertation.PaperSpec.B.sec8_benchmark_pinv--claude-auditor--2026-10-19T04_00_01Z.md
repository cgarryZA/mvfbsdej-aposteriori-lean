### B:subsec:benchmark-protocol: Dissertation.PaperSpec.B.sec8_benchmark_pinv
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba10738e8b8e2b1aee9 (pl-fp-v1:fe89ad02afed7d8bc1f0d9f92391c06ef3cd2e2cff0db8af9afdecde957bb888)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:18Z):
Reading for spec:Dissertation.PaperSpec.B.sec8_benchmark_pinv (§8.1.1: the Moore–Penrose
pseudoinverse G+ exists and is unique, and G+G is the orthogonal projector onto (ker G)^⊥).
Source body.tex:1180-1181.

Setting: G ∈ R^{m×n} (Ass 2.4: full rank; the claim holds for every real matrix, so a
statement for all G is broader and fine; one for full-rank G is the paper's setting).
Conclusion:
 (a) existence and uniqueness of G+ ∈ R^{n×m} characterised by the four Penrose equations:
     G G+ G = G, G+ G G+ = G+, (G G+)^T = G G+, (G+ G)^T = G+ G — ∃! G+ satisfying them.
     (If the Lean uses a defined pseudoinverse, it must state the uniqueness of the matrix
     satisfying the Penrose conditions, not merely that its definition satisfies them.)
 (b) P := G+ G is the orthogonal projector onto (ker G)^⊥ in R^n with the Euclidean inner
     product: P^2 = P, P^T = P (self-adjoint) and range P = (ker G)^⊥ (equivalently P x = x for
     x ⊥ ker G and P x = 0 for x ∈ ker G; or ker P = ker G together with P idempotent
     self-adjoint).
Quantifiers: for all m, n and all G (with or without the full-rank hypothesis). The orthogonal
complement must be taken w.r.t. the standard (Euclidean) inner product.
Comparison (verdict recorded 2026-10-19T03:45:52Z):
Comparison for spec:Dissertation.PaperSpec.B.sec8_benchmark_pinv (PaperSpec/B/Sec8Pinv.lean:34-45).

Lean: ∀ m n (G : Matrix (Fin m) (Fin n) ℝ),
  (∃! H, G H G = G ∧ H G H = H ∧ (G H)ᵀ = G H ∧ (H G)ᵀ = H G)
  ∧ ∀ H satisfying the four Penrose equations, GX (H * G) = kerPerpProj G,
with GX A = toEuclideanLin A as a continuous linear map on EuclideanSpace, and
kerPerpProj G = (ker (GX G))ᗮ.starProjection, the orthogonal projection of R^n (Euclidean inner
product) onto (ker G)^⊥ (Aposteriori/Benchmark.lean:73-76).
Against my reading:
- (a) existence and uniqueness of the Moore–Penrose pseudoinverse via the four Penrose equations:
  `∃!` over n×m real matrices. ✔ (uniqueness is genuinely stated, not just a defined inverse.)
- (b) G⁺G is the orthogonal projector onto (ker G)^⊥: stated as equality of the operator x ↦ G⁺G x
  with the orthogonal (star) projection onto (ker G)^⊥ in the Euclidean structure — equivalent to
  idempotent + self-adjoint + range (ker G)^⊥. ✔ It is stated for every H satisfying the Penrose
  equations, i.e. for G⁺. ✔
- Scope: every real G, every m, n — contains the paper's full-rank benchmark matrices; the printed
  sentence is a general property of the Moore–Penrose inverse used for that G, so this is the
  claim, not an extension that needs an instantiation beyond taking G the benchmark's matrix.
- No hypotheses that could fail; not vacuous. The clause is claimed at body.tex:1180-1181.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:22Z): none
