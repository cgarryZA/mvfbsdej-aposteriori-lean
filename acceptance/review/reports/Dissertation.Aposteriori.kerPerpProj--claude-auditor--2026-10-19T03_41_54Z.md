### B:ass:offdiag, B:conv:nodewise, B:discussion, B:prop:benchreg, B:rem:benchreg-inf, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:joint-admiss, B:rem:nodewise, B:rem:zfeedback, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:infmark, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:subsec:benchmark-protocol, B:tab:certcard: Dissertation.Aposteriori.kerPerpProj
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash f9a7e6341a9f116b4e1325207985892d (pl-fp-v1:90000b9a90409281bdf5a585ddf439f01c022f5fa8a4e26166a736175921fd3a)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:54Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:29:08Z):
Reading of def:Dissertation.Aposteriori.kerPerpProj.

Paper notion (§8.1.1): G^+G, with G^+ the Moore-Penrose pseudoinverse of G in R^{m x n},
"the orthogonal projector onto (ker G)^perp", used in the benchmark drift
b = abar G^+G E X - beta1 G^T Y. Properties used: ||G^+G|| <= 1 (Remark F, joint
admissibility) and |G^+G v|^2 <= c_G |G v|^2 (Remark direct-benchmark-mono).

Faithful Lean definition: the orthogonal projection of R^n (Euclidean inner product) onto
the orthogonal complement of ker G, as a linear map / n x n matrix: self-adjoint, idempotent,
kernel = ker G, range = (ker G)^perp = range G^T; equal to G^+G. Edge cases: G = 0 gives the
zero projector; full column rank gives the identity. The orthogonality must be in the
Euclidean inner product (EuclideanSpace), not with respect to some other norm.
Comparison (verdict recorded 2026-10-19T03:33:59Z):
Comparison for def:Dissertation.Aposteriori.kerPerpProj (Benchmark.lean:73-76).
Lean: (LinearMap.ker (GX G))ᗮ.starProjection : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ
(Fin n), where GX G = toEuclideanLin G is x ↦ Gx.
Against my reading: the orthogonal projection of Euclidean R^n onto (ker G)^perp, as a map
R^n -> R^n (starProjection = orthogonal projection followed by inclusion): self-adjoint,
idempotent, kernel ker G, range (ker G)^perp = range Gᵀ. This is G⁺G for the Moore-Penrose
G⁺ (the paper's definition is exactly "the orthogonal projector onto (ker G)^perp"). Euclidean
inner product (EuclideanSpace). Proved companions: GX_kerPerpProj (G(G⁺Gx) = Gx),
norm_kerPerpProj_le (contraction), kerPerpProj_one (identity for G = I). Edge cases: G = 0
gives ker = whole space, projection 0 (= 0⁺0 = 0). No junk.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:41:47Z): none
