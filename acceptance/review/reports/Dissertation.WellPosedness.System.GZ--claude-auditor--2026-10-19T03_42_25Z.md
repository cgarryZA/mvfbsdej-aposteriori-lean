### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:G, B:ass:mono, B:ass:offdiag, B:conv:nodewise, B:cor:uniq, B:discussion, B:eq:intro-equiv, B:intro:equiv, B:lem:contstep, B:prop:benchreg, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:riccati-ref, B:sec:contres, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.System.GZ
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash c2eb31a2cb944229321c531fa6d8a32a (pl-fp-v1:34e49ac326737a1b507b676e5969437a873dc7cdd96ff8ae9e20d89291445eb6)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:25Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:53Z):
Reading for def:Dissertation.WellPosedness.System.GZ (locked before any Lean is seen)

Paper notion (Assumption 2.4/2.5): the Brownian-integrand pairing uses G^T delta Z for
Z in R^{m x d}: G^T Z in R^{n x d} (matrix product), with Frobenius norm |G^T Z|_F,
<delta sigma, G^T delta Z>_F = tr(delta sigma^T G^T delta Z), and |Z|_F^2 <= c_G |G^T Z|_F^2
when G^T is injective.

A faithful Lean "GZ" must be the map (m x d matrices) -> (n x d matrices), Z |-> G^T * Z
(left multiplication by the transpose), in whatever representation the Z-component of H uses
(Matrix, EuclideanSpace on Fin m x Fin d, ...), consistent with the Frobenius norm. Right
multiplication or using G would be wrong.
Comparison (verdict recorded 2026-10-19T03:41:13Z):
Comparison for def:Dissertation.WellPosedness.System.GZ (System/Operators.lean:142-147)

Lean: GZ G := toEuclideanLin (G ⊗ I_d) : EuclideanSpace ℝ (Fin n × Fin d) → EuclideanSpace ℝ
(Fin m × Fin d); in coordinates (GZ σ)(k,j) = Σ_i G_{ki} σ(i,j) = (Gσ)_{kj} (GZ_toLp_apply), i.e.
left multiplication σ ↦ Gσ on n×d matrices.

Against the reading: the reading expected Z ↦ GᵀZ on m×d matrices. As for GU, the Lean defines
the operator on the forward (coefficient σ) side, σ ↦ Gσ, and the paper's GᵀZ is its adjoint:
adjoint_GZ : (GZ G)† = GZ Gᵀ, adjoint_GZ_toLp_apply : ((GZ G)† z)(i,j) = (Gᵀ z_{·j})_i — left
multiplication by Gᵀ, the reading's operator. ✓ The uses take the adjoint: ⟨δσ, (GZ)†δZ⟩ is the
Frobenius pairing ⟨δσ, GᵀδZ⟩_F ✓, ‖(GZ)†δZ‖ = |GᵀδZ|_F ✓ (Euclidean norm on pairs =
Frobenius). Left (not right) multiplication ✓.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the coupling operator on the Brownian channel is defined on the
coefficient side, σ ↦ Gσ = (G ⊗ I_d)σ on ℝ^{n×d}, and the paper's GᵀZ on ℝ^{m×d} is its adjoint
(adjoint_GZ, adjoint_GZ_toLp_apply: left multiplication by Gᵀ); the pairing and dissipation of
Assumption 2.5 use that adjoint, so the paper's ⟨δσ, GᵀδZ⟩_F and |GᵀδZ|_F are recovered exactly;
(2) matrices are represented on index pairs (i, j), whose Euclidean norm is the Frobenius norm.
Disagreements with the author's review (shown 2026-10-19T03:41:22Z): No substantive disagreement. The author's excerpt shown for this unit is empty (a marker
reference only), so it records no reading of its own to compare with. My review records the
following, which the shown excerpt does not: GZ is σ ↦ Gσ = (G ⊗ I_d)σ on ℝ^{n×d} (the coefficient side), and the paper's GᵀZ is its adjoint (adjoint_GZ); the uses take the adjoint.
