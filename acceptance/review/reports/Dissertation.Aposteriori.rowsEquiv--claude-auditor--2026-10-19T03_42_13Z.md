### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:eq:training-backward-bound, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.Aposteriori.rowsEquiv
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash b18f5cd8bce4b702ccda6baa3c81b781 (pl-fp-v1:aa0d8ee3598d2d53a4826c2f5637629b01326b4719d5ae7bce757911d3fbfaa2)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:13Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:29:44Z):
Reading of def:Dissertation.Aposteriori.rowsEquiv.

Paper notion: Z in R^{m x d} (and sigma in R^{n x d}) with the Frobenius norm |Z|_F and
<A,B>_F = tr(A^T B); Z Delta W_i is the matrix-vector product, whose k-th coordinate is
<row_k(Z), Delta W_i>. The paper fixes no coordinates.

Faithful Lean definition: the linear isometric equivalence between m x d real matrices with
the Frobenius norm and the l2 product of m copies of Euclidean R^d by rows:
Z -> (k -> Z_{k,.}), with |Z|_F^2 = sum_k |Z_{k,.}|^2. Rows (not columns) must be the m
output coordinates of R^m so that Z Delta W_i corresponds rowwise. Norms: Frobenius on the
matrix side (not Mathlib's default sup/operator norms), Euclidean on R^d, l2 on the product.
Comparison (verdict recorded 2026-10-19T03:33:59Z):
Comparison for def:Dissertation.Aposteriori.rowsEquiv (TupleCoords.lean:160-165).
Lean: EuclideanSpace ℝ (ι × κ) ≃ₗᵢ[ℝ] PiLp 2 (ι → EuclideanSpace ℝ κ), the composite of
piLpCongrLeft along (sigmaEquivProd ι κ).symm and piLpCurry; rowsEquiv_apply z i j = z (i, j).
Against my reading: matrices in R^{ι x κ} with the Frobenius norm (EuclideanSpace on the
product index), rows z_{i·} indexed by the first (output) index, l2 product of Euclidean rows;
|z|_F^2 = sum_i |z_{i·}|^2 (linear isometric equivalence). For Z in R^{m x d} represented on
Fin m × Fin d, row k is (Z_{k,j})_j, the row paired with Delta W_i in coordinate k. Faithful.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:42:13Z): none
