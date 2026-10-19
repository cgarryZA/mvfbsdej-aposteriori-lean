### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:eq:training-backward-bound, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.Aposteriori.piLpZip
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 7a1a4aff50813c8ebac9f17f46a585df (pl-fp-v1:838678d6f206f465a711c91b121a1b2907b9e4a014860b0ce8d9f26e6d3cc8c1)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:13Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:29:44Z):
Reading of def:Dissertation.Aposteriori.piLpZip.

Paper notion: the integrand space of the scheme is the Hilbert product
R^{m x d} (Frobenius) x L2(nu;R^m) (and R^{n x d} x L2(nu;R^n) for the forward coefficients
sigma, h), with ||(Z,U)||^2 = |Z|_F^2 + ||U||^2_{L2(nu)}; per output coordinate k of R^m the
pair (row k of Z, coordinate k of U) lies in R^d x L2(nu), and the increment's k-th
coordinate is <Z_{k.},Delta W_i> + int U_k Delta N~_i. No such device in the paper.

Faithful Lean definition ("zip"): the linear isometric equivalence between a product of two
l2-families, (PiLp 2 (k -> A_k)) x (PiLp 2 (k -> B_k)) with the L2 product norm (WithLp 2),
and the l2-family of pairs PiLp 2 (k -> WithLp 2 (A_k x B_k)), (a,b) -> (k -> (a_k,b_k)).
Must be linear, bijective, and norm-preserving with l2 (not sup) norms on both the outer
product and the inner pairs: sum_k (|a_k|^2+|b_k|^2) = sum_k|a_k|^2 + sum_k|b_k|^2.
Mathlib's plain Prod/Pi carry sup norms; using those would break isometry.
Comparison (verdict recorded 2026-10-19T03:33:59Z):
Comparison for def:Dissertation.Aposteriori.piLpZip (TupleCoords.lean:189-201).
Lean: WithLp 2 (PiLp 2 A × PiLp 2 B) ≃ₗᵢ[ℝ] PiLp 2 (i ↦ WithLp 2 (A i × B i)),
w ↦ (i ↦ (w.fst i, w.snd i)), inverse the unzip; norm_map' by
PiLp.norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 and Finset.sum_add_distrib.
Against my reading: linear, bijective (left/right inverse by rfl), norm-preserving with l2
norms on the outer product (WithLp 2), on each family (PiLp 2) and on each pair (WithLp 2):
sum_i(|a_i|^2+|b_i|^2) = sum|a_i|^2 + sum|b_i|^2. No sup norms. Faithful.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:42:13Z): none
