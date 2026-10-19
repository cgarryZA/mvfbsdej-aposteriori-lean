### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:eq:training-backward-bound, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.Aposteriori.lpCoord
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 0d22b3b9ab737a32be296243ffb78dcd (pl-fp-v1:3006cf58c140736d580aae88c47badeed548a8622c6bd75d0cd80372c5954665)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:13Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:29:25Z):
Reading of def:Dissertation.Aposteriori.lpCoord.

Paper notion: the paper works with L2(nu;R^m) (jump integrands U, coefficient h in
L2(nu;R^n)) with norm ||U||^2 = int_E |U(e)|^2 nu(de), |.| Euclidean, and pairing
<U,V> = int <U(e),V(e)> nu(de). It fixes no coordinates; "lpCoord" by its name is the k-th
coordinate map of an Lp/L2 space of R^m-valued (or Pi-valued) functions: U -> U_k = <U(.),e_k>
in L2(nu) (or the coordinate of a PiLp element).

Faithful Lean definition: the k-th coordinate U -> (e -> U(e)_k) as an a.e.-class in
L2(nu;R), linear and continuous, with sum_k ||U_k||^2 = ||U||^2 (Euclidean pointwise norm).
Pitfalls: if R^m is modelled as Fin m -> R (sup norm), the ambient Lp norm is
(int max_k |U_k|^2)^{1/2}, not the paper's; the coordinate map must be the genuine one (no
junk on a.e.-classes). As an auxiliary device its meaning is fixed by being the true
coordinate projection.
Comparison (verdict recorded 2026-10-19T03:33:59Z):
Comparison for def:Dissertation.Aposteriori.lpCoord (TupleCoords.lean:61-63).
Lean: lpCoord ν k = (EuclideanSpace.proj k).compLpL 2 ν : L²(ν; EuclideanSpace ℝ ι) →L[ℝ] L²(ν;ℝ).
Against my reading: the k-th coordinate u ↦ (e ↦ u(e)_k) as a continuous linear map on the
a.e.-classes (coeFn_lpCoord: equal ν-a.e. to e ↦ u e k). The source is L² with values in
EuclideanSpace (Euclidean pointwise norm), not Fin ι → ℝ with the sup norm, so
norm_sq_eq_sum_norm_lpCoord_sq gives ||u||^2 = sum_k ||u_k||^2, the paper's norm. No junk.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:42:07Z): none
