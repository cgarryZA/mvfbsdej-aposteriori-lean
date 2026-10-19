### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:eq:training-backward-bound, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.Aposteriori.lpPiEquiv
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash cea84981548e82b07fca4f0d44b6903f (pl-fp-v1:16d63b9b86789da2f9f7edb5ec35d85909e9706949eaa1e7816760c65a1f2465)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:13Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:29:44Z):
Reading of def:Dissertation.Aposteriori.lpPiEquiv.

Paper notion: L2(nu;R^m) with the Euclidean pointwise norm; vector-valued integrands U (and
h in L2(nu;R^n)). No coordinates in the paper; the natural identification is
L2(nu;R^m) = (L2(nu;R))^m with the l2 product norm: ||U||^2 = sum_k ||U_k||^2.

Faithful Lean definition: a linear equivalence between the Lp-space of R^m-valued (or
Pi-type valued) square-integrable functions and the l2-product (PiLp 2) of m copies of the
scalar L2(nu), sending U to its coordinate classes (U_1,...,U_m) and back (a.e.-classes
glued coordinatewise). Being an equivalence (bijective, linear) is required; for it to be
norm-faithful the target must carry the l2 (PiLp 2), not sup, product norm and the source
the Euclidean pointwise norm. If the source is Lp with values in Fin m -> R (sup norm) the
equivalence is still a linear bijection but NOT isometric: then whether this matters
depends on which norm the propositions use.
Comparison (verdict recorded 2026-10-19T03:33:59Z):
Comparison for def:Dissertation.Aposteriori.lpPiEquiv (TupleCoords.lean:143-145).
Lean: LinearIsometryEquiv.ofSurjective (lpPiIsometry ν ι) surjective_lpPiIsometry :
L²(ν; EuclideanSpace ℝ ι) ≃ₗᵢ[ℝ] PiLp 2 (ι → L²(ν;ℝ)), with lpPiEquiv_apply u k = lpCoord ν k u.
Against my reading: the coordinatewise linear bijection L²(ν;R^ι) ≅ (L²(ν))^{⊕₂ ι}, with the
Euclidean pointwise norm on the source and the PiLp 2 (l2) norm on the target, isometric;
surjectivity proved via lpSingle (sum_k r_k e_k). Exactly the faithful form.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:42:13Z): none
