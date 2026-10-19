### B:ass:offdiag, B:conv:nodewise, B:rem:fulllaw-dissipation, B:ssec:fulllaw-setup: Dissertation.Aposteriori.matOneEquiv
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash fbea041112b62e3837eb401afa07a4f5 (pl-fp-v1:9face9cd5e0245fd76cdec923f30dd35c857cc257d06ffb4ba6df360848ad092)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:59Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:57Z):
Reading for def:Dissertation.Aposteriori.matOneEquiv

Paper notion: no named object; in the scalar full-tuple benchmark (n=m=d=1, G=1) the Brownian
integrand Z_t lies in R^{m x d} = R^{1x1}, and the paper writes it as a scalar (E Z_t, lZ E Z_t,
the Z row of the 4x4 matrix with entry beta1). The Lean definition presumably identifies
1x1 real matrices with reals.
A faithful definition: the canonical identification R^{1x1} -> R, A |-> A_{11} (inverse
r |-> [[r]]), as a linear (ideally isometric for the Frobenius norm, |A|_F = |A_{11}|)
equivalence. Requirements: it must be the coordinate map (no scaling, no sign), additive and
homogeneous (so that the mean E Z is mapped to the mean of the scalar), and compatible with the
norm used for Z in the coefficient norms (Frobenius) so that Lipschitz/monotonicity constants
transfer unchanged. A different bijection (non-linear, scaled) would distort the statistic.
Comparison (verdict recorded 2026-10-19T03:36:39Z):
Comparison for def:Dissertation.Aposteriori.matOneEquiv
(Lean: Dissertation/Aposteriori/BenchmarkFullTuple.lean:111-114)

Lean: LinearIsometryEquiv.piLpCongrLeft 2 R R (Equiv.prodUnique (Fin 1) (Fin 1)) :
EuclideanSpace R (Fin 1 x Fin 1) ≃ₗᵢ[R] EuclideanSpace R (Fin 1), i.e. reindexing the single
coordinate along Fin 1 x Fin 1 ≃ Fin 1; matOneEquiv_apply proves (matOneEquiv z) 0 = z (0,0).
Against the reading: the canonical identification of a 1x1 matrix (here the repository's
R^{m x d} = EuclideanSpace R (Fin m x Fin d), whose L^2 norm is the Frobenius norm) with its entry,
a linear isometric equivalence (no scaling, no sign), so means, the Frobenius norm and inner
products transfer unchanged. The target is R^1 = EuclideanSpace R (Fin 1) rather than R itself,
consistent with the repository's scalars (n = m = 1 channels are EuclideanSpace R (Fin 1)).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:43:53Z): none
