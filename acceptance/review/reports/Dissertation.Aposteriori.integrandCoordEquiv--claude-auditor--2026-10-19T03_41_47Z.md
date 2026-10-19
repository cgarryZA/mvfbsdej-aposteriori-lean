### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:eq:training-backward-bound, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.Aposteriori.integrandCoordEquiv
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash e350ef2c46abe161bb250b2cc8a2a854 (pl-fp-v1:4b426651d092d403ee707bb3ceadb24c6dc6cd6b7c82f0374e7d4efac17b5f19)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:47Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:29:07Z):
Reading of def:Dissertation.Aposteriori.integrandCoordEquiv.

Paper notion: the integrand spaces of §2-§3: the Brownian integrand Z in R^{m x d} with the
Frobenius norm |Z|_F (and pairing <.,.>_F), the jump integrand U in L2(nu;R^m) with
||U||^2 = int |U(e)|^2 nu(de), and the interior state space H = R^n x R^m x R^{m x d} x
L2(nu;R^m) is a Hilbert product. The stochastic increment of an integrand pair is
Z Delta W_i + int_E U Delta N~_i in R^m; Lemma 3.3 (KW) orthogonally projects onto the closed
Brownian and compensated-Poisson ranges. The paper fixes no coordinates; any identification
of these spaces with a coordinate form (e.g. rows of Z, coordinates of U, or one Hilbert
space of integrands) is an implementation device.

What a faithful Lean definition must be: a linear bijection between the paper's integrand
space (R^{m x d} with Frobenius structure and/or L2(nu;R^m), or their Hilbert product) and the
coordinate representation used by the implementation, which PRESERVES the inner product/norm
(so |Z|_F^2, ||U||^2_{L2(nu)} and the l2-sum |Z|_F^2 + ||U||^2 are what Dpi, Epi and the
isometries charge), and under which the increment map Z Delta W_i + int U Delta N~_i is the
coordinatewise one (row k of Z paired with Delta W_i, coordinate k of U integrated against
Delta N~_i). Pitfalls: Mathlib's default sup norm on Pi/Prod types, a mismatch of
row/column conventions (Z is m x d, rows indexed by the m output coordinates), or a
non-isometric equivalence that would rescale the channels.
Comparison (verdict recorded 2026-10-19T03:33:59Z):
Comparison for def:Dissertation.Aposteriori.integrandCoordEquiv (TupleCoords.lean:211-217).
Lean: WithLp 2 (EuclideanSpace ℝ (ι × κ) × L²(ν; EuclideanSpace ℝ ι)) ≃ₗᵢ[ℝ]
PiLp 2 (ι → WithLp 2 (EuclideanSpace ℝ κ × L²(ν))), defined as
withLpProdCongr (rowsEquiv ι κ) (lpPiEquiv ν ι) followed by piLpZip; integrandCoordEquiv_apply:
(z,u) ↦ (k ↦ (row_k z, u_k)).
Against my reading: a linear isometric equivalence (≃ₗᵢ) between the Hilbert product
R^{m x d} (Frobenius, EuclideanSpace on Fin m × Fin d) ⊕₂ L²(ν;R^m) (Euclidean pointwise
norm) and the l2 family over output coordinates k of (row k of Z, coordinate k of U); all
products are WithLp 2 / PiLp 2 (no sup norms). norm_sq_add_norm_sq_eq_sum gives
|z|_F^2 + ||u||^2 = sum_k ||(z_k., u_k)||^2. Rows are indexed by the first (output) index,
as required for Z Delta W_i. Each component (rowsEquiv, lpPiEquiv, piLpZip) is checked in
its own unit and is faithful. No junk: everything is total and isometric.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:41:41Z): none
