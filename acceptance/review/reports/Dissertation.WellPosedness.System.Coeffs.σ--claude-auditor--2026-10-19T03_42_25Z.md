### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:integ, B:ass:lip, B:ass:mono, B:ass:offdiag, B:ass:reg, B:conv:nodewise, B:cor:uniq, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:mvfbsdej, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:progressive, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:contres, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.System.Coeffs.σ
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash b8b7ad45d5043ac9ea56b20d79cc8746 (pl-fp-v1:30455c8c6ca273988d7121693932f59237e2030ae00d65d3e28b2f81644de04a)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:25Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:53Z):
Reading for def:Dissertation.WellPosedness.System.Coeffs.σ (locked before any Lean is seen)

Paper notion (body.tex l.173): the diffusion coefficient sigma : [0,T] x H x P_2(H) ->
R^{n x d}, deterministic, jointly Borel, multiplying the d-dimensional Brownian increment
(sigma_i Delta W_i in R^n), with the Frobenius norm |.|_F in Assumptions 2.3/2.5.

A faithful Lean field sigma must be the projection onto a datum of type
(time) -> H -> (law on H) -> (n x d real matrices) [Matrix (Fin n) (Fin d) R, or an
equivalent representation such as a linear map R^d -> R^n, or EuclideanSpace on Fin n x Fin d
giving the Frobenius norm], with the full tuple and full-tuple law as arguments.
Comparison (verdict recorded 2026-10-19T03:41:12Z):
Comparison for def:Dissertation.WellPosedness.System.Coeffs.σ (Coefficients.lean:80-81)

Lean field: σ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin n × Fin d).
Against the reading: ℝ^{n×d}-valued, represented as the Euclidean space on pairs (i,j), whose
norm is the Frobenius norm |·|_F ✓ (and whose inner product is the Frobenius pairing used in
⟨δσ, Gᵀ δZ⟩_F) ✓; deterministic in (time, full tuple, full-tuple law) ✓; time over ℝ. The
action on ΔW (σ_i ΔW_i ∈ ℝⁿ) is a matter of the scheme's use of the (i,j) coordinates.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) n×d matrices are represented as EuclideanSpace ℝ (Fin n × Fin d),
whose norm and inner product are the Frobenius norm and pairing of the paper; (2) time ranges
over ℝ, only [0,T] being used; (3) the law argument is P2 of the max-norm tuple space, the same
set as P_2(H).
Disagreements with the author's review (shown 2026-10-19T03:41:21Z): No substantive disagreement. The author's excerpt shown for this unit is empty (a marker
reference only), so it records no reading of its own to compare with. My review records the
following, which the shown excerpt does not: ℝ^{n×d} is EuclideanSpace on Fin n × Fin d, whose norm and inner product are the Frobenius ones; time over ℝ.
