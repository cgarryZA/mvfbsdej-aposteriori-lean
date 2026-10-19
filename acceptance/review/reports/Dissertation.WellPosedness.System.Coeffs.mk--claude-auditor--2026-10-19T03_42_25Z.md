### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:integ, B:ass:lip, B:ass:mono, B:ass:offdiag, B:ass:reg, B:conv:nodewise, B:cor:uniq, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:mvfbsdej, B:eq:pbwd, B:eq:pfwd, B:eq:training-backward-bound, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:progressive, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:contres, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.System.Coeffs.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 53675b51c8cc7afa0000000000000000 (pl-fp-v1:17fa085a6e9caace7efed59f5f69eb8c6bdb824560418a5d2c3e283fef81bfa4)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:25Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:52Z):
Reading for def:Dissertation.WellPosedness.System.Coeffs.mk (locked before any Lean is seen)

The constructor of the structure Coeffs: takes the five data b, sigma, h, f, g (and any
further fields the structure has, e.g. measurability proofs) and returns a Coeffs. Faithful
iff the structure Coeffs is faithful (see that unit's reading): the constructor must take
exactly the paper's five deterministic maps with the signatures of §2.3, and any extra
fields must be conditions the paper imposes on all coefficients (joint Borel measurability),
not extra restrictions beyond the paper (e.g. Lipschitz/monotonicity baked into the type
would make every proposition quantifying over Coeffs narrower only if the paper does not
assume them there; the paper's standing structural requirement is only "deterministic
jointly Borel").
Comparison (verdict recorded 2026-10-19T03:41:12Z):
Comparison for def:Dissertation.WellPosedness.System.Coeffs.mk (Coefficients.lean:73-77)

Lean: the constructor takes exactly the five maps b, σ, h, f, g with the signatures of the
structure Coeffs (see that unit) and nothing else: no measurability, Lipschitz or monotonicity
fields. Against the reading: matches the paper's five deterministic maps; the paper's "jointly
Borel" is not required by the constructor (placed in the solution predicate), which only widens
the type, so the constructor never excludes a coefficient the paper admits.
Verdict: faithful with representation choices (those of Coeffs).
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) time ranges over ℝ, of which only [0,T] enters; (2) ℝ^{n×d} is the
Euclidean space on Fin n × Fin d, whose norm is the Frobenius norm; (3) h takes values in the
a.e.-classes L²(ν;ℝⁿ), the paper's displayed type, its pointwise reading h(t,θ,e,μ) being a
representative; (4) joint Borel measurability is not a field — the docstring places it in the
solution predicate — so the type admits all maps of the right signature, and each proposition
must carry measurability where the paper uses it; (5) the law arguments are P2 of the max-norm
tuple space, the same set of laws as P_2(H).
Disagreements with the author's review (shown 2026-10-19T03:41:21Z): No substantive disagreement. The author's excerpt shown for this unit is empty (a marker
reference only), so it records no reading of its own to compare with. My review records the
following, which the shown excerpt does not: the constructor takes exactly the five maps; measurability is not a field (see Coeffs).
