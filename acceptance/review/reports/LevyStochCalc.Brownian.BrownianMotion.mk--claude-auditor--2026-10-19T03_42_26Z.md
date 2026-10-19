### B:abstract, B:app:wp, B:cor:uniq, B:def:Dpi, B:def:incr-adm, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:eq:mvfbsdej, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:kw, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:prp-enlargement, B:sec2:rsz-reduction, B:sec3:kw-unique, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:contres, B:sec:deepsolver, B:sec:scheme, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: LevyStochCalc.Brownian.BrownianMotion.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash a9e961694b283fba0000000000000000 (pl-fp-v1:50272d8b9d1f15996642ae8de40e2b268c5367ba3e4b49c093940c443f7e7390)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:26Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:54Z):
Reading for def:LevyStochCalc.Brownian.BrownianMotion.mk (locked before any Lean is seen)

The constructor of the one-dimensional Brownian-motion structure: it takes a process W and
proofs of its defining properties and returns a BrownianMotion. Faithful iff the list of
required properties is exactly (or equivalent to) the standard Brownian motion definition:
W_0 = 0, continuous paths (a.s.), Gaussian increments W_t - W_s ~ N(0, t-s), independent
increments, measurability. Extra hypotheses that every standard Brownian motion satisfies
(e.g. measurability of paths) are harmless; extra hypotheses not satisfied by every standard
BM (e.g. W_t bounded, or everywhere continuity with a particular version where only a.s. is
available and not obtainable by modification) would make the type narrower; missing ones
broader.
Comparison (verdict recorded 2026-10-19T03:41:13Z):
Comparison for def:LevyStochCalc.Brownian.BrownianMotion.mk (Construction.lean:37-40)

Lean constructor: takes W and proofs of measurable_eval, joint_measurable, initial_zero,
increment_gaussian, continuous_paths, negative_zero, joint_increment_independent (see the
structure). Against the reading: the required properties are those of a standard BM (zero start,
Gaussian increments of variance t − s, independence of increments from the past, a.s.
continuity, measurability), plus joint measurability and the zero extension to negative times,
which every standard BM satisfies after choosing a continuous version extended by zero. Nothing
missing; nothing that excludes a Brownian law.
Verdict: faithful with representation choices (those of the structure).
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the process is indexed by ℝ with the convention W_s = 0 a.s. for
s < 0 and a.s. continuity on all of ℝ — the standard BM extended by zero, only t ≥ 0 being used;
(2) joint measurability of (t, ω) ↦ W_t(ω) is required, which a continuous version of any
standard BM satisfies, so it chooses a version rather than restricting the law; (3) independence
of increments is stated as σ(W_u : u ≤ s) ⊥ σ(W_t − W_s), equivalent to mutual independence of
increments over partitions.
Disagreements with the author's review (shown 2026-10-19T03:41:22Z): No substantive disagreement. The author's excerpt shown for this unit is empty (a marker
reference only), so it records no reading of its own to compare with. My review records the
following, which the shown excerpt does not: the constructor's fields are those of the structure (standard BM plus joint measurability and the zero extension).
