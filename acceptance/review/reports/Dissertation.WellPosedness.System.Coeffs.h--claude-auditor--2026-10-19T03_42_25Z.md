### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:integ, B:ass:lip, B:ass:mono, B:ass:offdiag, B:ass:reg, B:conv:nodewise, B:cor:uniq, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:mvfbsdej, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:progressive, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:contres, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.System.Coeffs.h
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash c58d95cc2421d2507fe92427d04f5611 (pl-fp-v1:4eb0897d7bdfe97b25e3ea846fc1d9e975682ed5847d1400650afe86b24e6ae8)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:25Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:52Z):
Reading for def:Dissertation.WellPosedness.System.Coeffs.h (locked before any Lean is seen)

Paper notion (body.tex l.174, 181-188): the jump coefficient
h : [0,T] x H x P_2(H) -> L^2(nu; R^n), read through the representative
h(t,theta,mu)(e) = h(t,theta,e,mu), so that the forward jump term is
int int h(s, X_{s-}, Y_{s-}, Z_s, U_s, e, mu_s^-) Ntilde(ds,de), evaluated at the predictable
tuple and predictable law. Deterministic, jointly Borel.

A faithful Lean field h must be the projection onto a datum either of type
(time) -> H -> (law on H) -> L^2(nu; R^n) (Lp element), or the pointwise representative
(time) -> H -> E -> (law on H) -> R^n (argument order immaterial), with L^2(nu)-integrability
in e imposed as a hypothesis where the paper's Assumption 2.2 (integrability at the origin)
and Lipschitz bound in L^2(nu) norm provide it. The mark argument e must range over the mark
space E on which nu lives; the target dimension is n (forward state), NOT m.
Comparison (verdict recorded 2026-10-19T03:41:12Z):
Comparison for def:Dissertation.WellPosedness.System.Coeffs.h (Coefficients.lean:82-83)

Lean field: h : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν.
Against the reading: the first acceptable form — L²(ν; ℝⁿ)-valued (a.e.-class), target
dimension n (forward state) ✓, deterministic in (time, full tuple, full-tuple law) ✓, the
paper's displayed type h : [0,T] × H × P_2(H) → L²(ν;ℝⁿ). The paper's pointwise reading
h(t,θ,e,μ) is a representative of the class; joint measurability in (ω,s,e) along a solution is
handled in the solution predicate (module docstring), consistent with the paper's citation of
[CWPpaper, Lemma A.1] for representative independence. Time over ℝ.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) h takes values in the a.e.-classes L²(ν;ℝⁿ) — the paper's displayed
type — and the paper's pointwise representative h(t,θ,e,μ) is any representative of that class
(evaluation along solutions is made measurable in the solution predicate); (2) time ranges over
ℝ, only [0,T] being used; (3) the law argument is P2 of the max-norm tuple space, the same set
as P_2(H).
Disagreements with the author's review (shown 2026-10-19T03:41:21Z): No substantive disagreement. The author's excerpt shown for this unit is empty (a marker
reference only), so it records no reading of its own to compare with. My review records the
following, which the shown excerpt does not: h is valued in the a.e.-classes L²(ν;ℝⁿ) (the paper's displayed type), the paper's pointwise reading being a representative; time over ℝ.
