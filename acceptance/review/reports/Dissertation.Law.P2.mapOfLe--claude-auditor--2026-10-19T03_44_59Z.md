### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:offdiag, B:conv:nodewise, B:cor:uniq, B:discussion, B:eq:intro-equiv, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:regvanish, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:cont-rate, B:rem:finiteinf, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:progressive, B:sec2:reps, B:sec4:eff-any-solution, B:sec:contres, B:sec:deepsolver, B:ssec:lqinv, B:ssec:nonlinear-mean, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.Law.P2.mapOfLe
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash eacf22aaa85ca476d2e3ad477d111a93 (pl-fp-v1:a2a3b0660a16c0401c0ec2e4063b63e570652896490c1632946e3722cd2fc646)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:59Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:19Z):
Reading of def:Dissertation.Law.P2.mapOfLe
Paper notion: no separate notion in the paper; it is infrastructure on P_2 laws. Name suggests an
operation indexed by an order relation (e.g. a sub-sigma-algebra m <= m0, or a change of
measurable-space structure), used when a law of an F_t-measurable tuple is viewed in P_2.
Faithful Lean: whatever it is, it must preserve the paper's law: the resulting element of P_2 must
be the same probability measure on the Borel sets of the state space (same values on Borel sets),
so that W_2, moments and coefficient evaluations at it are unchanged. If it pushes forward along a
map, the map must be the identity on the state space (or an isometry the paper uses), and it must
not lose the finite second moment. If it restricts to a coarser sigma-algebra (trim) on which
measures are not determined, that would change the meaning of "law" and is a defect.
Comparison (verdict recorded 2026-10-19T03:42:07Z):
Lean: P2.mapOfLe μ (hφ : Measurable φ) (hc : ∀ x, ‖φ x‖ ≤ c ‖x‖) : P2 F with law := μ.law.map φ,
probability by map, finite second moment proved (≤ c² · secondMoment μ).
So it is the pushforward (image law) along a measurable map of linear growth, not a trim to a
sub-σ-algebra (the possibility my reading flagged as a defect). Against my reading: the result is
the image measure on the Borel sets of F -- the law of φ(Θ) when μ = Law Θ --, and the finite
second moment is kept. My reading demanded the map be the identity or an isometry; that was too
narrow: the general pushforward is the standard image-law notion, and in the closure it is used
with φ = toL2 (lawToL2), the identity of H re-normed with the Hilbert norm (‖toL2 θ‖ <= 2‖θ‖),
and in quantisation. Its meaning is unambiguous and standard.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:44:02Z): none on substance. The author's review shown by `rv.py author` for this declaration has no text beyond its marker, so it
records no reading to compare; my comparison (recorded with the verdict) is the only written one.
