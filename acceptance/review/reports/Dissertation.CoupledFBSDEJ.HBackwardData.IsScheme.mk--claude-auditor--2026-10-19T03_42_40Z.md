### B:abstract, B:app:wp, B:cor:uniq, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:intro:equiv, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9d82c9b37d469baf0000000000000000 (pl-fp-v1:8f777f919b0de747737db334240e56ae97ad1cc342dec6b908608de11aa9690d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:40Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:30:09Z):
Reading of def:Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme.mk.

Paper notion: none separately; the constructor of the predicate IsScheme (backward Euler
equation for all i < N plus terminal condition Y_N = g, see the reading of
HBackwardData.IsScheme). Faithful iff its argument list is exactly the defining conditions
of IsScheme (the backward step equation for every i < N with the drivers' tau and increment,
and the terminal condition), so that constructing IsScheme requires and only requires the
paper's scheme equations. It carries no additional meaning.
Comparison (verdict recorded 2026-10-19T03:39:01Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme.mk (HGridHalves.lean:242-244).
Lean: the constructor of the Prop-structure IsScheme, taking exactly (∀ i, backward relation)
and (terminal condition). Against my reading: its arguments are exactly the defining
conditions of HBackwardData.IsScheme and impose nothing else. Same meaning and representation
choices as that unit (one scalar backward coordinate; increment through an a.e.-equal
representative).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Stated for one scalar backward coordinate (the vector relation is the family over c in
HVecTuple.IsScheme); the stochastic increment enters through an ℱ_{i+1}-measurable
representative of I_i(Zv_i), equal a.e. to Z_{c·}ΔW_i + ∫U_cΔÑ_i at the Lévy drivers;
equalities a.e. The terminal value g is linked to g(X_N, Law X_N) by Follows. No change of
meaning.
Disagreements with the author's review (shown 2026-10-19T03:42:31Z): No disagreement: the review's reading Y_{i+1} = Y_i − τ f_i + I_i Z_i + ΔM_i, Y_N = g a.s. is the
Lean (the increment entering through its ℱ_{i+1}-measurable representative incrFun, a.e. equal
to I_i Zv_i). Classified "faithful with representation choices" for the scalar-coordinate form.
