### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:mono, B:ass:offdiag, B:conv:nodewise, B:cor:uniq, B:discussion, B:eq:intro-equiv, B:intro:equiv, B:lem:contstep, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec:contres, B:ssec:fulllaw-setup, B:ssec:lqinv, B:ssec:nonlinear-mean, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.Spec.Assumption25.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 0f5949362ae546510000000000000000 (pl-fp-v1:861a2bc3bed1c760eb259ca5cfa0f71033467350fd6dd6e03286f89a85c27864)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:45:00Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:20Z):
Reading of def:Dissertation.WellPosedness.Spec.Assumption25.mk (constructor; arguments = fields of Assumption25)
Paper notion: Assumption 2.5 (B:ass:mono = A ass:mono), "Terminal and interior jump-extended
G-monotonicity": with G in R^{m x n} (Ass 2.4):
 terminal: for all X_T, X'_T in L^2(Omega,F_T;R^n) (induced laws):
   E<dg_T, G dX_T> >= alpha E|G dX_T|^2;
 interior: for dt-a.e. t in [0,T] (single null set) and all pairs in D_t:
   E[<db, G^T dY> + <dsigma, G^T dZ>_F + <-df, G dX> + int_E <dh(e), G^T dU(e)> nu(de)]
     <= -beta1 E[|G^T dY|^2 + |G^T dZ|_F^2 + ||G^T dU||^2_{L^2(nu)}] - beta2 E|G dX|^2;
 constants: alpha, beta1, beta2 >= 0, alpha+beta1 > 0, beta1+beta2 > 0, beta1 > 0 if m < n,
   alpha, beta2 > 0 if m > n.
Inequalities in EXPECTATION (not pointwise). Faithful Lean: a structure with the terminal inequality,
the a.e.-t interior Mono27At, and the constant conditions (here or in Constants). Expectations as
Bochner integrals are harmless when the integrands are integrable (they are, under Ass 2.3 and L^2
inputs); if the definition does not require integrability, a non-integrable pairing would have
junk expectation 0 -- acceptable only because the propositions also assume Ass 2.3.
For the constructor: its arguments must be exactly the fields; it adds nothing.
Comparison (verdict recorded 2026-10-19T03:43:10Z):
Unit: Assumption25.mk (constructor; arguments = the three fields). Lean: structure Assumption25 ℱ P T G α β₁ β₂ C :=
 terminal : ∀ XT XT' (ℱ T-strongly measurable, MemLp 2), Integrable ⟪δg_T, G δX_T⟫ ∧
            E⟪δg_T, G δX_T⟫ ≥ α E‖G δX_T‖²  (laws lawP2 P XT, lawP2 P XT'),
 interior : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Mono27At ℱ P t G β₁ β₂ C,
 constants : Constants n m α β₁ β₂.
Against my reading: terminal inequality for all F_T-measurable L² inputs with induced laws -- yes;
interior (2.7) for a.e. t (single null set, outside the pair quantifier) over pairs of D_t -- yes;
constants α, β₁, β₂ ≥ 0, α+β₁ > 0, β₁+β₂ > 0, β₁ > 0 if m < n, α, β₂ > 0 if m > n -- yes
(Constants); in expectation, not pointwise -- yes. Representation: the constants and G are
parameters; integrability of both pairings is required (as for Mono27At).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. α, β₁, β₂ and G are parameters (the paper names them as the assumption's constants; the
   theorems' constants depend on them).
2. The integrability of the terminal pairing ⟨δg_T, G δX_T⟩ and of the interior pairing is
   required explicitly; the printed expectations presuppose it and under Assumption 2.3 with L²
   inputs it holds automatically, so the condition is the printed one whenever the paper uses it;
   it avoids reading a non-integrable pairing as the Bochner junk value 0.
3. Inputs are strongly F_t- (resp. F_T-) measurable square-integrable maps, representatives of the
   L² classes; laws and a.s. statements are representative-independent.
Disagreements with the author's review (shown 2026-10-19T03:44:04Z): none on substance. The author's review shown by `rv.py author` for this declaration has no text beyond its marker, so it
records no reading to compare; my comparison (recorded with the verdict) is the only written one.
