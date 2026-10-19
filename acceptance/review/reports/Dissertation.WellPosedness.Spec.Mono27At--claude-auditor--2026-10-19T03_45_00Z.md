### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:mono, B:ass:offdiag, B:conv:nodewise, B:cor:uniq, B:discussion, B:eq:intro-equiv, B:intro:equiv, B:lem:contstep, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec:contres, B:ssec:fulllaw-setup, B:ssec:lqinv, B:ssec:nonlinear-mean, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.Spec.Mono27At
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash a59346236526d219b3e1099916102f71 (pl-fp-v1:39cd9671497b1f96f995f13a8c7387cca6b9e45fbf15c3e30bb34b3e19bcdf35)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:45:00Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:20Z):
Reading of def:Dissertation.WellPosedness.Spec.Mono27At
Paper notion: the interior monotonicity inequality (A eq. (2.7) = B Ass 2.5 interior display) at a
fixed time t: for all pairs (Theta,mu), (Theta',mu') in D_t,
  E[pairing27] <= -beta1 E[|G^T dY|^2 + |G^T dZ|_F^2 + ||G^T dU||^2_{L^2(nu;R^n)}] - beta2 E|G dX|^2,
pairing27 = <db, G^T dY> + <dsigma, G^T dZ>_F + <-df, G dX> + int_E <dh(e), G^T dU(e)> nu(de),
coefficients at (t,Theta,mu) and (t,Theta',mu'). G^T dZ in R^{n x d} (G^T applied columnwise),
G^T dU(e) in R^n pointwise in e.
Faithful Lean: that inequality in expectation, inputs over D_t (F_t-measurable, own laws).
Comparison (verdict recorded 2026-10-19T03:43:10Z):
Lean: Mono27At ℱ P t G β₁ β₂ C := ∀ p ∈ D_t, ∀ p' ∈ D_t,
 Integrable (ω ↦ pairing27 G C t (p.1 ω) (p'.1 ω) p.2 p'.2) P ∧
 ∫ pairing27 … ∂P ≤ −β₁ ∫ (‖Gᵀ δY‖² + ‖Gᵀ δZ‖² + ‖GU Gᵀ ν δU‖²) ∂P − β₂ ∫ ‖G δX‖² ∂P.
Against my reading: all pairs of D_t (F_t-measurable, own laws) -- yes; in expectation -- yes;
right side with G^T applied to δY, δZ (columnwise), δU (markwise, L²(ν;ℝⁿ) norm) and G to δX --
yes; coefficients at t -- yes. Added: the pairing's integrability is required; the paper's
expectation presupposes it, and for L² inputs under the Lipschitz bound it holds (the Lean proves
Mono27At.of_lipInteriorAt). The right-side Bochner integrals are of integrable nonneg functions
for L² inputs (no junk).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. Integrability of the pairing ω ↦ pairing27(...) is required explicitly as part of the condition.
   The printed E[...] is only meaningful when that integral exists; under the interior Lipschitz
   bound at t with L² inputs it is automatic, so with Assumption 2.3 / Convention 3.1 in force the
   condition is equivalent to the printed inequality. Without it a Bochner integral of a
   non-integrable pairing would be the junk value 0, which this choice avoids.
2. G^T δZ is GZ Gᵀ (Kronecker Gᵀ ⊗ I_d on the row-major coordinates of ℝ^{m×d}), and the Frobenius
   norm is the Euclidean norm on Fin n × Fin d: identical to the printed objects.
Disagreements with the author's review (shown 2026-10-19T03:44:04Z): none on substance. The author's review shown by `rv.py author` for this declaration has no text beyond its marker, so it
records no reading to compare; my comparison (recorded with the verdict) is the only written one.
