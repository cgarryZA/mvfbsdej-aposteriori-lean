### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:mono, B:ass:offdiag, B:conv:nodewise, B:cor:uniq, B:discussion, B:eq:intro-equiv, B:intro:equiv, B:lem:contstep, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec:contres, B:ssec:fulllaw-setup, B:ssec:lqinv, B:ssec:nonlinear-mean, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.Constants
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 523a9f9cc9be2abd0000000000000000 (pl-fp-v1:774cc4aab71fd127407611d8c74b17fb04b31edfcab7353ee9551228316b58af)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:45:00Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:19Z):
Reading of def:Dissertation.WellPosedness.Constants
Paper notion: the structural constants of the standing assumptions (B §2 = A §2): the Lipschitz
constant L >= 0 (Ass 2.3), the monotonicity constants alpha, beta1, beta2 (Ass 2.5) with
alpha, beta1, beta2 >= 0, alpha + beta1 > 0, beta1 + beta2 > 0, beta1 > 0 if m < n, alpha, beta2 > 0
if m > n; possibly also the coupling matrix G (Ass 2.4, full rank) and T. The theorems' constants
depend only on L, T, ||G||, c_G, alpha, beta1, beta2 and the rank case.
Faithful Lean: a record of (some of) these numbers. Constraints may be fields of this record or of
Assumption 2.5; either is fine as long as the combination used by the propositions carries exactly
the paper's constraints (no extra positivity such as L > 0, beta1 > 0 always, or alpha > 0 always;
none missing). A record of bare reals with no constraints is fine only if Assumption25 carries
them. The rank side-conditions depend on n, m, so they belong where n, m are known.
Comparison (verdict recorded 2026-10-19T03:42:32Z):
Lean (WellPosedness/Assumptions.lean:118-136): structure Constants (n m : ℕ) (α β₁ β₂ : ℝ) : Prop
with fields 0 ≤ α, 0 ≤ β₁, 0 ≤ β₂, 0 < α + β₁, 0 < β₁ + β₂, (m < n → 0 < β₁), (n < m → 0 < α ∧ 0 < β₂).
Against my reading: exactly the constant conditions of Assumption 2.5 including both rank
side-conditions, nothing extra (no L > 0, no unconditional β₁ > 0 or α > 0), nothing missing. L
(with L ≥ 0) lives in Assumption23 and G in Assumption 2.4/25 -- my reading allowed that split.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:44:03Z): none on substance. The author's review shown by `rv.py author` for this declaration has no text beyond its marker, so it
records no reading to compare; my comparison (recorded with the verdict) is the only written one.
