### B:app:inv-admiss, B:ass:offdiag, B:conv:nodewise, B:ssec:lqinv: Dissertation.Aposteriori.inventoryLip
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash c579c5bd5ca0bcd297cc2d72bcfdac1c (pl-fp-v1:4c9521eda468a578150c2824342605031f6f2e1b08f408da9fdb072b9e7a019e)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:58Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:18Z):
Reading of def:Dissertation.Aposteriori.inventoryLip
Paper notion: the paper does not print a value; App D.2 asserts Assumptions 2.2-2.5 hold, hence
some L >= 0 makes the interior Lipschitz bound of Ass 2.3 hold for the inventory coefficients:
|db|+|dsigma|+||dh||+|df| <= L(|dX|+|dY|+|dZ|+||dU||+W_2(mu,mu')). From the formulas,
|db| <= |kappa||dX| + |abar| |dm_X| + R^{-1}|dY|, |df| <= |kappa||dY| + |abar||dm_Y| + Q|dX|
 + |Qbar - Q| |dm_X|, dsigma = dh = 0, and |dm_X|,|dm_Y| <= W_2(mu,mu'); so any L >= a sum/max of
|kappa|, |abar|, 1/R, Q, |Qbar-Q| (e.g. |kappa|+|abar|+1/R+Q+|Qbar-Q| or a cruder upper bound)
works.
Faithful Lean: a nonnegative real expression in the parameters only (not in the grid, inputs or
time) that is a valid interior Lipschitz constant for inventoryCoeffs for all admissible parameter
values (in particular for all real kappa, abar, including negative ones -- absolute values are
needed if signs are not restricted). Its exact form is a representation choice.
Comparison (verdict recorded 2026-10-19T03:41:41Z):
Lean: inventoryLip κ abar R Q Qbar := |κ| + |R|⁻¹ + |Q| + 2|ā| + |Q̄ − Q|.
Check of validity (my reading: a nonnegative parameter-only expression that is a valid interior
Lipschitz constant for all real κ, ā): f = −κy − ā m_Y + Q x + (Q̄ − Q) m_X, b = −κx − ā m_X − R⁻¹y,
δσ = δh = 0, |δm_X|, |δm_Y| <= W₂(μ,μ') (Hilbert-norm W₂, by Jensen and the marginal projection).
So |δb|+|δf| <= (|κ|+|Q|)|δX| + (|κ|+|R|⁻¹)|δY| + (2|ā|+|Q̄−Q|) W₂ <= L(|δX|+|δY|+|δZ|+|δU|+W₂)
with L = the stated sum: valid, nonnegative, uses absolute values (no sign restriction on κ, ā),
depends only on the parameters. The paper prints no value; the choice is a representation choice
(that it really is a Lipschitz constant is part of app_inventory_admissible, Assumption23 with
max(inventoryLip, inventoryLipT)).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — The paper asserts Assumption 2.3 for the inventory model without printing L. The Lean fixes
L = |κ| + |R|⁻¹ + |Q| + 2|ā| + |Q̄ − Q|, which is a valid interior Lipschitz constant for every real
κ, ā and R ≠ 0 (computation in the comparison), nonnegative and parameter-only. Any valid constant
would do; this choice does not change the meaning of the propositions that use it (they only need
Assumption 2.3 to hold with some L, and constants depend on L as in the paper).
Disagreements with the author's review (shown 2026-10-19T03:44:02Z): Minor disagreement with the review's description, not with the verdict: the review says the
constant "is the sum of the moduli of the coefficients of b and f in (x, y, m_x, m_y)". That sum
would count κ twice (−κx in b, −κy in f): 2|κ| + |R|⁻¹ + |Q| + 2|ā| + |Q̄ − Q|. The Lean constant
has |κ| once. It is still a valid interior Lipschitz constant, because Assumption 2.3 multiplies
each channel by L separately and L dominates every per-channel sum: δX: |κ| + |Q|; δY: |κ| + |R|⁻¹;
W₂: 2|ā| + |Q̄ − Q| (using |δm_X|, |δm_Y| <= W₂). The description should say that instead.
