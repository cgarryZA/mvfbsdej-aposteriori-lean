### B:abstract, B:app:inv-admiss, B:ass:offdiag, B:ass:reg, B:conv:nodewise, B:discussion, B:lem:freezing-error, B:prop:discerr, B:rem:cont-rate, B:rem:finiteinf, B:rem:joint-admiss, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:ssec:lqinv, B:ssec:nonlinear-mean, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont: Dissertation.Aposteriori.coeffModulus
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 141261a10d988426e04273f989075f65 (pl-fp-v1:9a5b41666d11e12e48ece09c7797f0a3972ac6dcc57590d87ac8f3c32867dcd1)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:58Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:18Z):
Reading of def:Dissertation.Aposteriori.coeffModulus
Paper notion: omega(tau) of (B:eq:omega):
 omega(tau) = max_{psi in {b,sigma,h,f}} sup_{|t-s|<=tau} sup_{theta in H, mu in P_2(H)}
              ||psi(t,theta,mu) - psi(s,theta,mu)|| / (1 + |theta| + W_2(mu,delta_0)),
with s,t ranging over [0,T] (the coefficients are defined on [0,T]); norms: Euclidean on R^n and
R^m, Frobenius on R^{n x d}, L^2(nu;R^n) on h; |theta| the Hilbert norm of H =
R^n x R^m x R^{m x d} x L^2(nu;R^m) (sqrt of sum of squares); W_2(mu,delta_0) =
(int |theta|^2 dmu)^{1/2}; the law argument is off-diagonal (mu arbitrary, not Law(theta)).
Faithful Lean: the max over the four per-coefficient moduli (timeModulus) of these quantities.
Edge cases: the sup may be +infinity; a faithful definition takes values in [0,infinity]
(ENNReal/EReal) or otherwise must not collapse an unbounded sup to 0 (Real.sSup junk). Taking sup
over all s,t in R instead of [0,T] would matter only if coefficients are defined outside [0,T];
the comparison must be same-(theta,mu) at the two times. Any equivalent weight (e.g. same weight)
is required exactly: 1 + |theta| + W_2(mu,delta_0).
Comparison (verdict recorded 2026-10-19T03:40:37Z):
Lean: coeffModulus T ψ τ : ℝ≥0∞ := ⨆ (t ∈ Icc 0 T) (s ∈ Icc 0 T) (_ : |t - s| ≤ τ) (θ : TupleH)
  (μ : P2 TupleH), ENNReal.ofReal (‖ψ t θ μ - ψ s θ μ‖ / growthWeight θ μ).
This is the per-coefficient growth-weighted time modulus (my locked reading of timeModulus; my
coeffModulus reading guessed the names the other way round -- the max over ψ is Lean's
timeModulus). Item by item: s,t restricted to [0,T] -- yes; |t-s| <= τ non-strict -- yes; same θ
and same μ at both times -- yes; μ ranges over all of P₂(H), off-diagonal -- yes; norm of ψ's
codomain W -- yes; weight 1 + |θ|_H + W₂(μ,δ₀) with Hilbert norm (growthWeight, >= 1, so no
division by 0) -- yes; values in ℝ≥0∞ via ofReal of a nonneg real, so an unbounded sup is ⊤ -- yes.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:44:02Z): none
