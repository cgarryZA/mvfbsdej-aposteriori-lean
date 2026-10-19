### B:app:inv-admiss, B:ass:offdiag, B:conv:nodewise, B:prop:lawbridge, B:rem:joint-admiss, B:rem:lawplugin, B:sec:deepsolver, B:ssec:lqinv, B:ssec:nonlinear-mean, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard: Dissertation.Aposteriori.OffDiagonalLawLipschitz
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash de323346481dcf790000000000000000 (pl-fp-v1:838a230d8cb2c77b2078e89d1b99df7f06290d700d9f93623ab24047c677bd37)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:57Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:18Z):
Reading of def:Dissertation.Aposteriori.OffDiagonalLawLipschitz
Paper notion: the interior part of Assumption C.1 (B:ass:offdiag), "Off-diagonal law regularity;
scoring only": there is L_mu < infinity such that for EVERY t in [0,T], EVERY point theta in H and
ALL mu, rho in P_2(H) (independent of theta: off-diagonal),
  ||psi(t,theta,mu) - psi(t,theta,rho)|| <= L_mu W_2(mu,rho),  psi in {b,sigma,h,f},
in the coefficient norms of Assumption 2.3 (Euclidean for b,f; Frobenius for sigma; L^2(nu;R^n)
for h). Pointwise (deterministic, no expectation, no a.s.), every t (not a.e.), same t and theta
on both sides.
Faithful Lean: a structure/Prop (with a given constant L_mu, or existentially quantified at the
level of AssumptionC1) whose fields are these four bounds (or the sum/each separately; each
separately and the single inequality per psi are equivalent up to the constant being the same).
A version bounding the sum |db|+|dsigma|+||dh||+|df| by L_mu W_2 is stronger by at most a factor 4
in the constant; for "there is L_mu" it is equivalent. Restricting mu,rho to laws of tuples or to
a.e. t would be narrower. L_mu should be a real (>= 0 is implicit and harmless).
Comparison (verdict recorded 2026-10-19T03:40:56Z):
Lean: structure OffDiagonalLawLipschitz (C) (T Lμ) with four fields, for ψ = b, σ, h, f:
  ∀ t ∈ Icc 0 T, ∀ θ : TupleH, ∀ μ ϱ : P2 TupleH, ‖C.ψ t θ μ − C.ψ t θ ϱ‖ ≤ Lμ * w2H μ ϱ.
Against my reading: every t in [0,T] (not a.e.) -- yes; every point θ, all μ, ϱ independent of θ
(off-diagonal) -- yes; same t, θ on both sides -- yes; pointwise, no expectation/a.s. -- yes;
coefficient norms: Euclidean (b, f), Euclidean on Fin n × Fin d = Frobenius (σ), L²(ν;ℝⁿ) (h) --
yes; W₂ is w2H, the Hilbert-norm W₂ on P₂(H) -- yes; one bound per coefficient with the same Lμ
-- yes. Lμ is a parameter (existence is quantified by whoever uses it).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:44:01Z): none
