### B:app:inv-admiss, B:ass:offdiag, B:conv:nodewise, B:prop:lawbridge, B:rem:joint-admiss, B:rem:lawplugin, B:sec:deepsolver, B:ssec:lqinv, B:ssec:nonlinear-mean, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard: Dissertation.Aposteriori.OffDiagonalLawLipschitz.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash a075da44c2786df80000000000000000 (pl-fp-v1:1912a22aa191bc0c3632aaa529f22b31175118b9feaefcb7c0c2734d15d9e286)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:58Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:18Z):
Reading of def:Dissertation.Aposteriori.OffDiagonalLawLipschitz.mk (the constructor of the structure; its type is the list of fields)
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
For the constructor: its arguments must be exactly the fields above (the coefficient data, the
constant, and the per-coefficient off-diagonal bounds), producing OffDiagonalLawLipschitz; it adds
nothing beyond the structure.
Comparison (verdict recorded 2026-10-19T03:40:56Z):
Lean: the constructor of OffDiagonalLawLipschitz, taking exactly the four per-coefficient
off-diagonal bounds (∀ t ∈ Icc 0 T, θ, μ, ϱ, ‖ψ(t,θ,μ) − ψ(t,θ,ϱ)‖ ≤ Lμ w2H μ ϱ) and nothing else.
Same content as the structure, compared there: faithful.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:44:01Z): none
