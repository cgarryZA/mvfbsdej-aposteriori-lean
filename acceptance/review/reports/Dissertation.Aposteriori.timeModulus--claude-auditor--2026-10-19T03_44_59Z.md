### B:abstract, B:app:inv-admiss, B:ass:offdiag, B:ass:reg, B:conv:nodewise, B:discussion, B:lem:freezing-error, B:prop:discerr, B:rem:cont-rate, B:rem:finiteinf, B:rem:joint-admiss, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:ssec:lqinv, B:ssec:nonlinear-mean, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont: Dissertation.Aposteriori.timeModulus
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 7819bfa4081758861c27964a128ec4a3 (pl-fp-v1:e75a9974081218bb8c73638776ae87ce62c67dbd5d4717ed85e7b199bcb85689)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:59Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:19Z):
Reading of def:Dissertation.Aposteriori.timeModulus
Paper notion: the per-coefficient part of (B:eq:omega): for one interior coefficient psi
(b, sigma, h or f) with values in a normed space,
 omega_psi(tau) = sup_{s,t in [0,T], |t-s| <= tau} sup_{theta in H, mu in P_2(H)}
                  ||psi(t,theta,mu) - psi(s,theta,mu)|| / (1 + |theta| + W_2(mu,delta_0)).
Faithful Lean: that supremum, in [0,infinity] (or a form that does not turn an unbounded sup into
0), with s,t restricted to [0,T] (or to the coefficient domain), same theta and mu at both times,
the norm of the coefficient's codomain (Euclidean / Frobenius / L^2(nu)), and the weight
growthWeight. tau >= 0. The paper's sup over "|t-s|<=tau" is non-strict.
Comparison (verdict recorded 2026-10-19T03:40:37Z):
Lean: timeModulus T C τ : ℝ≥0∞ := max (max (coeffModulus T C.b τ) (coeffModulus T C.σ τ))
  (max (coeffModulus T C.h τ) (coeffModulus T C.f τ)).
Name note: in the Lean, `timeModulus` is the paper's omega(tau) of (eq:omega) (max over the four
coefficients) and `coeffModulus` is the per-coefficient sup; my reading guessed the opposite
assignment of names. Compared with the paper's notion that this declaration stands for (omega,
my reading of coeffModulus): max over psi in {b,σ,h,f} -- yes; each coefficient in its own norm
(Euclidean for b, f; Euclidean on Fin n × Fin d = Frobenius for σ; L²(ν) for h) -- yes; values in
[0,∞] -- yes. Compared with my timeModulus reading (per-coefficient sup), the content is carried by
coeffModulus, checked there.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:44:02Z): none
