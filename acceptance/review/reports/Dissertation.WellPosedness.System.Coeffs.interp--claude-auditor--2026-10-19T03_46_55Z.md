### B:app:wp, B:lem:contstep: Dissertation.WellPosedness.System.Coeffs.interp
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 01f523389a95cb5789285d74592b1205 (pl-fp-v1:a08be8546de34d2854d4380688f3b76a6d8b6c25b9d4a604ba8f3cee20601fe2)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:46:55Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:33:38Z):
READING (locked before Lean) -- def:Dissertation.WellPosedness.System.Coeffs.interp
Paper notion: the convex interpolation of App. A.3: G^lambda = (1 - lambda) G_lin + lambda G_sch,
applied to all five coefficients (b, sigma, h, f, g) pointwise in their arguments (t, theta, mu)
(for h also in e; for g in (x, rho)), so that lambda = 0 gives the linear monotone generator and
lambda = 1 the scheme. A faithful definition: interp lambda C0 C1 = (1-lambda) C0 + lambda C1
componentwise (equivalently lincomb (1-lambda) lambda C0 C1), with the roles of C0/C1 such that
the endpoint lambda = 1 is the scheme. At lambda = 1 the result must be literally (pointwise)
C1, at lambda = 0 literally C0 (up to definitional ring identities 0*x + 1*y = y). lambda is a
real in [0,1] (values outside are harmless if never used).
Comparison (verdict recorded 2026-10-19T03:45:43Z):
COMPARISON -- def:Dissertation.WellPosedness.System.Coeffs.interp (Aposteriori/HVecHomotopy.lean:72)
Lean: C₀.interp C₁ l := C₀.lincomb C₁ (1 - l) l = (1 - l) C₀ + l C₁, componentwise for b, σ, h, f
and g (lincomb), pointwise in (t, θ, μ) and (x, ρ). Coeffs.interp_zero / interp_one prove
interp at 0 = C₀ and at 1 = C₁ (by simp; propositional equality of structures). At every use the
call is (linearGenerator G β₁ β₂).interp C lam, so λ = 0 is the linear monotone generator and
λ = 1 the scheme, as in App. A.3. λ is any real; the propositions restrict to [0,1].
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:45:53Z): none
