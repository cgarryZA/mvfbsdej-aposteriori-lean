### B:app:wp, B:lem:contstep: Dissertation.WellPosedness.System.Coeffs.lincomb
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash bd34293e4ce7836011e05ce6ecb23dbd (pl-fp-v1:5258c0f24072ab45db8911976b0c77dbbfaa24f026354af23eff90495f48cc99)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:46:55Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:33:38Z):
READING (locked before Lean) -- def:Dissertation.WellPosedness.System.Coeffs.lincomb
Paper notion: the linear combination of two coefficient bundles used to form G^lambda and the
difference deltaG = G_sch - G_lin (App. A.3): (a, b, C, C') |-> a C + b C', componentwise for
(b, sigma, h, f, g), pointwise in all arguments (t, theta, mu, and e for h; (x, rho) for g),
with scalar multiplication and addition in R^n, R^{n x d}, L^2(nu;R^n) (or pointwise R^n in e),
R^m. A faithful definition: exactly this componentwise affine combination, no component
omitted (in particular g included) and no extra dependence.
Comparison (verdict recorded 2026-10-19T03:45:43Z):
COMPARISON -- def:Dissertation.WellPosedness.System.Coeffs.lincomb (Aposteriori/HVecHomotopy.lean:63)
Lean: (C₀.lincomb C₁ a₀ a₁).b t θ μ = a₀ • C₀.b t θ μ + a₁ • C₁.b t θ μ, and the same for σ
(in R^{n×d}), h (in L²(ν;Rⁿ), the Lp vector-space operations, i.e. pointwise ν-a.e. in e), f, and
g x ρ = a₀ • C₀.g x ρ + a₁ • C₁.g x ρ. All five components, g included, pointwise in every
argument, no extra dependence; the evaluations along a tuple are linear in the coefficients
(evalB_lincomb, …, by rfl). Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:45:53Z): none
