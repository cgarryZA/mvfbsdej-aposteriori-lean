### B:app:wp, B:lem:contstep, B:rem:nodewise: Dissertation.Aposteriori.linearGenerator
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9daf5dca11c81fd639554be50feb9cdd (pl-fp-v1:2d586cd51da146f8ab2bde191cad422eebf9985001cf6c61e9c7f92ffa1ce4b6)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:46:52Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:33:35Z):
READING (locked before Lean) -- def:Dissertation.Aposteriori.linearGenerator
Paper notion: the "linear monotone generator" G_lin of App. A.3 (also the nodewise
representative of Remark 3.2, without g):
  (b^0, sigma^0, h^0, f^0, g^0) = (-b1 G^T y, -b1 G^T z, -b1 G^T u, b2 G x, G x),
at theta = (x,y,z,u) in H = R^n x R^m x R^{m x d} x L^2(nu;R^m), for every t and every law mu
(law-free, time-free, deterministic). G in R^{m x n} the coupling matrix, G^T its transpose
(Euclidean adjoint), b1 = beta_1, b2 = beta_2 the monotonicity constants.
  b^0(t,theta,mu)     = -beta_1 G^T y            in R^n
  sigma^0(t,theta,mu) = -beta_1 G^T z            in R^{n x d}  (matrix product)
  h^0(t,theta,mu)(e)  = -beta_1 G^T u(e)         in L^2(nu;R^n) (pointwise in e)
  f^0(t,theta,mu)     = +beta_2 G x              in R^m
  g^0(x,rho)          = G x                      in R^m  (coefficient 1, not alpha)
A faithful Lean definition: an element of the same coefficient type the scheme uses, with
exactly these values at every argument (everywhere, not a.e.), parameterised by G, beta_1,
beta_2; signs as above (minus on b, sigma, h; plus on f and g). Dependence on the law or on t
would be unfaithful. The dimensions must be the general n, m, d (not a scalar special case),
unless the coefficient type itself is specialised (then judged with that type).
Comparison (verdict recorded 2026-10-19T03:45:40Z):
COMPARISON -- def:Dissertation.Aposteriori.linearGenerator (Aposteriori/LinearGenerator.lean:71)
Lean: Coeffs ν n m d with b _ θ _ = -(β₁ • adjoint(GX G) θ.2.1), σ _ θ _ = -(β₁ • adjoint(GZ G)
θ.2.2.1), h _ θ _ = -(β₁ • adjoint(GU G ν) θ.2.2.2), f _ θ _ = β₂ • GX G θ.1, g x _ = GX G x.
 * GX G = toEuclideanLin G (x ↦ Gx); adjoint_GX: adjoint = GX Gᵀ, so b = -β₁ Gᵀ y. ✓
 * GZ G = G ⊗ I_d acting column by column on R^{m×d} (EuclideanSpace on pairs = Frobenius);
   adjoint_GZ: adjoint = GZ Gᵀ, so σ = -β₁ Gᵀ z ∈ R^{n×d}. ✓
 * GU G ν = (GX G).compLpL 2 ν (u ↦ (e ↦ G u(e))); adjoint_GU: adjoint = GU Gᵀ ν, acting mark by
   mark ν-a.e. as Gᵀ, so h = -β₁ (e ↦ Gᵀ u(e)) ∈ L²(ν;Rⁿ) (an Lp class: the pointwise formula
   holds ν-a.e., which is the meaning of an L²(ν) element). ✓
 * f = +β₂ G x, g(x, ρ) = G x (coefficient 1). ✓ Signs as in App. A.3 / Remark 3.2.
 * Every argument ignored except θ: time-free and law-free, at every (t, θ, μ) (not a.e.). ✓
 * General dimensions n, m, d, coupling matrix G, constants β₁, β₂ as parameters. ✓
 * Value type: the same Coeffs type the scheme uses (the tuple-space norm conventions of Coeffs/
   TupleH are properties of that type, not of this definition). ✓
No junk value or edge case: the definition is total and exact. Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:45:50Z): none
