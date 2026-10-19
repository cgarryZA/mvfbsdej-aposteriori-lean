### B:app:inv-admiss, B:ass:offdiag, B:conv:nodewise, B:ssec:lqinv: Dissertation.Aposteriori.inventoryCoeffs
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 42bc3ff7f4019d8ee8092ad6a837507d (pl-fp-v1:d393a5399353fdd9fc0dae568464675424fef06a9ef24b95a384151115c7b13e)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:58Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:18Z):
Reading of def:Dissertation.Aposteriori.inventoryCoeffs
Paper notion: the coefficients of the mean-field inventory benchmark (body §B:ssec:lqinv, the
Hamiltonian system; App D.2), scalar n=m=d=1, with parameters kappa, abar, R, sigma0, h0, Q, Qbar,
Q_T, Qbar_T (real; R>0 assumed by the model, so 1/R is meaningful):
  b(t,theta,mu) = -kappa x - abar m_X(mu) - R^{-1} y,
  sigma(t,theta,mu) = sigma0,
  h(t,theta,mu)(e) = h0 (constant in the mark; the paper has a Poisson process of rate nu(E),
                     i.e. a single-mark / finite nu; on a general E it is the constant function),
  f(t,theta,mu) = -kappa y - abar m_Y(mu) + Q (x - m_X(mu)) + Qbar m_X(mu),
  g(x,rho) = Q_T (x - m(rho)) + Qbar_T m(rho),
where theta = (x,y,z,u), m_X(mu) = int x dmu, m_Y(mu) = int y dmu are the means of the X- and Y-
marginals of the full-tuple law mu in P_2(H) (the paper writes m_t = E[X_t] and E[Y_t]; along the
diagonal they are the marginal means of the tuple's own law), and m(rho) = int x drho.
Sign: -dY = [-kappa Y - abar E Y + Q(X-m) + Qbar m]dt - Z dW - U dN~ means dY = -f dt + Z dW + ...,
so f is as above (App D.2: -df = kappa dY + abar ybar - Q(dX - xbar) - Qbar xbar).
Time-independent. The backward mean term -abar m_Y is the "adjoint term". With h0 constant in the
mark, ||h||_{L^2(nu)}^2 = h0^2 nu(E) (needs nu finite for h in L^2(nu); a general sigma-finite nu
with constant h would make h not in L^2(nu) unless nu(E)<inf or h0=0).
Faithful Lean: exactly these maps (any representation of R^1 / 1x1 matrices / L^2(nu;R) is fine)
with the means computed from the measure argument (integral of the coordinate projection, which is
integrable for mu in P_2). Edge: Lean's 1/0=0 if R=0 is not excluded (only relevant outside R>0).
Comparison (verdict recorded 2026-10-19T03:41:41Z):
Lean (BenchmarkInventory.lean:46-56), inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀ : Coeffs ν n n d:
  b _ θ μ := −κ x − ā (tupleMean μ).1 − R⁻¹ y,  σ := σ₀,  h := h₀,
  f _ θ μ := −κ y − ā (tupleMean μ).2.1 + Q (x − (tupleMean μ).1) + Q̄ (tupleMean μ).1,
  g x ρ := Q_T (x − barycentre ρ) + Q̄_T barycentre ρ,
tupleMean μ = ∫ θ dμ (Bochner, in H; μ ∈ P₂ so integrable; its first two components are the
means of the X- and Y-marginals), barycentre ρ = ∫ x dρ.
Against my reading: b, σ, h, f, g exactly as I wrote them, including the sign of f
(dY = −f dt + ...), the adjoint term −ā m_Y(μ), time independence, means taken from the measure
argument. Generalisation: arbitrary dimension n = m (any d), σ₀ ∈ ℝ^{n×d}, h₀ an arbitrary element
of L²(ν;ℝⁿ) (possibly mark dependent); the paper's benchmark is n = d = 1 with h₀ the constant
function (finite ν, N a Poisson process of rate ν(E)) -- an instance. R⁻¹ is Lean's inverse
(0⁻¹ = 0), relevant only at R = 0, which the model excludes (propositions assume 0 < R).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. Dimension: the definition is for ℝⁿ (m = n, any d) rather than scalar; the paper's model is
   the instance n = d = 1 (G = 1). Harmless: at n = d = 1 the maps are exactly the printed ones.
2. Jump coefficient: h₀ is any element of L²(ν;ℝⁿ); the paper's constant jump size on a
   finite-activity mark space is the instance h₀ = (constant function) with ν finite.
3. Means: m_X(μ), m_Y(μ) are components of the Bochner mean of μ on H (integrable for μ ∈ P₂);
   along the diagonal they are E[X], E[Y]; barycentre ρ = ∫ x dρ is m_T for g.
4. R⁻¹ uses Lean's 0⁻¹ = 0; only R > 0 is meaningful and is assumed wherever the coefficients
   are used.
Disagreements with the author's review (shown 2026-10-19T03:44:02Z): Minor, no disagreement on the verdict: the review says the paper's benchmark is n = d = 1 but does
not note the second generalisation, that h₀ is an arbitrary element of L²(ν;ℝⁿ) (possibly
mark-dependent) whereas the paper's jump coefficient is the constant h0 on a finite-activity mark
space (a Poisson process of rate ν(E)); the paper's case is the instance h₀ = constant with ν finite.
I recorded both as representation choices. Lean's R⁻¹ (0⁻¹ = 0) matters only at R = 0, excluded
by the propositions.
