### B:app:wp, B:lem:contstep: Dissertation.CoupledFBSDEJ.HVecTuple.Solves
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 6c7709aed35b3e870000000000000000 (pl-fp-v1:43a5c41a901c269fbc173527f1403c8dd580f6c641fac551e6ce1e74df8ff876)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:46:55Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:33:37Z):
READING (locked before Lean) -- def:Dissertation.CoupledFBSDEJ.HVecTuple.Solves
Paper notion: "Theta' solves E_lambda with source s", i.e. the perturbed scheme (3.3)-(3.4)
on the grid t_i = i tau, tau = T/N, with coefficients (b,sigma,h,f,g) (here those of
G^lambda) and source s = (chi, gamma, eta, phi, zeta):
  for i = 0..N-1, almost surely:
   X'_{i+1} - X'_i = b'_i tau + sigma'_i DW_i + int_E h'_i(e) DNtilde_i(de)
                     + chi_i tau + gamma_i DW_i + int_E eta_i(e) DNtilde_i(de),
   Y'_{i+1} - Y'_i = -f'_i tau + Z'_i DW_i + int_E U'_i(e) DNtilde_i(de) + DM'_i + phi_i tau,
  Y'_N = g(X'_N, Law(X'_N)) + zeta  a.s.,  X'_0 = xi_0 (initial datum of E_lambda);
  coefficients at node i evaluated at (t_i, X'_i, Y'_i, Z'_i, U'_i, mu'_i) with
  mu'_i = Law(X'_i, Y'_i, Z'_i, U'_i) under P (law of the full H-valued tuple), h'_i(e) =
  h(t_i, Theta'_i, e, mu'_i);
  DW_i = W_{t_{i+1}} - W_{t_i}, DNtilde_i = Ntilde((t_i,t_{i+1}], de) with Ntilde = N - dt nu;
  Theta' in S_pi: X', Y' adapted (X'_i F_{t_i}-measurable) with max_i E|.|^2 < inf; Z'_i, U'_i
  F_{t_i}-measurable (i<N) square-integrable; M' adapted square-integrable, M'_0 = 0,
  admissible: E_i[DM_i] = 0, E_i[DM_i DW_i^T] = 0, E_i[DM_i (int_E a DNtilde_i)^T] = 0 for
  all square-integrable F_{t_i}-measurable a.
F_t: the usual augmentation of the filtration of W, N and an independent F_0. A faithful
predicate has all of these (a.s. equalities, the right law, the right filtration, the right
increments and signs: + chi tau, + gamma DW, + eta DNtilde in the forward equation; - f tau,
+ phi tau in the backward one; + zeta at the terminal node). Using everywhere-equality instead
of a.s., a law other than Law(Theta'_i), or omitting admissibility of M, would be unfaithful.
Comparison (verdict recorded 2026-10-19T03:45:43Z):
COMPARISON -- def:Dissertation.CoupledFBSDEJ.HVecTuple.Solves (Aposteriori/HVecSolves.lean:108)
Lean (D : HGridDrivers μ N (R^d ⊕₂ L²(ν)), C : Coeffs ν n m d, T, s : HVecPert D n m,
Θ : HVecTuple D n m):
 forward:  ∀ i a, ∃ S ∈ lpMeas H (ℱ_{t_i}) with S =ᵐ evalS C T i a and
   X_{a,i+1} =ᵐ X_{a,i} + τ(evalB C T i a + χ_{a,i}) + incr_i(S + γv_{a,i});
 backward: ∀ i c, Y_{c,i+1} =ᵐ Y_{c,i} − τ(evalF C T i c − φ_{c,i}) + incr_i(Zv_{c,i})
   + (M_{c,i+1} − M_{c,i});
 terminal: ∀ c, Y_{c,N} =ᵐ evalG C c + ζ_c.
 evalB/evalS/evalF = b, (σ_{a·}, h_a), f at (gridPt T N i = iT/N, nodeState i = (X_i, Y_i, Z_i,
 U_i) ∈ TupleH, lawP2 μ (nodeState i) = Law(Θ_i) on H); evalG = g(X_N, Law X_N)_c.
Against the reading:
 * Forward equation (3.3): drift b τ + χ τ ✓; σ ΔW + ∫ h dÑ + γ ΔW + ∫ η dÑ = I_i((σ_{a·}, h_a)
   + (γ_{a·}, η_a)) on coordinate a, I_i(z,u) = z·ΔW_i + ∫_(t_i,t_{i+1}] u dÑ the L² extension of
   the cell map over (iτ,(i+1)τ] (levyL2StepOver) ✓; a.s. ✓.
 * Backward equation (3.4): −f τ + φ τ + Z ΔW + ∫ U dÑ + ΔM, coordinatewise, a.s. ✓.
 * Terminal Y_N = g(X_N, Law X_N) + ζ a.s. ✓.
 * Coefficients at t_i, the full node tuple and its own law (lawP2 = P.map Θ_i, since Θ_i is L²
   by the tuple's fields; the junk branch dirac 0 is never taken) ✓; h at Θ_i, coordinate a ✓.
 * Θ ∈ S_π: from HVecTuple's fields -- X, Y, M adapted to ℱ_{t_k} and L², Z (with U) ℱ_{t_i}-
   measurable L², M_0 = 0 a.s., E[ΔM_i | ℱ_{t_i}] = 0, and ⟪I_i U, ΔM_i⟫ = 0 for every ℱ_{t_i}-
   measurable L² integrand U, which (U ranging over 1_A·(e_j,0), 1_A·(0,a)) is the conditional
   orthogonality to ΔW_i and to ∫ a dÑ_i of Definition 3.3 ✓.
 * Initial condition: not part of Solves (my reading listed X'_0 = ξ_0 as part of E_λ). The
   perturbed scheme (3.3)-(3.4) of §3.2 leaves X'_0 free (Prop. 3.5 carries E|δX_0|²), and GridWP
   adds X_0 =ᵐ ξ₀ separately; so the split is a representation choice.
 * The forward integrand must be a.e. equal to an ℱ_{t_i}-measurable L² integrand S: the paper's
   integral ∫ h_i dÑ_i presupposes h_i ∈ L²(Ω,F_{t_i};L²(ν)) (and under (2.3) + Lipschitz +
   origin integrability the evaluation is such), so no paper solution is excluded.
 * Θ's own coefficient-value fields (b, s, f, g of HForwardData/HBackwardData) are ignored by
   Solves (junk fields; solves_iff relates Solves to the follower that fills them).
 * Time points use T (gridPt T N i) and the step uses D.τ; they agree (τ = T/N) at the drivers
   levyL2GridDriversEnl … (hτ : 0 < T/N) N at which every use instantiates it.
 * Filtration: ℱ of the drivers (the enlarged augmented filtration at t_i at the paper's
   instance) ✓.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Coordinatewise: n scalar forward and m scalar backward coordinates with integrands in
H = R^d ⊕₂ L²(ν) (row of Z_i with coordinate of U_i; row of σ_i with coordinate of h_i; row of
γ_i with coordinate of η_i); the cell increment z·ΔW + ∫ u dÑ restores the paper's stochastic
terms. (2) The initial condition is not part of Solves (as in the perturbed scheme of §3.2, whose
X'_0 is free); GridWP imposes X_0 = ξ₀ a.s. (3) The forward integrand enters through an
ℱ_{t_i}-measurable L² class a.e. equal to the evaluated coefficient, which the paper's integral
presupposes. (4) Θ's coefficient-value fields are ignored. (5) Times iT/N and step D.τ are
separate parameters, equal at every use (τ = T/N). (6) S_π membership and admissibility of M are
the fields of HVecTuple (M_orth over all adapted L² integrands ⇔ the two conditional
orthogonalities). Each leaves the set of solutions the paper's, modulo null sets.
Disagreements with the author's review (shown 2026-10-19T03:45:53Z): none
