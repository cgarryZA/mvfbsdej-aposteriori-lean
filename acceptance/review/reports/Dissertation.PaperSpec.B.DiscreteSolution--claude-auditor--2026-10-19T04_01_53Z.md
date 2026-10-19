### B:eq:dbwd, B:eq:dfwd: Dissertation.PaperSpec.B.DiscreteSolution
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 552e6c9181ab42c6291591fb12e21909 (pl-fp-v1:0ae29618438206958e05e7f6d6719c46e5f9323304b50a0e388930fa33927b6d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:01:53Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:37Z):
# Reading: def DiscreteSolution (equations (3.1)-(3.2), body.tex:341)

Paper notion. The exact discrete (forward-Euler) solution exTheta = (exX, exY, exZ, exU, exM) in
S_pi on the uniform grid t_i = i tau, tau = T/N:
* class S_pi: exX_i in R^n, exY_i in R^m (i = 0..N) F_{t_i}-adapted with max_i E|.|^2 < inf;
  exZ_i in R^{mxd}, exU_i in L^2(nu;R^m) (i = 0..N-1) F_{t_i}-measurable, square integrable;
  exM in M^2(pi;R^m): adapted, square-integrable, M_0 = 0, admissible:
  E_i[DeltaM_i] = 0, E_i[DeltaM_i DeltaW_i^T] = 0, E_i[DeltaM_i (int_E a DeltaNtilde_i)^T] = 0
  for every i and every square-integrable F_{t_i}-measurable L^2(nu)-integrand a.
* equations, for i = 0..N-1 (a.s.):
  exX_0 = xi_0,
  exX_{i+1} - exX_i = b_i tau + sigma_i DeltaW_i + int_E h_i DeltaNtilde_i,
  exY_{i+1} - exY_i = -f_i tau + exZ_i DeltaW_i + int_E exU_i DeltaNtilde_i + (exM_{i+1}-exM_i),
  exY_N = g(exX_N, Law(exX_N)),
  psi_i = psi(t_i, exX_i, exY_i, exZ_i, exU_i, exmu_i), exmu_i = Law(exX_i,exY_i,exZ_i,exU_i)
  (full-tuple law on H), h_i(e) = h(t_i, ..., e, exmu_i); coefficients at the NODE t_i, the
  representative fixed in Convention 3.1 (i.e. the given pointwise maps).
* DeltaW_i, DeltaNtilde_i(de) = Ntilde((t_i, t_{i+1}], de) on the standing basis; the jump
  integral is the compensated-Poisson L^2 integral of an F_{t_i}-measurable integrand.
A faithful Lean definition: a predicate on a discrete tuple stating all of the above (or an
equivalent form, e.g. the backward equation as the Kunita-Watanabe decomposition of
DeltaY_i + f_i tau). Edge cases: Law of a non-measurable tuple (Measure.map junk = 0) must not
arise -- measurability must be part of the predicate; equalities a.s. (or everywhere, which is
stronger -- acceptable only if it does not exclude the intended solutions, since stochastic
integrals are defined only a.s.); admissibility conditional (E_i) or the equivalent
unconditional form tested against F_{t_i}-measurable bounded multipliers; integrability of all
products so the conditional expectations are meaningful (Lean's condexp of non-integrable = 0
would make the orthogonality conditions vacuous for such M). Weakening admissibility (e.g. only
unconditional E[DeltaM DeltaW^T] = 0) would admit non-solutions; strengthening (e.g. M = 0)
would lose genuine solutions (the sine benchmark has exM != 0).
Comparison (verdict recorded 2026-10-19T03:59:03Z):
# Comparison: DiscreteSolution (Dissertation/PaperSpec/B/Setting.lean:39-46)

Lean: Θ : HVecTuple over the grid drivers of enlJoint with τ = T/N, and
DiscreteSolution := Θ.IsScheme ∧ Θ.Follows C T ∧ ∀ a, X_{a,0} = ξ₀_a a.e.
Unfolded (HGridHalves.lean, HGridVector.lean, HVecFollows.lean):
* class: per forward coordinate a — X_{a,k} (k ≤ N) MemLp, strongly enlJoint(t_k)-measurable, and
  the stored coefficient values b_{a,i}, s_{a,i} ∈ ℝ^d ⊕₂ L²(ν) (i < N), MemLp and
  ℱ_{t_i}-measurable; per backward coordinate c — Y_{c,k}, M_{c,k} (k ≤ N), the integrand pair
  Z_{c,i} = (row c of Z_i, coordinate c of U_i) (i < N), f_{c,i}, g_c, all MemLp and adapted;
  M_{c,0} = 0 a.s.; E[M_{c,i+1} − M_{c,i} | ℱ_{t_i}] = 0; ⟨I_i U, M_{c,i+1} − M_{c,i}⟩_{L²} = 0 for
  every U ∈ L²(ℱ_{t_i}; ℝ^d ⊕₂ L²(ν));
* IsScheme: a.s. X_{a,i+1} = X_{a,i} + τ b_{a,i} + I_i(s_{a,i});
  Y_{c,i+1} = Y_{c,i} − τ f_{c,i} + I_i(Z_{c,i}) + (M_{c,i+1} − M_{c,i}); Y_{c,N} = g_c;
* Follows: b_{a,i} = b(t_i, Θ_i, Law Θ_i)_a, s_{a,i} = (row a of σ, coordinate a of h)(t_i, Θ_i,
  Law Θ_i), f_{c,i} = f(t_i, Θ_i, Law Θ_i)_c, g_c = g(X_N, Law X_N)_c, Θ_i = nodeState i =
  (X_i, Y_i, Z_i, U_i) ∈ H (full-tuple law on H via lawP2), t_i = gridPt T N i;
* X_0 = ξ₀ a.s.
Against my reading:
* S_π membership (square-integrable, adapted to the standing filtration at the nodes; Z, U on
  i < N) ✓;
* admissibility: M₀ = 0 ✓, E_i[ΔM_i] = 0 ✓; the orthogonality is stated unconditionally against
  the increments of every square-integrable ℱ_{t_i}-measurable integrand. This is equivalent to
  the printed conditional form: taking U = 1_B(e_k, 0) and U = 1_B(0, a) with B ∈ ℱ_{t_i} gives
  E_i[ΔM ΔW^k] = 0 and E_i[ΔM ∫ a ΔÑ] = 0 (for random ℱ_{t_i}-measurable a, as printed);
  conversely the conditional identities give the unconditional ones by the L² bound
  E|z ΔW ΔM| ≤ √τ ‖z‖₂‖ΔM‖₂. Neither weaker (no non-solutions admitted) nor stronger (M need not
  vanish) ✓;
* equations (3.1)-(3.2) with the coefficients at the node t_i, at the tuple and ITS OWN law ✓;
  terminal condition with Law(X_N) ✓; initial condition ✓; equalities a.s. ✓;
* the stochastic terms: I_i = L² extension of the cell map, i.e. Z_iΔW_i + ∫ U_i ΔÑ_i and
  σ_iΔW_i + ∫ h_i ΔÑ_i coordinatewise ✓;
* measurability is part of the structure, so lawP2's Dirac junk is unreachable (all node states
  are MemLp) ✓.
Implicit requirement: Follows ties the stored coefficient values to the evaluations, and the
structure requires them square integrable — so the evaluations along Θ must be in L²; the
printed scheme needs this anyway for the stochastic integrals to exist, and it is automatic under
the node Lipschitz bound. Not a narrowing.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) coordinatewise halves (one forward record per state coordinate, one
backward record per value coordinate) with the integrand of a coordinate the pair (row of Z_i,
coordinate of U_i) ∈ ℝ^d ⊕₂ L²(ν); (2) the coefficient values are stored fields tied to the
evaluations ψ(t_i, Θ_i, Law Θ_i) and g(X_N, Law X_N) by Follows (so they must be square
integrable, which the printed scheme needs for its stochastic integrals); (3) admissibility of M
as M₀ = 0, E_i[ΔM] = 0 and unconditional L²-orthogonality to I_i U for every ℱ_{t_i}-measurable
square-integrable integrand U — equivalent to the printed conditional identities (indicator
multipliers B ∈ ℱ_{t_i}); (4) the scheme as a.s. equalities with an L² representative of the
increment. Harmless.
Disagreements with the author's review (shown 2026-10-19T04:01:39Z): No disagreement on the meaning. Omission: the entry does not address the admissibility of M,
which is part of the paper's notion of a discrete solution (exM ∈ M²(π)). In the Lean it is carried
by the HVecTuple structure as M₀ = 0, E_i[ΔM] = 0 and unconditional L²-orthogonality of ΔM to
I_i U for every square-integrable ℱ_{t_i}-measurable integrand U; the review should record that
this is equivalent to the printed conditional identities E_i[ΔM ΔWᵀ] = 0,
E_i[ΔM (∫ a ΔÑ)ᵀ] = 0 (indicator multipliers in ℱ_{t_i}), so the predicate neither admits
non-solutions nor excludes genuine solutions with exM ≠ 0.
