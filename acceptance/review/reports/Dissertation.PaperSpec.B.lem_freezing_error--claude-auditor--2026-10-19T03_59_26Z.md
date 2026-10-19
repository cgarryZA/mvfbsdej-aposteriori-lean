### B:lem:freezing-error: Dissertation.PaperSpec.B.lem_freezing_error
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba14bda5426441e8d45 (pl-fp-v1:f93362040ccb0ab6344dd3e35ec75c5e367c9f8d3adf6dab8acbf77734069046)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:59:26Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:43:32Z):
# Reading: Lemma B.1 (B:lem:freezing-error), appendices.tex:781

Context. The lemma sits in Appendix B.2 and is invoked inside the proof of Proposition 6.6
(discretisation error). Its objects are those of that proof: Theta=(X,Y,Z,U) is the continuous
square-integrable solution (in the class S of Sec. 2.3) of the MV-FBSDEJ (1.1) on the standing
Brownian-Poisson basis; the grid is uniform, t_i = i tau, tau = T/N.

Setting a faithful statement must have.
* Standing basis: (Omega,F,(F_t),P), d-dim Brownian W, Poisson random measure N on [0,T]xE with
  intensity dt nu(de), nu sigma-finite on a countably generated (E, calE), independent of W;
  compensated measure Ntilde; filtration = usual augmentation of W, N and an independent F_0.
* Coefficients b, sigma, h, f : [0,T] x H x P_2(H) -> R^n, R^{nxd}, L^2(nu;R^n), R^m and
  g : R^n x P_2(R^n) -> R^m, deterministic, jointly Borel; H = R^n x R^m x R^{mxd} x L^2(nu;R^m).
* Hypotheses: the lemma states none of its own; it inherits those of Prop 6.6 (Assumptions
  2.2-2.5 and 6.4, standing basis). Its proof uses only: Lipschitz (Ass 2.3) -- at the node t_i,
  i.e. in the nodewise form that Remark 3.2 says follows from Ass 6.4; the time modulus omega of
  (6.3) (Ass 6.4, but the inequality only needs omega(tau) finite); and Theta in S with the
  L^2 moment bounds (sup_t E|X_t|^2, sup_t E|Y_t|^2, E int |Z|^2, E int ||U||^2 finite).
  A statement with fewer hypotheses than Prop 6.6 (e.g. dropping monotonicity, or replacing
  "the unique solution" by "any solution in S") is broader and fine. Hypotheses beyond Prop 6.6's
  (e.g. bounded coefficients, finite nu, extra regularity of Theta) would be narrower.
* Objects:
  - sampled tuple: smX_i = X_{t_i}, smY_i = Y_{t_i},
    smZ_i = tau^{-1} E[ int_{t_i}^{t_{i+1}} Z_s ds | F_{t_i} ],
    smU_i = tau^{-1} E[ int_{t_i}^{t_{i+1}} U_s ds | F_{t_i} ] (Bochner, L^2(nu)-valued);
    smTheta_i = (smX_i, smY_i, smZ_i, smU_i), smmu_i = Law(smTheta_i) on H.
  - freezing defects, for s in [t_i,t_{i+1}):
    delta_i psi(s) = psi(s, Theta_s, mu_s) - psi(t_i, smTheta_i, smmu_i), psi in {b,sigma,f},
    with Theta_s = (X_s,Y_s,Z_s,U_s), mu_s = Law(Theta_s);
    delta_i h(s,e) = h(s, Theta_s^-, e, mu_s^-) - h(t_i, smTheta_i, e, smmu_i),
    Theta_s^- = (X_{s-}, Y_{s-}, Z_s, U_s), mu_s^- its law.
  - auxiliary tuple (6.6)=(B:eq:auxcont): auX_0 = smX_0, auY_0 = smY_0, auZ = smZ, auU = smU,
    auM = 0, and for i < N
    auX_{i+1}-auX_i = smb_i tau + smsigma_i DeltaW_i + int_E smh_i DeltaNtilde_i,
    auY_{i+1}-auY_i = -smf_i tau + smZ_i DeltaW_i + int_E smU_i DeltaNtilde_i,
    smpsi_i = psi(t_i, smTheta_i, smmu_i); DeltaW_i = W_{t_{i+1}}-W_{t_i},
    DeltaNtilde_i = Ntilde((t_i,t_{i+1}], de).
  - omega(tau) = max_psi sup_{|t-s|<=tau} sup_{theta,mu} ||psi(t,theta,mu)-psi(s,theta,mu)||
    / (1+|theta|+W_2(mu,delta_0)) (sup over all points, not a.e.).
  - Reg(tau) = max_{0<=i<=N-1} sup_{t in [t_i,t_{i+1}]} (E|X_t-X_{t_i}|^2 + E|Y_t-Y_{t_i}|^2)
    + sum_i E int_{t_i}^{t_{i+1}} (|Z_s-smZ_i|_F^2 + ||U_s-smU_i||^2) ds.
* Conclusion (two clauses), with ONE constant C chosen before the grid (independent of N/tau;
  it may depend on L, T and the solution's L^2 moment bound, i.e. on the model and Theta):
  for every N >= 1 (the lemma has no mesh restriction; "for all sufficiently small tau" would be
  a slight narrowing),
  (B.1) sum_{i=0}^{N-1} int_{t_i}^{t_{i+1}} E[|delta_i b|^2 + |delta_i sigma|_F^2 + |delta_i f|^2
        + ||delta_i h(s,.)||_{L^2(nu)}^2] ds <= C (omega(tau)^2 + Reg(tau));
  (B.2) max_{0<=i<=N} E|smX_i-auX_i|^2 + max_{0<=i<=N} E|smY_i-auY_i|^2
        <= C (omega(tau)^2 + Reg(tau)).
* Integrals/expectations must not be able to hide non-integrability (e.g. a Bochner integral that
  is 0 for a non-integrable integrand would make (B.1) trivially true); either lintegral-valued or
  integrability guaranteed.
* Non-vacuity: hypotheses must be met by an instance the paper intends (e.g. the linear benchmark
  with its continuous solution, or a trivial model with a solution in S).
* The paper does claim both clauses at this revision (B.1 = eq freezesum, B.2 = eq discgap).
Comparison (verdict recorded 2026-10-19T03:50:28Z):
# Comparison: lem_freezing_error (Dissertation/PaperSpec/B/AppB.lean:30-56)

Item by item against my locked reading.

Setting.
* Standing basis: `D : LevyDriver P d ν` (d-dim Brownian W, Poisson random measure N with
  intensity dt ν, σ(W) independent of σ(N)), `ν` σ-finite, `E` countably generated, `𝒢₀`
  independent of the joint filtration, filtration `enlJoint 𝒢₀ D h𝒢₀` = usual augmentation
  (right-continuous + null sets) of the joint filtration initially enlarged by `𝒢₀`. Matches §2.1.
* Coefficients `Coeffs ν n m d` on `TupleH` with `P2 (TupleH)`, `JointBorel T C` = (2.3)
  deterministic jointly Borel. Matches §2.3.
* `0 < n`, `0 < m`: the paper's state spaces are nontrivial; harmless.

Hypotheses. `Assumption22`, `Assumption23` (dt-a.e. diagonal Lipschitz with the Hilbert W₂,
terminal Lipschitz), `CoeffTimeRegular T C` (ω(τ) → 0, τ → 0⁺), and `SolutionSEnl` (a solution
of (1.1) in the class 𝒮 over the standing filtration, with `γ` the representative of the jump
coefficient at the predictable tuple). Ass 2.4 (G) and 2.5 (monotonicity) are NOT assumed:
the proposition is broader than the context of Prop 6.6 in which the lemma is printed; the
proof in the paper uses only Lipschitz, ω and the moment bounds, so nothing is lost. Under
2.2-2.5 the solution is unique, so "for every solution in 𝒮" covers "the solution".

Constant. `∃ K : ℝ → ℝ → ℝ≥0∞ → ℝ≥0∞` chosen before everything, evaluated at
`(L, T, freezeMoment)` with `freezeMoment = T(1 + 2(sup E|X|² + sup E|Y|²)) + 2(E∫|Z|² + E∫‖U‖²)`
(the solution's L² moment bound), required finite (`< ⊤`). Independent of N, of the dimensions
and of ν. This is at least as strong as my reading (C chosen before the grid, may depend on L,
T, moment bound). ✓

Clause (B.1). `∀ N [NeZero N]`, no mesh restriction ✓. `freezeSum` = Σ_{i<N} ∫⁻_{[t_i,t_{i+1}]}
∫⁻ freezeSq dP ds in ℝ≥0∞ (lintegral: no Bochner junk) ✓; `freezeSq` = |δb|²+|δσ|²_F+|δf|²+‖δh‖²
with ψ(s, Θ_s, Law Θ_s) − ψ(t_i, Θ̌_i, Law Θ̌_i), and for h the predictable tuple
(leftLimProc X, leftLimProc Y, Z, U) and its law ✓. RHS `K * (timeModulus T C (T/N)^2 + reg …)`
with ω of (6.3) (sup over s,t ∈ [0,T], all θ, all μ ∈ P₂(H), Hilbert norm in the growth weight,
each coefficient in its own norm, ℝ≥0∞-valued) and Reg of (6.2) (single sup over t of the X+Y
sum; Z, U projection terms with the conditional cell averages over `enlJoint`) ✓.

Clause (B.2). `ENNReal.ofReal (Dpi (sampledCand h hτ) (auxSampled h hτ hJ hnodes)) ≤ K * (...)`.
`sampledCand` = (X_{t_i}, Y_{t_i}, (Ž_i, Ǔ_i) coordinatewise, M = 0); `auxSampled` has the same
Z and M = 0, X̄_k = X_0 + Σ_{j<k}(b̌_j τ + I_j(σ̌_j, ȟ_j)), Ȳ_k = Y_0 − Σ_{j<k}(f̌_j τ − I_j(Ž_j,Ǔ_j)),
coefficients at the node t_j along the sampled tuple at its own law, I_j the L² stochastic
integral over (t_j, t_{j+1}] (continuous linear extension of the cell map z·ΔW + ∫u dÑ). So the
Z and M channels of `Dpi` vanish and `Dpi` = max_k Σ_a E|δX_{a,k}|² + max_k Σ_c E|δY_{c,k}|²
= max_k E|X̌_k − X̄_k|² + max_k E|Y̌_k − Ȳ_k|², k = 0..N: exactly (B.2) ✓. All components of
`HVecCand` are `MemLp`, so the Bochner integrals in `Dpi` are of integrable functions (no junk).

Extra conclusion. `∃ hnodes : ∀ i < N, DiagonalLipschitzHAt … (gridPt T N i) L C`: the
nodewise Lipschitz bound with the same L at every node. This is needed only to make the
auxiliary well-typed (square integrability of the node coefficients); the data of `auxSampled`
do not depend on the proof. The paper asserts this fact (Remark 3.2: under Ass 6.4 the dt-a.e.
structural inequalities extend to every t < T, with the same constants). It adds a true (by the
paper) conclusion; it narrows nothing.

Representation choices (harmless): coordinate encoding of states and the per-coordinate
integrand pair (row of Z, coordinate of U) ∈ ℝ^d ⊕₂ L²(ν) (an isometry, `integrandCoordEquiv`);
cells closed [t_i, t_{i+1}] instead of [t_i, t_{i+1}) (null difference); laws via `lawP2`
(junk Dirac 0 only for non-L² inputs, which occur only on a null set of times s inside the ds
integral); jump increment as the L² extension of the cell map.

Witness. `Dissertation.Acceptance.B.sec6_hypotheses`: the linear benchmark of §8.1.1 at G = 1,
ā = c̄ = Ḡ = 1/5, β₁ = β₂ = 1, σ₀ = h₀ = 1/2, ν = Dirac (one mark of mass 1), T = 1, with
JointBorel, Ass 2.2, 2.3, 2.5, rank, Ass 6.4 and a solution in 𝒮 (`ContinuousSolution`, i.e.
∃ γ, SolutionSEnl). This is the base instance of Table 8.1 and meets every hypothesis of the
lemma's proposition. Non-vacuous.

Is the clause claimed by the paper at this revision? Yes: (B:eq:freezesum) and (B:eq:discgap)
of Lemma B.1.

Verdict: broader (it drops Ass 2.4/2.5 of the surrounding context, and makes the constant
depend only on L, T and the moment bound); the printed claim is the instance obtained under the
standing Assumptions 2.2-2.5 and 6.4 with Θ the unique solution in 𝒮.
Witness: —
Verdict: broader — Broader than the printed lemma in two respects, with the printed claim as an instance:
(1) hypotheses: only (2.3) joint Borel, Assumptions 2.2, 2.3, 6.4 and a solution in 𝒮 are
assumed; the printed lemma lives inside the proof of Prop 6.6 under Assumptions 2.2-2.5 and
6.4. Instantiation: under 2.2-2.5 + 6.4 on the standing basis, take Θ the unique solution in 𝒮
(it satisfies SolutionSEnl), and the hypotheses 2.2, 2.3, 6.4 are among the assumed ones.
(2) the constant K is a function of (L, T, the solution's moment constant) only, chosen before
everything; the printed generic C is in particular of this kind for each model.
The proposition also asserts the nodewise Lipschitz bound at the grid nodes (Remark 3.2) as
`∃ hnodes`, used only to build the auxiliary; that fact is claimed by the paper. Representation
choices (coordinates, closed cells, L²-extension of the cell increment, Dπ form of (B.2) whose
Z and M channels vanish identically) are harmless.
Disagreements with the author's review (shown 2026-10-19T03:59:17Z): One disagreement, on the verdict label, not on the content. The author's review says the
proposition states "the setting of §6, whose hypotheses the proposition states", and records
"faithful". The setting of §6 (Prop 6.6, in whose proof the lemma is printed) includes
Assumptions 2.4 and 2.5; the proposition assumes only (2.3), Assumptions 2.2, 2.3 and 6.4 (as the
author's own summary lists). It is therefore broader than the printed lemma in its context, with
the printed claim as the instance under 2.2-2.5 + 6.4 with Θ the unique solution in 𝒮; the
constant K depending only on (L, T, moment constant) is also at least as strong as the printed
generic C. I agree with everything else: the Dπ form of (B:eq:discgap) (shared integrands, zero
martingale), the nodewise bound as a conclusion justified by Remark 3.2, uniformity in N, and the
witness.
