### B:app:wp: Dissertation.PaperSpec.B.TwoSourceStability
Pins: manuscript B None; project 15bd5d7ba684542e25211dbf29c0192b49835e5b; hash b9e12a3d1c923658d51d553f40f8908b (pl-fp-v1:4ad5237ab8dab0e7212de172d04c5ad637f7252eb533b0c5e4ecf7c5fc804931)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T09:31:44Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T09:16:53Z):
# Reading of def:Dissertation.PaperSpec.B.TwoSourceStability (locked before seeing any Lean)

Passage: App. A.3 (B:app:wp), step (i) and the proof of Lemma A.2 (B:lem:contstep):
"Proposition B:prop:pert holds for every E_lambda, uniformly in lambda, with L replaced by L'
and alpha by alpha_*; write tau*_stab for the resulting threshold" and "Apply Proposition
B:prop:pert to the solutions driven by s^1 and s^2. Its proof uses only their difference
equations, so neither tuple need solve the unperturbed scheme; the perturbation data are
s^1 - s^2. Hence ... I_{lambda_0} is Lipschitz in its source, in the S_pi-norm, with a constant
K*_stab independent of lambda_0", K*_stab being the square root of the uniform squared-estimate
constant of Prop. 3.5.

The notion: two-source coefficient-perturbation stability below a threshold. For a coefficient
system (b,sigma,h,f,g) (here any system satisfying Assumptions 2.2-2.5 with the given constants,
in particular every homotopy system E_lambda with L', alpha_*), a threshold tau_stab and a
constant C_stab: for every grid with tau < tau_stab and every two tuples Theta^1, Theta^2 in
S_pi each solving the perturbed scheme (B:eq:pfwd)-(B:eq:pbwd) of that same system with its own
square-integrable adapted source s^k = (chi^k, gamma^k, eta^k, phi^k, zeta^k) (chi_i, gamma_i,
eta_i, phi_i F_{t_i}-measurable square integrable; zeta F_T-measurable square integrable;
coefficients evaluated along each tuple at its own full-tuple law; Y^k_N = g(X^k_N, Law(X^k_N))
+ zeta^k; arbitrary initial data X^k_0 in L^2(F_0)),

  max_i E|dX_i|^2 + max_i E|dY_i|^2 + sum_i tau E|dZ_i|_F^2 + sum_i tau E||dU_i||^2
     + E|dM_N|^2
  <= C_stab ( E|dX_0|^2 + E|zeta^1 - zeta^2|^2
              + sum_i tau E[|dchi_i|^2 + |dgamma_i|_F^2 + ||deta_i||^2 + |dphi_i|^2] ),

d = difference of the two tuples / sources. (The one-source Prop. 3.5 is the case where one
tuple has zero source, i.e. is the exact discrete solution.)

As a threshold notion used in the tau_wp clause: tau_stab and C_stab are functions only of
(L, T, ||G||, c_G, alpha, beta1, beta2, rank case), and the property holds for every system
satisfying the assumptions with those constants, uniformly (that is what "uniformly in lambda"
needs). The S_pi norm is the paper's (max_i E|M_i|^2 = E|M_N|^2 for admissible M). Faithful
Lean: the above with the paper's S_pi (admissible M with M_0 = 0), the paper's perturbed scheme
(signs: +chi tau + gamma dW + int eta dNtilde forward; +phi tau backward; +zeta terminal), the
paper's perturbation norm P, and strict tau < tau_stab. It must not be a weaker/other inequality
(e.g. missing the dM or initial-datum term), nor restricted to a narrower class of tuples than
those the continuation step applies it to (the solution operator's outputs, i.e. all S_pi
solutions of the sourced scheme), nor vacuous (e.g. a class of tuples that is empty).
Comparison (verdict recorded 2026-10-19T09:24:04Z):
# Comparison: def:Dissertation.PaperSpec.B.TwoSourceStability (AppAThreshold.lean:36-76)

Against my locked reading (two-source coefficient-perturbation stability below a threshold, the
form in which Lemma A.2 applies Prop. 3.5):

* Parameters: τs, Cs : ℝ⁷ × Ordering → ℝ, evaluated at (L, T, ‖G‖ = ‖GX G‖, c_G =
  (sMin G ^ 2)⁻¹, α, β1, β2, compare m n): functions of the listed parameters and the rank case
  only, as Prop. 3.5 requires. ✓
* Class of systems: every basis (Lévy driver, independent G0, enlarged usual filtration), n, m >= 1,
  T > 0, coefficients C with (2.3), Assumption 2.2 (with ξ0), Assumption 2.3 (L), full rank G,
  Assumption 2.5 (α, β1, β2) — uniformly, so in particular every homotopy level E_λ with
  (L', α_*) is covered by evaluating at those parameters. ✓
* Threshold positivity: 0 < τs(...) at admissible data. ✓ ("τ_stab > 0").
* Grid: every N >= 1 with Convention 3.1 at N (node Lipschitz bound and (2.7) at t_i, i < N, with
  L, β1, β2) and T/N < τs (strict). ✓
* Tuples: every Θ1, Θ2 in S_π (HVecTuple) each solving the perturbed scheme with its own data
  pert_k (IsPerturbedScheme: X_{i+1} = X_i + τ(b_i + χ_i) + I_i(s_i + γ_i), γ_i carrying the rows
  of γ and the coordinates of η; Y_{i+1} = Y_i - τ(f_i - φ_i) + I_i(Z_i,U_i) + ΔM_i;
  Y_N = g + ζ — the signs of (B:eq:pfwd)-(B:eq:pbwd)), each following C at its own laws
  (Follows). Perturbation data HVecPert: χ_i, γ_i (= (γ_i, η_i)), φ_i F_{t_i}-measurable L^2,
  ζ F_T-measurable L^2. ✓
* Initial data: Θ1's initial value is ξ0, Θ2's is arbitrary. My reading had both arbitrary in
  L^2(F_0). Since ξ0 is universally quantified and Assumption 2.2 asks of it only
  F_0-measurability (enlJoint at 0) and square integrability, and the initial value of any
  HVecTuple has both properties (Acceptance's assumption22_initial), this restriction loses
  nothing: instantiate ξ0 := X^1_0. ✓ (representation)
* Estimate: Θ1.cand.Dpi Θ2.cand = max_k E|δX_k|^2 + max_k E|δY_k|^2 + Σ_i τ Σ_c E‖δ(Z,U)_{c,i}‖^2
  + E|δM_N|^2 = ‖Θ1 − Θ2‖²_{S_π} (the paper's norm; E|M_N|^2 = max E|M_i|^2 for admissible M),
  ≤ Cs·(E|δX_0|^2 + E|ζ2 − ζ1|^2 + Σ_i (T/N)(E|δχ_i|^2 + Σ_a E‖δγ_{a,i}‖^2 + E|δφ_i|^2)), the γ
  term being E[|δγ_i|_F^2 + ‖δη_i‖^2_{L^2(nu)}]. Exactly the paper's
  C_stab(E|δX_0|^2 + E|ζ|^2 + 𝒫) at the data s^1 − s^2. ✓
* S_π membership of the tuples: HVecTuple fields (L^2, adaptedness, M_0 = 0, martingale
  increments, orthogonality to all I_i U), plus square-integrable adapted coefficient-value
  fields, automatic for evaluations along S_π tuples under (2.3) and the node Lipschitz bound;
  so the class of tuples the estimate covers is all S_π solutions of the sourced scheme, as the
  continuation step needs. ✓
* Not vacuous as a notion: satisfiable with a positive threshold (Acceptance proves it at
  meshOfData/constOfData); not trivially satisfiable (τs must be positive at admissible data).

Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices, each harmless:
1. The first tuple's initial value is tied to the system's datum ξ0 while the second is free;
   ξ0 is universally quantified and Assumption 2.2 asks of it only F_0-measurability and
   square integrability, which every tuple's initial value has, so taking ξ0 := X^1_0 recovers
   the paper's two arbitrary initial data.
2. Convention 3.1 enters per grid with the constants L, β1, β2 of the assumptions (nodes
   t_i, i < N).
3. S_π and the perturbed scheme are coordinatewise (HVecTuple, HVecPert), the jump defect η
   carried with the Brownian defect γ in R^d (+)_2 L^2(nu); M's admissibility as unconditional
   orthogonality to all increments of F_{t_i}-measurable integrands (equivalent to the paper's
   conditional form); coefficient values as square-integrable adapted fields (automatic).
4. The threshold and constant are real-valued functions of (L, T, ‖G‖, c_G, α, β1, β2) and the
   rank case (an Ordering), with positivity of the threshold required at admissible data.
Disagreements with the author's review (shown 2026-10-19T09:31:36Z): No disagreement with the reading or the verdict. One point the review leaves implicit: the first
tuple's initial value is tied to ξ0 while the second is free; this loses nothing because ξ0 is
universally quantified and Assumption 2.2 asks of it only F_0-measurability and square
integrability, which every tuple's initial value has (so the paper's two arbitrary initial data
are recovered with ξ0 := X^1_0). Also implicit: the jump defect η is carried inside γ (the norm
‖γ‖^2 on R^d (+)_2 L^2(ν) is |γ row|^2 + ‖η coordinate‖^2), so the 𝒫 term is the paper's.
