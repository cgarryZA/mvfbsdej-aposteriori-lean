### B:lem:freezing-error: Dissertation.Aposteriori.sampledCand
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 5588140eb883c637f61b9c11aaa86492 (pl-fp-v1:881c4dd601910310a153c5616ccf4a90673a1a5603dfe759fe78124464126627)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:11Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:44:28Z):
# Reading: def sampledCand (used by Lemma B.1)

Paper notion. The grid projection of the continuous solution viewed as a discrete tuple,
  smTheta := (smX, smY, smZ, smU, 0),   (Sec. 6, before Prop 6.6; Sec. 7.2 "sm D_pi")
with smX_i = X_{t_i}, smY_i = Y_{t_i} for i <= N, smZ_i = tau^{-1} E_i[int_{t_i}^{t_{i+1}} Z ds],
smU_i = tau^{-1} E_i[int_{t_i}^{t_{i+1}} U ds] for i < N, and orthogonal-martingale channel 0.
"Cand" presumably: the same object packaged in the candidate/discrete-tuple structure of the
implementation, so that the S_pi norm, coefficient evaluations at the nodes and E_pi-type
quantities can be applied to it.
A faithful Lean definition: a discrete tuple whose X_i = X_{t_i} (with t_N = T, so X_N = X_T),
Y_i = Y_{t_i}, Z_i = smZ_i, U_i = smU_i, M_i = 0. Check t_i = i T/N, the conditional expectation
w.r.t. F_{t_i} of the standing filtration, the 1/tau factor, M = 0 (not, e.g., the continuous
remainder), and that the evaluation at i = N of Z, U (junk) is irrelevant where it is used.
Comparison (verdict recorded 2026-10-19T03:52:51Z):
# Comparison: sampledCand (Dissertation/Aposteriori/SampledCand.lean:106-132)

Lean: the bare candidate (element of 𝒮_π over the grid drivers of enlJoint, τ = T/N) with
X_{a,i} = X_a(t_i), Y_{c,i} = Y_c(t_i) for i ∈ Fin (N+1), Z_{c,i} = sampledIntegrand c i = (row c
of Ž_i, coordinate c of Ǔ_i) ∈ ℝ^d ⊕₂ L²(ν) for i ∈ Fin N, and M = 0.
Against my reading (Θ̌ = (X̌, Y̌, Ž, Ǔ, 0)):
* X̌_i = X_{t_i}, Y̌_i = Y_{t_i}, t_i = gridPt T N i = i T/N; at i = N, t_N = T, so X̌_N = X_T,
  Y̌_N = Y_T ✓ (evalG_sampledCand uses gridPt T N N = T);
* Ž_i, Ǔ_i the conditional cell averages over enlJoint (via sampledIntegrand / zCell / uCell),
  with the 1/τ factor ✓ (compared in sampledIntegrand);
* M = 0, trivially admissible ✓; Z only on i < N (no junk index) ✓;
* node σ-algebras of the drivers = enlJoint(iτ) = the standing filtration at t_i ✓; membership in
  𝒮_π is proved from the solution class (square integrability of the states at every time,
  adaptedness, Pythagoras for the cell averages).
The node state of the candidate is the sampled tuple (`nodeState_sampledCand`), so coefficient
evaluations along it are ψ(t_i, Θ̌_i, Law Θ̌_i) ✓.
Verdict: faithful with representation choices (coordinatewise encoding of the integrand channel).
Witness: —
Verdict: faithful with representation choices — Representation choice: the integrand channel is stored per backward coordinate c as the pair
(row c of Ž_i, coordinate c of Ǔ_i) ∈ ℝ^d ⊕₂ L²(ν) — the image of (Ž_i, Ǔ_i) under the isometry
integrandCoordEquiv — so norms and increments are those of (Ž_i, Ǔ_i); states are stored
coordinatewise. The tuple is packaged as an element of 𝒮_π (HVecCand) with membership proofs.
Harmless.
Disagreements with the author's review (shown 2026-10-19T04:00:07Z): none
