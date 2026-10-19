### B:lem:freezing-error: Dissertation.Aposteriori.auxFwdStep
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash e7437d1d426c2c5eb61cf89c1724ca47 (pl-fp-v1:d3bea0cd5c2f4f1c5999a5eb7dbc3695520e406bdbebf3a4d2e3b3136098e895)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:59:47Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:44:28Z):
# Reading: def auxFwdStep (used by Lemma B.1)

Paper notion. The forward increment of the auxiliary tuple of (6.6) (B:eq:auxcont):
  auX_{i+1} - auX_i = smb_i tau + smsigma_i DeltaW_i + int_E smh_i(e) DeltaNtilde_i(de),
with smpsi_i = psi(t_i, smTheta_i, smmu_i) for psi in {b, sigma, h}; smh_i is the
L^2(nu;R^n)-valued jump coefficient at the node evaluated at the sampled tuple and its law.
A faithful Lean definition: for i < N,
  tau * b(t_i, smTheta_i, Law smTheta_i) + sigma(t_i, smTheta_i, Law smTheta_i) DeltaW_i
  + (compensated-Poisson integral over cell i of the F_{t_i}-measurable L^2(nu)-valued integrand
     h(t_i, smTheta_i, ., Law smTheta_i)).
Check: coefficients at the node t_i, at the sampled tuple (X_{t_i}, Y_{t_i}, smZ_i, smU_i) and
ITS law (not at the auxiliary tuple, not at mu_{t_i}); matrix-vector product sigma DeltaW;
compensated integral as an L^2 stochastic integral of a simple predictable integrand; no
feedback through auX. A generic definition (taking any tuple) is fine if instantiated at the
sampled tuple it gives this.
Comparison (verdict recorded 2026-10-19T03:51:44Z):
# Comparison: auxFwdStep (Dissertation/Aposteriori/DiscgapAux.lean:110-115)

Lean: for a forward coordinate a and a step j < N,
  auxFwdStep a j ω = τ · b̌_{a,j}(ω) + I_j((σ̌, ȟ)_{a,j})(ω),
b̌_{a,j} = `evalB` = C.b(t_j, Θ̌_j, Law Θ̌_j)_a, and `evalS j a` = `integrandCoordEquiv` applied to
(σ(t_j, Θ̌_j, Law Θ̌_j), h(t_j, Θ̌_j, Law Θ̌_j)) at a, i.e. the pair (row a of σ̌_j, coordinate a
of ȟ_j) ∈ ℝ^d ⊕₂ L²(ν) (`integrandCoordEquiv_apply`: (z,u) ↦ (z_{a·}, u_a), an isometry); I_j the
grid-driver increment (L² extension of the cell map z·ΔW + ∫ u dÑ over (t_j, t_{j+1}]).

Against my reading (ΔX̄_j = b̌_j τ + σ̌_j ΔW_j + ∫ ȟ_j ΔÑ_j):
* node time t_j = gridPt T N j, sampled tuple (X_{t_j}, Y_{t_j}, Ž_j, Ǔ_j) (`nodeState_sampledCand`)
  and its own law (not the auxiliary's, not μ_{t_j}) ✓; no feedback through X̄ ✓;
* (σ̌_j ΔW_j)_a = Σ_k σ̌_{a,k} ΔW^k_j and (∫ ȟ_j ΔÑ_j)_a = ∫ ȟ_{j,a} ΔÑ_j: the increment of the
  pair (row a, coordinate a) ✓; compensated integral as an L² stochastic integral ✓;
* junk: `incr` returns 0 unless `evalS j a` is MemLp and ℱ_{t_j}-measurable. Measurability holds
  under (2.3) JointBorel; square integrability under the node Lipschitz bound (memLp_auxFwdStep
  uses hJ and hL). In the only use (Lemma B.1's proposition) both are available (JointBorel is a
  hypothesis and the node Lipschitz bound is part of the conclusion `∃ hnodes`), and where they
  fail the paper's integral is not defined either. Harmless.
Verdict: faithful with representation choices (coordinatewise encoding; increment as an L²
representative with an unreachable junk branch).
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) coordinatewise encoding — one real step per forward coordinate a,
with the forward integrand the pair (row a of σ̌_j, coordinate a of ȟ_j) ∈ ℝ^d ⊕₂ L²(ν) via the
isometry integrandCoordEquiv, whose increment is (σ̌_jΔW_j)_a + ∫ ȟ_{j,a} dÑ_j; (2) the increment
as an L² representative (HGridDrivers.incr) that is 0 for a non-square-integrable or
non-ℱ_{t_j}-measurable integrand — unreachable in the use (JointBorel and the node Lipschitz
bound give both), and in that case the paper's step is undefined anyway. Harmless.
Disagreements with the author's review (shown 2026-10-19T03:59:39Z): No disagreement on the meaning. One omission in the author's entry: it writes the step as
b̌ τ + I_j(σ̌, ȟ) without recording that `HGridDrivers.incr` returns 0 when the forward integrand
(σ̌, ȟ)_{a,j} is not square integrable or not ℱ_{t_j}-measurable. The definition therefore equals
the printed step only when the node coefficient evaluations along the sampled tuple are in L² and
measurable; this holds wherever the definition is used (JointBorel is assumed and the node
Lipschitz bound is part of Lemma B.1's conclusion), so the verdict is unaffected, but the review
should state it.
