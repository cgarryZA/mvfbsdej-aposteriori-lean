### B:lem:freezing-error: Dissertation.Aposteriori.auxBwdStep
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ace8e4778aeb73488b5e525e281eb5ae (pl-fp-v1:780d2fc5fe3507f6cbf79e80db77b73cd3b11385cf2c90950cbb2a2b1d015697)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:59:39Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:44:28Z):
# Reading: def auxBwdStep (used by Lemma B.1)

Paper notion. The backward increment of the auxiliary tuple of (6.6) (B:eq:auxcont), in the
proof of Prop 6.6 / Lemma B.1:
  auY_{i+1} - auY_i = - smf_i tau + smZ_i DeltaW_i + int_E smU_i(e) DeltaNtilde_i(de),
with smf_i = f(t_i, smTheta_i, smmu_i), smTheta_i = (X_{t_i}, Y_{t_i}, smZ_i, smU_i) the
sampled tuple, smmu_i = Law(smTheta_i), smZ_i, smU_i the conditional time-averages of Z, U on
cell i, DeltaW_i = W_{t_{i+1}} - W_{t_i}, DeltaNtilde_i(de) = Ntilde((t_i,t_{i+1}], de).
(The reliability proof's (5.3) has the same form along a candidate, plus Delta apM_i; a generic
definition taking a tuple and an M-increment is fine if, at the sampled tuple and M = 0, it gives
the line above.)
A faithful Lean definition: for each i < N and omega, the random variable
  -tau * f(t_i, smTheta_i(omega), Law(smTheta_i)) + smZ_i(omega) DeltaW_i(omega)
  + (compensated-Poisson integral over (t_i,t_{i+1}] x E of the F_{t_i}-measurable integrand
     smU_i)(omega).
Check: node time t_i (not s); law = law of the sampled tuple (on H); tau = T/N; the jump integral
is the compensated (Ntilde) one, as the L^2 stochastic integral of the simple predictable
integrand smU_i 1_{(t_i,t_{i+1}]} (for nu sigma-finite, not "N-integral minus tau int a dnu",
which need not exist); sign conventions (-f tau); no M term (auM = 0).
Comparison (verdict recorded 2026-10-19T03:51:20Z):
# Comparison: auxBwdStep (Dissertation/Aposteriori/DiscgapAux.lean:117-121)

Lean: for a backward coordinate c and a step j < N,
  auxBwdStep c j ω = τ · f̌_{c,j}(ω) − I_j(Ž_{c·,j}, Ǔ_{c,j})(ω),
with τ = T/N (`levyL2GridDriversEnl … .τ`), f̌_{c,j} = `(sampledCand h hτ).toTuple.evalF C T j c`
= C.f(t_j, Θ̌_j, Law Θ̌_j)_c (`evalF_sampledCand`: node time gridPt T N j, sampled tuple
(X_{t_j}, Y_{t_j}, Ž_j, Ǔ_j), its own law via `lawP2`), and I_j = `HGridDrivers.incr j` of the
grid drivers over `enlJoint`, applied to the integrand pair (row c of Ž_j, coordinate c of Ǔ_j).

Against my reading (ΔȲ_j = −f̌_j τ + Ž_j ΔW_j + ∫ Ǔ_j ΔÑ_j):
* node time, sampled tuple, its law ✓; τ = T/N ✓;
* the stochastic part: the increment step at node j is the continuous linear extension to
  square-integrable ℱ_{t_j}-measurable integrands of 1_B (z,u) ↦ 1_B (Σ_k z_k (W^k_{t_{j+1}} −
  W^k_{t_j}) + ∫_{(t_j,t_{j+1}]}∫ u dÑ), i.e. the L² stochastic integral of the simple predictable
  integrand over the cell (not "N-integral minus compensator") ✓; on row c of Ž it gives
  (Ž ΔW)_c and on coordinate c of Ǔ it gives ∫ Ǔ_c dÑ ✓;
* junk branch of `incr` (0 unless the integrand is MemLp and ℱ_{t_j}-measurable) is unreachable:
  `sampledCand.Z c j` is MemLp and strongly ℱ_{t_j}-measurable (fields of `sampledCand`) ✓;
* no M term (M̄ = 0) ✓;
* sign: the Lean step is τ f̌ − I_j(…) = −ΔȲ_j, the NEGATIVE of the paper's increment, and
  `auxSampled` subtracts it (Ȳ_k = Y_0 − Σ_{j<k} auxBwdStep), so Ȳ is exactly the paper's
  auxiliary backward state. Documented in the docstring ("entering the auxiliary backward state
  with a minus sign").
Verdict: faithful with representation choices (sign convention; coordinatewise encoding).
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) sign — auxBwdStep is τ f̌_j − I_j(Ž_j, Ǔ_j) = −(Ȳ_{j+1} − Ȳ_j); it
is used only in auxSampled, which subtracts it, so the auxiliary backward state is the paper's
(B:eq:auxcont); (2) coordinatewise encoding — one real step per backward coordinate c, the
integrand being the pair (row c of Ž_j, coordinate c of Ǔ_j) in ℝ^d ⊕₂ L²(ν), whose increment
(L² extension of the cell map) is (Ž_jΔW_j)_c + ∫ Ǔ_{j,c} dÑ_j; (3) the increment as an L²
representative (incr), whose junk branch is unreachable for the sampled integrand. All harmless.
Disagreements with the author's review (shown 2026-10-19T03:59:31Z): none
