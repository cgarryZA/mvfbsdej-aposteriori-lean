### B:lem:freezing-error: Dissertation.Aposteriori.sampledIntegrand
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 66699bd5f64469ac894fc1d3186076a0 (pl-fp-v1:545cd9f8acd4e5d105c88d5cadeec01f9c91e8c7c6c2c98e51a15df186673c28)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:22Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:44:28Z):
# Reading: def sampledIntegrand (used by Lemma B.1)

Paper notion. Definition 6.2 (B:def:Reg): the grid projections of the integrands,
  smZ_i := tau^{-1} E[ int_{t_i}^{t_{i+1}} Z_s ds | F_{t_i} ],
  smU_i := tau^{-1} E[ int_{t_i}^{t_{i+1}} U_s ds | F_{t_i} ],
conditional time-averages over cell i, the L^2-optimal F_{t_i}-measurable approximations of Z, U
on the cell (Bochner conditional expectation; for U the integral is L^2(nu;R^m)-valued).
A faithful Lean definition: for a (predictable, square-integrable) integrand V taking values in
a Hilbert space (R^{mxd} or L^2(nu;R^m)) and a cell index i < N: the F_{t_i}-conditional
expectation of the Bochner time integral of V over [t_i, t_{i+1}], divided by tau = T/N.
Edge cases: Lean's condexp of a non-integrable function is 0 and the Bochner time integral of a
non-integrable path is 0; for V in H^2 the time integral is integrable for a.e. omega and
square-integrable, so these junk values only occur on null sets / for out-of-class V, which is
harmless provided the propositions only apply it to square-integrable integrands. A pathwise
Bochner integral of an L^2(nu)-valued U (as opposed to an integral in L^2(dt x dP x nu)) is the
same object for predictable U in H^2. Applying it fibrewise in e (conditional expectation of the
real-valued map e -> int U_s(e) ds for each e) would differ only up to nu-null sets after
identification; acceptable if it yields the same L^2(nu)-element a.s.
Comparison (verdict recorded 2026-10-19T03:53:18Z):
# Comparison: sampledIntegrand (Dissertation/Aposteriori/SampledCand.lean:51-56)

Lean: for a backward coordinate c and cell i,
  sampledIntegrand … c i ω = integrandCoordEquiv (Ž_i(ω), Ǔ_i(ω)) c = (row c of Ž_i(ω),
  coordinate c of Ǔ_i(ω)) ∈ ℝ^d ⊕₂ L²(ν),
with Ž_i = zCell = cellAvg ℱ P (zMat Z) t_i t_{i+1}, Ǔ_i = uCell = cellAvg ℱ P (uFib ν U) t_i t_{i+1},
and cellAvg ℱ P V a b = (b − a)⁻¹ • P[ω ↦ ∫_{s ∈ [a,b]} V ω s ds | ℱ a].
Against my reading (Ž_i = τ⁻¹ E[∫_{t_i}^{t_{i+1}} Z_s ds | F_{t_i}], Ǔ_i likewise, L²(ν)-valued):
* factor (t_{i+1} − t_i)⁻¹ = (T/N)⁻¹ = τ⁻¹ ✓; conditional expectation on ℱ_{t_i} of the standing
  filtration (enlJoint where used) ✓; Bochner pathwise time integral over the cell (closed
  interval; null difference) ✓;
* Z channel: zMat Z (ω, s) ∈ EuclideanSpace ℝ (Fin m × Fin d) (Frobenius) ✓;
* U channel: uFib ν U (ω, s) ∈ L²(ν; ℝᵐ), the class of e ↦ U_s(ω, e) — the Bochner integral is
  L²(ν)-valued and the conditional expectation is the Bochner one, as printed ✓;
* the Lean object is a coordinate projection of the pair (Ž_i, Ǔ_i): row c of Ž_i (rowsEquiv)
  and coordinate c of Ǔ_i (lpCoord), through the isometry integrandCoordEquiv; (Ž_i, Ǔ_i) is
  recovered from the family over c, with the same norms.
Junk values: condExp of a non-integrable function is 0, the Bochner time integral of a
non-integrable path is 0, uFib is 0 on a non-L² fibre. For a solution in 𝒮 (the only use:
sampledCand requires `SolutionSEnl`), Z and U are jointly measurable with finite energy, so a.e.
path is integrable on the cell and the time integral is square integrable (memLp_cellAvg); the
junk branches are confined to null sets and do not change the a.s. class.
Verdict: faithful with representation choices (coordinate projection of (Ž_i, Ǔ_i); closed cell).
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the definition returns, for a backward coordinate c, the pair
(row c of Ž_i, coordinate c of Ǔ_i) ∈ ℝ^d ⊕₂ L²(ν) — the image of (Ž_i, Ǔ_i) under the isometry
integrandCoordEquiv — rather than (Ž_i, Ǔ_i) itself; the latter is zCell/uCell = cellAvg, which is
exactly τ⁻¹ E[∫_{t_i}^{t_{i+1}} V ds | F_{t_i}] (Bochner, L²(ν)-valued for U); (2) closed cell
[t_i, t_{i+1}] (null difference); (3) Mathlib junk values (condExp/Bochner integral 0 for
non-integrable inputs) are confined to null sets for the solutions in 𝒮 it is applied to.
Harmless.
Disagreements with the author's review (shown 2026-10-19T04:00:11Z): none
