### B:lem:freezing-error: Dissertation.Aposteriori.sampledTuple
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 6d66f52e4c52526ebd5c6829ff529d23 (pl-fp-v1:4b2db3fa8de026a971f720b5234163fe23dee2201b0aded76f0c50f58606ab29)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:26Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:44:28Z):
# Reading: def sampledTuple (used by Lemma B.1)

Paper notion. smTheta_i := (smX_i, smY_i, smZ_i, smU_i) = (X_{t_i}, Y_{t_i}, smZ_i, smU_i),
the H-valued sampled continuous tuple at node i (proof of Prop 6.6, Sec. 7.1), with law
smmu_i := Law(smTheta_i) in P_2(H), at which the node coefficients smb_i, smsigma_i, smh_i, smf_i
are evaluated.
A faithful Lean definition: for i (< N where Z, U are needed), the random point of
H = R^n x R^m x R^{mxd} x L^2(nu;R^m) with components X at time t_i = i T/N, Y at t_i, and the
conditional time-averages smZ_i, smU_i of Definition 6.2. Check: X and Y sampled at t_i (not
left limits, not at s), Z and U through the conditional averages (not Z_{t_i}, U_{t_i}), and the
law taken of the whole tuple (full-tuple law dependence), as a Borel measure on H.
Comparison (verdict recorded 2026-10-19T03:53:32Z):
# Comparison: sampledTuple (Dissertation/Aposteriori/FreezingDefect.lean:78-84)

Lean: sampledTuple … i ω = (stateVec X (t_i) ω, stateVec Y (t_i) ω, zCell … i ω, uCell … i ω)
: TupleH ν n m d = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ), t_i = gridPt T N i.
Against my reading (Θ̌_i = (X_{t_i}, Y_{t_i}, Ž_i, Ǔ_i) ∈ H, law on H):
* X and Y sampled at the node t_i (not left limits, not at s) ✓ (stateVec = the coordinate vector
  in EuclideanSpace);
* Z and U through the conditional cell averages Ž_i, Ǔ_i (zCell, uCell = cellAvg, compared in
  sampledIntegrand) — not Z_{t_i}, U_{t_i} ✓;
* a point of the full tuple space H, whose law (lawP2 P (sampledTuple … i)) is taken of the whole
  tuple as a Borel measure on H wherever it is used (freezeSq, evalB/evalS/evalF via
  nodeState_sampledCand) ✓.
Note: TupleH carries the max of the channel norms as its own norm, but the definition is only the
point; the norms used with it (Hilbert norm via toL2 in the growth weight, w2H) are the paper's.
`i` ranges over ℕ; for i ≥ N it is junk but never used (all uses have i < N).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:00:22Z): none
