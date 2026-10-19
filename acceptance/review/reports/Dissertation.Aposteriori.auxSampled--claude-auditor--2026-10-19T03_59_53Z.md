### B:lem:freezing-error: Dissertation.Aposteriori.auxSampled
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash bf3a508bf0f6f27403a3cbb49965084e (pl-fp-v1:aa3fa22d8bad9503be1caaf9d433559842d076912860a12dfaebea9fecb6f5fc)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:59:53Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:44:28Z):
# Reading: def auxSampled (used by Lemma B.1)

Paper notion. The auxiliary tuple auTheta of (6.6) (B:eq:auxcont) built from the sampled
continuous tuple:
  auZ := smZ, auU := smU, auM := 0, auX_0 := smX_0 = X_0, auY_0 := smY_0 = Y_0,
  auX_k := X_0 + sum_{i<k} (smb_i tau + smsigma_i DeltaW_i + int smh_i DeltaNtilde_i),
  auY_k := Y_0 + sum_{i<k} (-smf_i tau + smZ_i DeltaW_i + int smU_i DeltaNtilde_i),
for k = 0..N, coefficients at the nodes along the sampled tuple and its law (no feedback).
A faithful Lean definition: a discrete tuple (indexed i <= N for X, Y, M; i < N for Z, U) with
exactly these components; its X and Y channels are the partial sums of auxFwdStep / auxBwdStep
started from X_{t_0} and Y_{t_0}; Z, U channels equal to the sampled conditional averages; M = 0.
Check: initial values are the continuous solution at time 0 (not xi_0 replaced by something
else; X_0 = xi_0 anyway), Y-start at Y_0 (not at the terminal value: the auxiliary is run
FORWARD in both components), the summation range (k steps for index k), and that the Z/U index
range and junk values beyond N-1 cannot matter for the quantities used (discgap uses only X,Y).
Comparison (verdict recorded 2026-10-19T03:52:01Z):
# Comparison: auxSampled (Dissertation/Aposteriori/DiscgapAux.lean:159-190)

Lean: a bare candidate (element of 𝒮_π: `HVecCand` over the grid drivers of `enlJoint` with
τ = T/N) with
  X̄_{a,k} = X̌_{a,0} + Σ_{j<k} auxFwdStep a j,   (cum F k = Σ_{j<k} F j)
  Ȳ_{c,k} = Y̌_{c,0} − Σ_{j<k} auxBwdStep c j,
  Z̄ = Ž (the coordinatewise pairs (row c of Ž_i, coordinate c of Ǔ_i) of sampledCand),
  M̄ = 0,
k ∈ Fin (N+1), i ∈ Fin N. Its parameters: the solution h (𝒮 over enlJoint), hτ, JointBorel hJ
and the node Lipschitz bounds hL — the last two used only in the proof fields (MemLp and
measurability), so the data do not depend on them.

Against my reading:
* X̄_0 = X̌_0 = X_{t_0} = X_0 and Ȳ_0 = Y̌_0 = Y_0 (`auxSampled_X_zero`, `auxSampled_Y_zero`) ✓ —
  initial values of the continuous solution, run FORWARD in both components ✓;
* X̄_k = X_0 + Σ_{j<k}(b̌_j τ + σ̌_jΔW_j + ∫ ȟ_j ΔÑ_j) ✓ (auxFwdStep, compared separately);
* Ȳ_k = Y_0 − Σ_{j<k}(f̌_j τ − Ž_jΔW_j − ∫ Ǔ_j ΔÑ_j) = Y_0 + Σ_{j<k}(−f̌_j τ + Ž_jΔW_j + ∫Ǔ_jΔÑ_j) ✓;
* Z̄ = Ž, Ū = Ǔ (same coordinatewise integrand field as sampledCand) ✓; M̄ = 0, admissible
  trivially ✓;
* index ranges: X, Y on 0..N, Z on 0..N−1 — no junk index ✓.
Membership in 𝒮_π (MemLp, adaptedness to the node σ-algebras enlJoint(t_k)) is certified from
hJ, hL; the paper takes it for granted.
Verdict: faithful with representation choices (coordinates; bare-candidate packaging with proof
parameters that do not affect the data; the backward step stored with the opposite sign and
subtracted).
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) coordinatewise encoding of the states and of (Z̄, Ū) as the
per-coordinate pair (row of Ž_i, coordinate of Ǔ_i) ∈ ℝ^d ⊕₂ L²(ν); (2) the tuple is packaged as
an element of 𝒮_π (HVecCand) whose membership proofs use (2.3) and the node Lipschitz bounds —
proof arguments that do not change the data (X̄, Ȳ, Z̄, M̄); (3) the backward state is
Y̌_0 − Σ_{j<k} auxBwdStep, auxBwdStep being the negative of the paper's increment, which gives
exactly Ȳ_k of (B:eq:auxcont). Harmless.
Disagreements with the author's review (shown 2026-10-19T03:59:47Z): none
