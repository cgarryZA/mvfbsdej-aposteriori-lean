### B:prop:discerr: Dissertation.Aposteriori.discErr
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 8d349aa546e6b75a286f8f9f42f9cef3 (pl-fp-v1:2cddc3871a3194eb21bac554a8e0565821e94ad7a72eb2ef0bbdbc6ef196d85f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:01:12Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:37Z):
# Reading: def discErr (used by Prop 6.6)

Paper notion. The left side of Proposition 6.6, the discretisation error of the exact Euler
solution against the grid projection of the continuous solution:
  discErr = max_{0<=i<=N} (E|X_{t_i} - exX_i|^2 + E|Y_{t_i} - exY_i|^2)
          + sum_{i=0}^{N-1} tau (E|smZ_i - exZ_i|_F^2 + E||smU_i - exU_i||_{L^2(nu)}^2)
          + E|exM_N|^2,
which is (up to the max-of-sum vs sum-of-max factor 2) ||exTheta - smTheta||^2_{S_pi} with
smTheta = (smX, smY, smZ, smU, 0) (the M channel: max_i E|exM_i|^2 = E|exM_N|^2 by martingality).
A faithful Lean definition: exactly this quantity, for a continuous solution (X,Y,Z,U) and a
discrete tuple exTheta on the grid N, with t_i = i T/N, smZ_i, smU_i the conditional averages,
Frobenius norm for Z, L^2(nu) norm for U. Edge cases: expectations as Bochner integrals return 0
for non-integrable squared norms (a non-L^2 discrete tuple would get error 0 in that channel);
harmless only if every use is restricted to square-integrable tuples (S_pi) -- otherwise use
lintegral/ENNReal. The M term: E|M_N|^2 or max_i E|M_i|^2 (equal for admissible M);
sum-of-maxima vs max-of-sum: a representation choice changing constants by <= 2.
Comparison (verdict recorded 2026-10-19T03:57:13Z):
# Comparison: discErr (Dissertation/Aposteriori/Prop66.lean:54-68)

Lean (real-valued):
  max_{k ∈ Fin (N+1)} (Σ_a E(X_a(t_k) − Xπ_{a,k})² + Σ_c E(Y_c(t_k) − Yπ_{c,k})²)
  + Σ_{i ∈ Fin N} τ (E|Ž_i − Zπ_i|²_F + E‖Ǔ_i − Uπ_i‖²_{L²(ν;ℝᵐ)})
  + Σ_c E(Mπ_{c,N})²,
with t_k = gridPt T N k, τ = D'.τ, Ž_i = zCell ℱ…, Ǔ_i = uCell ℱ…, (Zπ_i, Uπ_i) = Θπ.zuAt i (the
integrand state reassembled from the coordinates).
Against my reading:
* max over 0 ≤ k ≤ N of the SUM of the X and Y terms — exactly the printed left side of Prop 6.6
  (not the sum of separate maxima) ✓; X_{t_N} = X_T since gridPt T N N = T ✓;
* integrand term with the conditional cell averages, Frobenius norm for Z, L²(ν; ℝᵐ) norm for U,
  weight τ, i < N ✓; Σ_a (·)² = Euclidean squared norm ✓;
* M term E|Mπ_N|² ✓.
Edge cases: Bochner integrals of squares give 0 for non-square-integrable integrands; Θπ's
components are MemLp by construction (HVecTuple), and in the only use (prop_discerr) the solution
in 𝒮 makes X(t_k), Y(t_k), Ž_i, Ǔ_i square integrable, so no junk value is reachable. τ is the
driver's step D'.τ, which equals T/N for the drivers it is used with (levyL2GridDriversEnl hτ N);
as a free-standing definition the consistency of D'.τ with (T, N) is supplied by the use.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:00:55Z): none
