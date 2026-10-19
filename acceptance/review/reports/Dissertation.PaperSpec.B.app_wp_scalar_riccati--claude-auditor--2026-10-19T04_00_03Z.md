### B:app:wp: Dissertation.PaperSpec.B.app_wp_scalar_riccati
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba10a4f4896ece68b28 (pl-fp-v1:b07d87b8ea9eb3a557723e6880911980c5c1bbbc9a9fb28ba06d9b17a1255b37)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:03Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:20Z):
Reading for spec:Dissertation.PaperSpec.B.app_wp_scalar_riccati (App A.3(ii): the scalar
recurrence in each singular direction is nonnegative, vanishes on zero singular values, and has
the printed mesh-uniform bound). Source appendices.tex:420-460.

Setting: β1, β2 >= 0; grid τ = T/N (T > 0, N >= 1) — or any τ > 0 with Nτ = T; singular value
σ_k >= 0 with σ_k <= ||G||; recursion d_N = σ_k, d_i = (d_{i+1} + β2 τ σ_k)/(1 + β1 τ σ_k d_{i+1}),
i = N-1, ..., 0.
Conclusions:
 (a) d_i >= 0 for all i <= N (and the denominator >= 1);
 (b) σ_k = 0 ⟹ d_i = 0 for all i;
 (c) under the mesh condition τ ||G|| √(β1 β2) <= 1: sup_{0<=i<=N} d_i <= K_P with
     K_P = max{||G||, √(β2/β1)} if β1 > 0, K_P = (1 + β2 T) ||G|| if β1 = 0 — independent of τ, N
     (the "mesh-uniform bound": K_P depends only on ||G||, β1, β2, T).
Quantifiers: K_P fixed from (||G||, β1, β2, T) before N/τ; for all N (all grids satisfying the
mesh condition), all i. ||G|| can be an abstract g >= σ_k (broader, fine). Both β1 cases needed.
Edge: τ must be T/N (or Nτ = T) for the β1 = 0 bound (1 + β2 T) to be meaningful; with an
arbitrary τ and N unrelated the bound (1 + β2 T) would be false — the statement must tie τ to T.
Comparison (verdict recorded 2026-10-19T03:57:35Z):
Comparison for spec:Dissertation.PaperSpec.B.app_wp_scalar_riccati (PaperSpec/B/AppARiccati.lean:27-37).

Lean: ∀ β₁ β₂ σ ≥ 0, T > 0, ∀ N ≥ 1, ∀ r : Fin (N+1) → ℝ with r_N = σ and
r_i = (r_{i+1} + β₂(T/N)σ)/(1 + β₁(T/N)σ r_{i+1}):
  (∀ k, 0 ≤ r_k) ∧ (denominators ≥ 1) ∧ (σ = 0 → r ≡ 0) ∧
  ((T/N)σ√(β₁β₂) ≤ 1 → ∀ k, r_k ≤ if β₁ > 0 then max{σ, √(β₂/β₁)} else (1 + β₂T)σ).
Against my reading:
- The recursion, terminal value σ_k, grid τ = T/N tied to T (so the β₁ = 0 bound (1+β₂T) is
  meaningful). ✔
- (a) nonnegativity (and denominator ≥ 1, the "inverted block exists unconditionally"). ✔
- (b) vanishing on zero singular values. ✔
- (c) mesh-uniform bound, both β₁ cases, the bound independent of N and τ. The Lean states it per
  singular direction, with σ = σ_k in place of ‖G‖ both in the mesh condition and in the bound: the
  hypothesis τσ√(β₁β₂) ≤ 1 is weaker than the printed τ‖G‖√(β₁β₂) ≤ 1 and the bound
  max{σ, √(β₂/β₁)} (resp. (1+β₂T)σ) is at most the printed K_P = max{‖G‖, √(β₂/β₁)}
  (resp. (1+β₂T)‖G‖), since σ_k ≤ ‖G‖. So the proposition is stronger than printed and gives the
  printed bound by instantiation: for each singular value σ_k ≤ ‖G‖ the printed mesh condition
  implies the Lean's, and the Lean's bound is ≤ K_P; taking the sup over i, k gives sup_i ‖P_i‖ ≤ K_P.
- Witness app_wp_scalar_riccati_hypotheses: a solution of the recursion exists (β's = σ = 1). Not
  vacuous.
Verdict: broader (instantiation above).
Witness: —
Verdict: broader — The proposition is the per-direction form with σ in place of ‖G‖: hypothesis τσ√(β₁β₂) ≤ 1 (weaker
than the printed τ‖G‖√(β₁β₂) ≤ 1) and bound max{σ, √(β₂/β₁)} for β₁ > 0, (1+β₂T)σ for β₁ = 0
(sharper than K_P). Instantiation giving the printed claim: for G with singular values
σ_k ≤ ‖G‖, apply it with σ = σ_k and τ = T/N; the printed mesh condition τ‖G‖√(β₁β₂) ≤ 1 implies
τσ_k√(β₁β₂) ≤ 1, and max{σ_k, √(β₂/β₁)} ≤ max{‖G‖, √(β₂/β₁)} = K_P, (1+β₂T)σ_k ≤ (1+β₂T)‖G‖ = K_P;
so sup_{i,k} d_i^{(k)} ≤ K_P, uniformly in τ and N.
Disagreements with the author's review (shown 2026-10-19T03:58:24Z): Minor (label): the author calls it faithful while describing it, correctly, as the per-direction
statement with σ in place of ‖G‖ (weaker mesh condition, sharper bound); I record it as broader
with that instantiation (σ = σ_k ≤ ‖G‖ gives the printed K_P bound). No disagreement on substance.
