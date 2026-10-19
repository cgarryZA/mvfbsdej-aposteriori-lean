### B:app:wp: Dissertation.PaperSpec.B.app_wp_scalar_map
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1a02f4417108ce698 (pl-fp-v1:0d2d7d5d7a04ed95274778bea1ba12d070db7bfae0ccd3febc9ceef1b33fbb9d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:19Z):
Reading for spec:Dissertation.PaperSpec.B.app_wp_scalar_map (App A.3(ii): exact monotonicity
threshold and invariant interval of the scalar Riccati map). Source appendices.tex:450-460.

Setting: β1, β2 >= 0, τ > 0, singular value σ = σ_k >= 0 (σ_k <= ||G||), the map
F(x) = (x + β2 τ σ)/(1 + β1 τ σ x) on [0, ∞); K_P = max{||G||, √(β2/β1)} when β1 > 0,
(1 + β2 T)||G|| when β1 = 0.
Printed claims:
 (a) "The scalar iteration x ↦ F(x) is increasing on [0,∞) precisely when β1 β2 τ^2 σ^2 <= 1":
     F' = (1 - β1β2τ^2σ^2)/(1 + β1τσx)^2, so F is monotone (non-decreasing) on [0,∞) iff
     β1β2τ^2σ^2 <= 1. "Increasing" must be read as non-decreasing (MonotoneOn): at equality F is
     constant, so a StrictMonoOn reading with "<= 1" would be false at the equality case; an iff
     with StrictMonoOn would need "< 1" (or σβ1 = 0 handled). Both directions of the iff.
 (b) "Under that condition it also leaves [0, K_P] invariant, the map lying below the identity
     above its fixed point √(β2/β1) <= K_P": F([0, K_P]) ⊆ [0, K_P]. This sentence refers to
     the fixed point √(β2/β1), so it concerns β1 > 0 (for β1 = 0, F(x) = x + β2τσ moves points
     up and [0, K_P] is not invariant when β2 σ > 0; the β1 = 0 bound comes from iterating N
     times instead). A faithful statement: for β1 > 0, any K >= √(β2/β1) (in particular
     K = K_P = max{||G||, √(β2/β1)}), under β1β2τ^2σ^2 <= 1: ∀ x ∈ [0, K], F x ∈ [0, K]; plus
     possibly "F x <= x for x >= √(β2/β1)". A statement claiming invariance also for β1 = 0
     would be false; one restricted to β1 > 0 is the faithful reading of the printed sentence.
Quantifiers: for all parameters with the stated sign conditions; K_P as defined (or any upper
bound K >= √(β2/β1), broader).
Comparison (verdict recorded 2026-10-19T03:51:57Z):
Comparison for spec:Dissertation.PaperSpec.B.app_wp_scalar_map (PaperSpec/B/AppARiccati.lean:39-45).

Lean: ∀ β₁ β₂ σ τ, 0 ≤ β₁ → 0 ≤ β₂ → 0 ≤ σ → 0 < τ →
  (MonotoneOn F [0,∞) ↔ β₁β₂τ²σ² ≤ 1) ∧
  ∀ K ≥ 0, β₁β₂τ²σ² ≤ 1 → β₂ ≤ β₁K² → MapsTo F [0,K] [0,K],
  F(x) = (x + β₂τσ)/(1 + β₁τσx).
Against my reading:
- (a) "increasing precisely when β₁β₂τ²σ² ≤ 1" as MonotoneOn (non-decreasing) — the reading under
  which the printed "≤ 1" is the exact threshold (F' = (1 − β₁β₂τ²σ²)/(1+β₁τσx)², F constant at
  equality); both directions of the iff. ✔
- (b) invariant interval: for every K ≥ 0 with β₂ ≤ β₁K² (i.e. K ≥ √(β₂/β₁), the fixed point, when
  β₁ > 0), under the monotonicity condition, F maps [0,K] into itself. The printed K_P =
  max{‖G‖, √(β₂/β₁)} (β₁ > 0) satisfies β₂ ≤ β₁K_P², so the printed claim is the instance K = K_P;
  the condition β₂ ≤ β₁K² correctly excludes the β₁ = 0, β₂ > 0 case in which [0,K] is not invariant
  (there the printed bound comes from N iterations, cf. app_wp_scalar_riccati) — the faithful reading
  of the printed sentence, which refers to the fixed point √(β₂/β₁). ✔ The broader K (any upper
  bound of the fixed point) is natural and contains the printed one.
- Sign conditions β₁, β₂, σ ≥ 0, τ > 0 as in the setting (σ = σ_k ≥ 0). ✔
- Witness app_wp_scalar_map_hypotheses (0 ≤ 1 ∧ 0 < 1/10). Not vacuous.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:23Z): none
