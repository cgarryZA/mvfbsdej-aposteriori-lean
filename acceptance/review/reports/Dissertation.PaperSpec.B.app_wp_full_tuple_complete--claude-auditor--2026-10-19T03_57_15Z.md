### B:app:wp: Dissertation.PaperSpec.B.app_wp_full_tuple_complete
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba101fd0151c65ab667 (pl-fp-v1:e6a0252e1fb96db375564ef96ba24a203d7ee7b246b297984a16e17a2b1833a2)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:57:15Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
Reading of spec:Dissertation.PaperSpec.B.app_wp_full_tuple_complete
Clause: "Appendix A.3: completeness of the full candidate space in the squared stability distance,
including the admissible orthogonal martingale".
Paper (appendices.tex 595-598): "The admissibility constraints on M — conditional mean zero and the
two conditional orthogonalities — are kernels of continuous linear maps on the finite product of L2
spaces, hence closed, so S_pi is complete". S_pi = S2(pi;R^n) x S2(pi;R^m) x H2_W(pi) x H2_N(pi) x
M2(pi;R^m), with norm ||Theta||^2 = max_i E|X_i|^2 + max_i E|Y_i|^2 + sum_i tau E|Z_i|_F^2 +
sum_i tau E||U_i||^2 + E|M_N|^2 (= max_i E|M_i|^2 for admissible M); components F_{t_i}-adapted,
M_0 = 0 and M admissible (Def 3.3: E_i[Delta M_i] = 0, E_i[Delta M_i Delta W_i^T] = 0,
E_i[Delta M_i (∫ a dÑ_i)^T] = 0 for all square-integrable F_{t_i}-measurable a).

A faithful formal statement must contain:
- Setting: the discrete grid (N, tau = T/N), the standing basis (W, Ñ increments, filtration at the
  nodes), dimensions; the five-component tuple space with adaptedness, square-integrability and
  M admissible with M_0 = 0.
- Conclusion: every sequence (Theta^k) of such tuples that is Cauchy for the stability distance
  d(Theta, Theta') = ||Theta - Theta'||_{S_pi} (equivalently for its square) has a limit Theta in the
  same space (adapted, square-integrable, M admissible, M_0 = 0) with ||Theta^k - Theta||_{S_pi} -> 0.
  (Or: the space with this metric is a complete metric space.) Elements up to a.s. equality.
- Must include the M component with admissibility preserved in the limit (the clause stresses
  it); a completeness statement for the first four components only, or one where admissibility
  is not part of the space, would be narrower.
- The admissibility conditions must be the genuine conditional ones (for all test integrands a),
  not a vacuous or trivial constraint.
Comparison (verdict recorded 2026-10-19T03:48:47Z):
Comparison: spec:Dissertation.PaperSpec.B.app_wp_full_tuple_complete (PaperSpec/B/AppA.lean:131-139)

Lean: for every probability space, real Hilbert space H, N, n, m, grid drivers D : HGridDrivers P N H
(monotone node σ-algebras ℱ_i, τ > 0, and at each step an L² increment map I_i on the
square-integrable ℱ_i-measurable H-valued integrands with ‖I_i U‖² = τ‖U‖², values ℱ_{i+1}-
measurable and orthogonal to L²(ℱ_i)), and every sequence f of candidates HVecCand D n m that is
Cauchy for Dπ (∀ε>0 ∃K ∀ i,j ≥ K, Dπ(f i, f j) < ε), there is Θ : HVecCand D n m with
Dπ(f k, Θ) → 0.
- HVecCand (Aposteriori/HVecBare.lean:80): X ∈ ℝⁿ, Y ∈ ℝᵐ at the nodes, Z_c ∈ H at the steps (row c
  of the integrand), M ∈ ℝᵐ; all L² and adapted (Z_i ℱ_i-measurable); M₀ = 0 a.s.,
  E[ΔM_i | ℱ_i] = 0, and ⟨I_i U, ΔM_i^c⟩ = 0 for every L²(ℱ_i; H) integrand U. ✓ the space S_π,
  including the admissible orthogonal martingale (the clause's emphasis).
- Dπ(Θ, Θ') = max_k E|δX_k|² + max_k E|δY_k|² + Σ_i τ Σ_c E‖δZ_{c,i}‖² + E|δM_N|² — the squared
  S_π stability norm of the difference (at H = ℝᵈ ⊕₂ L²(ν), Σ_c ‖δZ_c‖² = |δZ|²_F + ‖δU‖²_{L²(ν)};
  E|M_N|² = max_i E|M_i|² for admissible M). ✓ Cauchy in the squared distance ⇔ Cauchy in the norm.
- Conclusion: a limit inside the space (adapted, L², admissible, M₀ = 0), modulo a.s. equality. ✓
- Admissibility: the Lean asks unconditional orthogonality ⟨I_i U, ΔM⟩ = 0 for all U ∈ L²(ℱ_i; H);
  at the Lévy step I_i(1_A U) = 1_A I_i(U) (the continuous extension of 1_B(z,u) ↦ 1_B(z·ΔW + ∫u dÑ)),
  so this is equivalent to the paper's conditional E_i[ΔM ΔWᵀ] = 0 and E_i[ΔM (∫ a dÑ_i)ᵀ] = 0
  (the paper's own Appendix A.1 argument, testing with 1_A a). ✓
- Generality: the drivers are abstract (any isometric increment steps), broader than the paper's
  Brownian–Poisson grid; the printed claim is the instance D = the Lévy grid drivers.
- Witness: a constant (hence Cauchy) sequence over a Lévy-type grid driver — the hypotheses can be
  met.
Verdict: broader.
Witness: —
Verdict: broader — The statement is over abstract grid drivers (node σ-algebras with an isometric L² increment step
I_i at each node, integrands in any real Hilbert space H). The printed claim is the instance
D = the Lévy grid drivers of the standing basis (levyL2GridDriversEnl: ℱ_i the enlarged filtration
at t_i = iT/N, τ = T/N, H = ℝᵈ ⊕₂ L²(ν), I_i(z, u) = z·ΔW_i + ∫ u ΔÑ_i), where HVecCand is S_π with
admissible M (the unconditional orthogonality to I_i(L²(ℱ_i;H)) is equivalent to the conditional
identities of Definition 3.3 since I_i(1_A U) = 1_A I_i U) and Dπ is the squared S_π norm.
Disagreements with the author's review (shown 2026-10-19T03:57:02Z): Two points, neither changing the conclusion that the statement covers the printed claim.
1. Label: the author says "faithful"; I record "broader". The statement quantifies over abstract
   grid drivers (any node σ-algebras with isometric L² increment steps, any Hilbert integrand
   space), of which the paper's Brownian–Poisson grid (the Lévy grid drivers, H = ℝᵈ ⊕₂ L²(ν),
   τ = T/N) is one instance.
2. "The candidate class carries the printed admissibility constraints" is exact only at the Lévy
   instance: HVecCand asks the unconditional orthogonality ⟨I_i U, ΔM_i⟩ = 0 for every
   L²(ℱ_i; H) integrand U, which is equivalent to the printed conditional identities
   E_i[ΔM ΔWᵀ] = 0, E_i[ΔM (∫ a dÑ_i)ᵀ] = 0 because the Lévy step satisfies I_i(1_A U) = 1_A I_i U
   for A ∈ ℱ_i; for a general abstract driver the class is defined by the unconditional condition.
   The review should record this equivalence.
