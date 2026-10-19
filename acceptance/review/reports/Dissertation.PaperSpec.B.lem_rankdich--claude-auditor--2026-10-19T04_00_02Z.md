### B:lem:rankdich: Dissertation.PaperSpec.B.lem_rankdich
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1d454fa7ae9fcb024 (pl-fp-v1:4d0026481a657429d9e4f2e75fcc3cdb958217742bd1e9e7caf0615079dce5cc)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:19Z):
Reading for spec:Dissertation.PaperSpec.B.lem_rankdich (Lemma A.1: both admissible coercivity
branches, including a positive floor). Source appendices.tex:201-206.

Setting: real constants α, β1, β2 >= 0 with α + β1 > 0 and β1 + β2 > 0.
Conclusion:
 (a) dichotomy: β1 > 0 (G*-branch) ∨ (β1 = 0 ∧ α > 0 ∧ β2 > 0) (G-branch);
 (b) positive floor in each branch: in the first branch the floor β1 > 0; in the second
     min(α, β2) > 0.
A faithful statement: ∀ α β1 β2 : R, 0 <= α → 0 <= β1 → 0 <= β2 → 0 < α + β1 → 0 < β1 + β2 →
  (0 < β1) ∨ (β1 = 0 ∧ 0 < α ∧ 0 < β2 ∧ 0 < min α β2)  (the floor statement may be separate
  conjuncts: (0 < β1 → floor β1 > 0) and (β1 = 0 → 0 < min α β2)).
The "Case A/Case B" labels refer to rank cases in the surrounding proof but the lemma itself is
about the constants only. The branch disjunction must be stated with β1 = 0 in the second branch
(not merely ¬(β1 > 0) without nonnegativity) — equivalent given β1 >= 0.
Comparison (verdict recorded 2026-10-19T03:50:30Z):
Comparison for spec:Dissertation.PaperSpec.B.lem_rankdich (PaperSpec/B/Sec3Projection.lean:89-94).

Lean: ∀ α β₁ β₂ : ℝ, 0 ≤ α → 0 ≤ β₁ → 0 ≤ β₂ → 0 < α + β₁ → 0 < β₁ + β₂ →
  (0 < β₁ ∨ (β₁ = 0 ∧ 0 < α ∧ 0 < β₂ ∧ 0 < min α β₂)) ∧ 0 < max β₁ (min α β₂).
Against my reading:
- Hypotheses: nonnegativity of the three constants, α + β₁ > 0, β₁ + β₂ > 0 — exactly the lemma's. ✔
- Dichotomy with β₁ = 0 in the second branch, α > 0, β₂ > 0. ✔
- Floors: β₁ > 0 in the G*-branch (first disjunct), min(α, β₂) > 0 in the G-branch. ✔
- Extra conjunct 0 < max β₁ (min α β₂): positivity of the square-case floor μ⋆ defined right after the
  lemma (appendices.tex:208-216) — a direct consequence, within the lemma's "a strictly positive
  coercivity floor is available". ✔
- Witness α = β₁ = β₂ = 1. Not vacuous.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:23Z): none
