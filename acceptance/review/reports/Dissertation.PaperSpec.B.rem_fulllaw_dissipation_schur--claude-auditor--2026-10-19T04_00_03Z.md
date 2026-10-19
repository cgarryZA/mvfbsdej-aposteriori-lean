### B:rem:fulllaw-dissipation: Dissertation.PaperSpec.B.rem_fulllaw_dissipation_schur
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba17858a97e501e3d43 (pl-fp-v1:8bff0eb1df53c84ffc1e20edbc63d9ff57438ead2a3c94aabdd3299c7e2939cf)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:03Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:19Z):
Reading for spec:Dissertation.PaperSpec.B.rem_fulllaw_dissipation_schur (Remark D.3: positivity
of the 4x4 dissipation matrix reduces to the Schur condition). Source appendices.tex:1131-1156.

Setting: real β1 > 0 (needed to invert the (Z,U) block), β2 >= 0 (standing Ass 2.5), ν(E) > 0
(finite: single mark / finite total mass), c_G >= 0 (c_G > 0 in the paper), λ_X, λ_Y, λ_Z, λ_U
real. M is the symmetric 4x4 matrix
  [ β2,            -λ_X√c_G/2,  0,        0         ]
  [ -λ_X√c_G/2,    β1 - λ_Y,    -λ_Z/2,   -λ_U ν/2  ]
  [ 0,             -λ_Z/2,      β1,       0         ]
  [ 0,             -λ_U ν/2,    0,        β1 ν      ]
Conclusion: M positive definite ⟺ β2[(β1 - λ_Y) - (λ_Z^2 + λ_U^2 ν(E))/(4β1)] > λ_X^2 c_G/4.
(Check: Schur complement on diag(β1, β1ν) gives the 2x2 matrix [[β2, -λ_X√c_G/2],
[-λ_X√c_G/2, (β1-λ_Y) - (λ_Z^2 + λ_U^2 ν)/(4β1)]]; with β2 >= 0 its positive definiteness is
exactly the determinant condition above.) "Reduces to" = equivalence (both directions); a
one-directional (sufficiency only) statement would be narrower than "reduces to". β2 >= 0 is
needed for the equivalence (with β2 < 0 the determinant condition does not give PD).
"Positivity" = positive definiteness (Matrix.PosDef, or x^T M x > 0 for x ≠ 0). Quantified over
all parameters in the setting (not only the reported values; the spectrum at the reported values
is a separate clause).
Comparison (verdict recorded 2026-10-19T03:55:23Z):
Comparison for spec:Dissertation.PaperSpec.B.rem_fulllaw_dissipation_schur (PaperSpec/B/AppD.lean:37-43).

Lean: ∀ β₁ β₂ νE cG λX λY λZ λU : ℝ, 0 < β₁ → 0 < β₂ → 0 < νE → 0 ≤ cG →
  (M.PosDef ↔ λX² cG/4 < β₂[(β₁ − λY) − (λZ² + λU² νE)/(4β₁)]),
M = fulllawDissipation … = the printed 4×4 matrix entry by entry (AppD.lean:31-35:
[β₂, −λX√cG/2, 0, 0; −λX√cG/2, β₁−λY, −λZ/2, −λUνE/2; 0, −λZ/2, β₁, 0; 0, −λUνE/2, 0, β₁νE]).
Against my reading:
- Matrix: exactly the printed one, channel order (X, Y, Z, U). ✔
- "Positivity" = Matrix.PosDef (symmetric with xᵀMx > 0 for x ≠ 0). ✔
- "Reduces to" as an equivalence, both directions. ✔ Inequality exactly as printed (strict). ✔
- Parameters: β₁ > 0 and ν(E) > 0 (needed for the (Z,U) Schur block), c_G ≥ 0 (√c_G). ✔ All real
  λ's, not only the reported values (the spectrum is a separate clause). ✔
- β₂ > 0 instead of the standing β₂ ≥ 0 (my reading): the case β₂ = 0 is lost, but there both sides
  are false (M₁₁ = 0, so M is not PD; and λX²cG/4 < 0 is impossible), so the equivalence carries no
  content there; and the remark's reduction is the analogue of Remark D.2's "both diagonal entries
  being positive". Negative β₂ lies outside Ass 2.5. Harmless.
- Witness: β₁ = β₂ = νE = 1, cG = 1 (Table 6). Not vacuous.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choice: the hypothesis 0 < β₂ in place of the standing 0 ≤ β₂. The only case lost is
β₂ = 0, where both sides of the equivalence are false (the (1,1) entry of M vanishes, so M is not
positive definite, and λ_X² c_G / 4 < 0 is impossible), so no instance of the printed claim with
content is excluded; the remark's Schur reduction, like Remark D.2's determinant condition, is read
with positive diagonal entries.
Disagreements with the author's review (shown 2026-10-19T03:58:24Z): Minor: the author calls it faithful "with the positivity hypotheses made explicit"; I agree on
substance and record β₂ > 0 (versus the standing β₂ ≥ 0) as a representation choice: the lost case
β₂ = 0 has both sides of the equivalence false (M₁₁ = 0; λ_X² c_G/4 < 0 impossible), so nothing with
content is excluded.
