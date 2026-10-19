### B:ssec:lqinv: Dissertation.WellPosedness.Stability.esq
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 6cf496fa6f75fac11490c95295dbf617 (pl-fp-v1:4580dca10d2516153ccfbc75bbe7c41b18eee2b8f71e8bd03805b78dcb3f52bd)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:00Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:17Z):
Reading for def:Dissertation.WellPosedness.Stability.esq (claim B:ssec:lqinv).

Paper notion: the name indicates the expected squared norm E|V|^2 of a random variable V
(R^j-, matrix- (Frobenius) or L^2(ν)-valued), the building block of every norm in the paper
(S^2: sup_t E|X_t|^2; discrete: max_i E|X_i|^2; ||Θ||_{S_π}^2, D_π, E_π).
A faithful Lean definition: esq V = ∫ ||V ω||^2 dP (or the lintegral of ||V||^2 as an
extended real). The norm on the value space must be the paper's: Euclidean on R^j, Frobenius on
matrices, L^2(ν) norm on L^2(ν; R^m), and on a product tuple the ℓ^2-sum of squares (not the
sup norm Lean puts on product types). Edge case: with a Bochner integral, a non-square-integrable
V gets esq V = 0 (junk), so any use of esq as a finiteness/integrability condition
("sup_t esq(X_t) < ∞") would be vacuous; such uses must be accompanied by a separate
integrability (Memℒp 2) requirement. With a lintegral the value is +∞ there, matching the
paper. The probability measure must be the basis's P.
Comparison (verdict recorded 2026-10-19T03:43:26Z):
Comparison for def:Dissertation.WellPosedness.Stability.esq (WellPosedness/Stability/PairDiff.lean:58-60).

Lean: esq x := Σ_i (‖x_i‖₊ : ℝ≥0∞)^2 for x : ι → ℝ, ι finite.
My locked reading guessed that the name meant the *expected* squared norm E|V|²; the definition is
instead the pointwise squared Euclidean norm |x|² = Σ x_i² of a coordinate vector, valued in ℝ≥0∞,
and the expectation is taken by its users (e.g. PaperSolution.X_sup = ∫⁻ ω, ⨆_{t∈[0,T]}
esq(X_t(ω)) dP < ⊤, i.e. E sup_t |X_t|² < ∞). Judged against the paper notion it actually stands
for — the Euclidean |x|² of R^n / R^m, the integrand of every second moment in the paper:
- Σ_i x_i² is the Euclidean squared norm (the paper's |·|) — not Lean's sup norm. ✔
- ℝ≥0∞-valued: its lintegral is +∞ exactly when the variable is not square integrable, so finiteness
  conditions built from it ("∫⁻ … < ⊤") are genuine — the junk issue my reading raised does not
  arise. ✔
- Edge cases: none (finite sum of finite values; ‖x_i‖₊² = x_i²).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:21Z): The author's review entry (definitions.md:191) has no text, so there is nothing to compare. For the
record: the name suggests an expectation, but esq is the pointwise squared Euclidean norm Σ x_i² in
ℝ≥0∞, and its users take the lintegral (so non-square-integrable variables give +∞, not a junk 0).
No disagreement on the verdict.
