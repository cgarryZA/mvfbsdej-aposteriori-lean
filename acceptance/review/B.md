# Reviews of the statements of paper B (a-posteriori, `9d76681b`)

Each entry reads the manuscript passage and the proposition side by side. The marker records the
hash of the proposition reviewed; a change of the proposition reopens the entry.

## Remark D.3, the Schur reduction: `Dissertation.PaperSpec.B.rem_fulllaw_dissipation_schur`

Manuscript (`paper/appendices.tex`, Remark D.3 "Full-tuple 4×4 dissipation certificate"): with
the channel means ordered `v = (δX̄, δȲ, δZ̄, δŪ)` the dissipation matrix is

`M = [[β₂, −λ_X √c_G/2, 0, 0], [−λ_X √c_G/2, β₁ − λ_Y, −λ_Z/2, −λ_U ν(E)/2],
[0, −λ_Z/2, β₁, 0], [0, −λ_U ν(E)/2, 0, β₁ ν(E)]]`,

and "by a Schur complement on the diagonal `(Z, U)` block, positivity reduces to
`β₂[(β₁ − λ_Y) − (λ_Z² + λ_U² ν(E))/(4β₁)] > λ_X² c_G/4`".

Proposition: for all reals `β₁, β₂, ν(E), c_G, λ_X, λ_Y, λ_Z, λ_U` with `β₁ > 0`, `β₂ > 0`,
`ν(E) > 0`, `c_G ≥ 0`, the matrix `fulllawDissipation β₁ β₂ ν(E) c_G λ_X λ_Y λ_Z λ_U` is
positive definite (`Matrix.PosDef`) if and only if
`λ_X² c_G / 4 < β₂ ((β₁ − λ_Y) − (λ_Z² + λ_U² ν(E)) / (4 β₁))`.

Correspondence:

* `fulllawDissipation` is the printed matrix entry by entry, with `√c_G` the real square root.
* "positivity" is read as positive definiteness, the property the certificate needs (a strictly
  positive smallest eigenvalue); "reduces to" is read as an equivalence. The direction the
  monotonicity proof uses is "condition ⇒ positive definite"; the proposition has both.
* The hypotheses are not printed. `β₁ > 0` is needed for the division in the condition and for
  the Schur step; `β₂ > 0` and `ν(E) > 0` are the positivity of the diagonal entries `β₂` and
  `β₁ ν(E)` that the elimination of the `(Z, U)` block and of `X` uses (at `ν(E) = 0` the `U` row
  of the matrix vanishes, so `M` is singular although the condition can hold); `c_G ≥ 0` is
  `c_G = s_min(G)⁻²`. In the remark `β₁, β₂ > 0` are the monotonicity constants of Assumption 2.5
  and `ν(E) = 1`.

Witness: `Dissertation.Acceptance.B.rem_fulllaw_dissipation_schur_hypotheses`, the hypotheses at
the parameters of Table 6 (`β₁ = β₂ = ν(E) = c_G = 1`).

Verdict: faithful (the positivity hypotheses made explicit).

<!-- spec-review: Dissertation.PaperSpec.B.rem_fulllaw_dissipation_schur ed839d34f480cba17858a97e501e3d43 by=claude-author source=B:rem:fulllaw-dissipation@1f0a1502721e19a55ffa094d1de0a8c8480fe8c4ffc6c947ca029484bb5318ca -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.rem_fulllaw_dissipation_schur--claude-auditor--2026-10-19T04_00_03Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_fulllaw_dissipation_schur ed839d34f480cba17858a97e501e3d43 by=claude-auditor source=B:rem:fulllaw-dissipation@1f0a1502721e19a55ffa094d1de0a8c8480fe8c4ffc6c947ca029484bb5318ca -->

## Remark D.3, the smallest eigenvalue: `Dissertation.PaperSpec.B.rem_fulllaw_dissipation_min_corr`

Manuscript (`paper/appendices.tex:1158`, Remark D.3): "For the parameters in Table 6,
`β₁ = β₂ = ν(E) = c_G = 1` and `(λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06)`
(`\flLamVal`), the spectrum is `{1, 1, (38 − √17)/40, (38 + √17)/40}`. Thus
`λ_min(M) = (38 − √17)/40 ≈ 0.8469223594`, with certified two-decimal lower bound `0.84`"
(`\monoFullLawVal`); §8.1.2 (`body.tex:1313`): "at the couplings above its smallest eigenvalue
exceeds the lower bound `0.84`".

Proposition: `IsLeast (spectrum ℝ (fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06))
((38 − √17)/40)` and `0.84 < (38 − √17)/40`.

Correspondence: the eigenvalues of the real matrix are the elements of its spectrum in the
`ℝ`-algebra of `4 × 4` matrices (`spectrum ℝ`); `λ_min` is the least element. "Exceeds the lower
bound" is the strict inequality; the spectrum entry below carries the two-decimal reading and the
decimal value. No hypothesis.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.rem_fulllaw_dissipation_min_corr ed839d34f480cba16a4a92cb13eda63f by=claude-author source=B:rem:fulllaw-dissipation@1f0a1502721e19a55ffa094d1de0a8c8480fe8c4ffc6c947ca029484bb5318ca -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.rem_fulllaw_dissipation_min_corr--claude-auditor--2026-10-19T03_43_34Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_fulllaw_dissipation_min_corr ed839d34f480cba16a4a92cb13eda63f by=claude-auditor source=B:rem:fulllaw-dissipation@1f0a1502721e19a55ffa094d1de0a8c8480fe8c4ffc6c947ca029484bb5318ca -->

## Remark D.3, the spectrum: `Dissertation.PaperSpec.B.rem_fulllaw_dissipation_spectrum`

Manuscript: as above, "the spectrum is `{1, 1, (38 − √17)/40, (38 + √17)/40}`. Thus
`λ_min(M) = (38 − √17)/40 ≈ 0.8469223594`, with certified two-decimal lower bound `0.84`".

Proposition: the characteristic polynomial of `fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06`
is `(X − 1)² (X − (38 − √17)/40) (X − (38 + √17)/40)`; `|(38 − √17)/40 − 0.8469223594| < 5·10⁻¹¹`;
and `0.84 ≤ (38 − √17)/40 < 0.85`.

Correspondence:

* The printed spectrum lists `1` twice, so it is read with multiplicities: the eigenvalues with
  algebraic multiplicity are the roots of the characteristic polynomial (`Matrix.charpoly`), and
  the factorisation states exactly that multiset. (The matrix is symmetric, so algebraic and
  geometric multiplicities agree; the proposition does not need this.)
* "≈ 0.8469223594" is read as the value to the ten printed decimals: the error is below half a
  unit in the tenth decimal.
* "two-decimal lower bound `0.84`" is read as `0.84` being the value truncated to two decimals:
  `0.84 ≤ λ_min < 0.85`. The strict bound of §8.1.2 is in `rem_fulllaw_dissipation_min_corr`.
* "certified" names the status of the bound, not a further mathematical claim.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.rem_fulllaw_dissipation_spectrum ed839d34f480cba16a906c73e52561c7 by=claude-author source=B:rem:fulllaw-dissipation@1f0a1502721e19a55ffa094d1de0a8c8480fe8c4ffc6c947ca029484bb5318ca -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.rem_fulllaw_dissipation_spectrum--claude-auditor--2026-10-19T03_44_11Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_fulllaw_dissipation_spectrum ed839d34f480cba16a906c73e52561c7 by=claude-auditor source=B:rem:fulllaw-dissipation@1f0a1502721e19a55ffa094d1de0a8c8480fe8c4ffc6c947ca029484bb5318ca -->

## §8.1.1, the affine relation: `Dissertation.PaperSpec.B.sec8_riccati_affine`

Manuscript (`paper/body.tex:1198`, §8.1.1 "Exact discrete reference"): "The exact discrete
solution satisfies the affine relation `Yᵢ = Pᵢ Xᵢ + pᵢ`. Substituting the forward step
(`B:eq:dfwd`) into `Y_{i+1} = P_{i+1} X_{i+1} + p_{i+1}` and matching the backward step
(`B:eq:dbwd`) yields the backward matrix Riccati recursion `P_N = G`,
`Pᵢ = (I + β₁ τ P_{i+1} G*)⁻¹ (P_{i+1} + β₂ τ G)`."

Proposition: for every Lévy driver of dimension `d`, σ-finite `ν` on a countably generated mark
space, initial σ-algebra independent of the driver, grid `τ = T / N > 0`, coupling matrix
`G ∈ ℝ^{m×n}` and coefficients `ā, c̄, Ḡ, σ₀, h₀`, with `β₁, β₂ ≥ 0`, every sequence `Pᵢ`
satisfying the printed recursion and every exact discrete solution of `benchCoeffs` (`IsScheme`,
`Follows`) has, at every node `i`, a deterministic `pᵢ ∈ ℝᵐ` with `Yᵢ = Pᵢ Xᵢ + pᵢ` almost surely.

Correspondence:

* `G*` is the adjoint of `G`, the transpose `Gᵀ` for a real matrix. `(·)⁻¹` is the matrix inverse
  (`Matrix.inv`); the block `I + β₁ τ P_{i+1} Gᵀ` is invertible on this branch
  (`HLinearBase.isUnit_one_add_riccatiMat`), so the recursion is the printed one, and it has the
  unique solution `riccatiMat` (`HLinearBase.eq_riccatiMat_of_rec`).
* `β₁, β₂ ≥ 0` is the sign condition of the benchmark settings (Table `B:tab:certcard`, `β₁ > 0`);
  the proposition also covers `β₁ = 0`.
* "The exact discrete solution" is read as every exact discrete solution: the proposition does not
  assume uniqueness. The offset `pᵢ` is deterministic but not asserted to vanish; `pᵢ ≡ 0` for the
  centred benchmark is a separate clause.

Witness: `Dissertation.Acceptance.B.sec8_riccati_hypotheses` (an exact solution of the benchmark at
`n = m = d = 1`, `G = 1`, `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = 1`, `h₀ = 0`, `ν = δ₀`,
`T = 1`, and `riccatiMat`, which satisfies the recursion).

Verdict: broader (every coupling matrix and grid, every exact discrete solution, any σ-finite `ν`,
profile `h₀`, horizon, real `ā, c̄, Ḡ` and `β₁, β₂ ≥ 0`, including `β₁ = 0`), the printed relation
being its instance at the §8.1.1 benchmark: `G` of full rank, the parameters of Table
`B:tab:certcard`, `T = 1` and a single mark, on the paper's grids.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_riccati_affine ed839d34f480cba179fbf55227b7257c by=claude-author -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_riccati_affine--claude-auditor--2026-10-19T04_09_20Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_riccati_affine ed839d34f480cba179fbf55227b7257c by=claude-auditor -->

## §8.1.1, the zero offset: `Dissertation.PaperSpec.B.sec8_riccati_centred`

Manuscript (`paper/body.tex:1204`): "… the backward matrix Riccati recursion …, with `pᵢ ≡ 0` for
the centred benchmark of Table `B:tab:setup`." The table's initial datum is `X₀ ∼ N(0, 1)`; the
remaining reported parameters are `T = 1`, `σ₀ = h₀ = 0.5`, `ν(E) = 1`, `β₁ = β₂ ∈ {1, 2, 0.3}`,
`ā = c̄ = Ḡ = 0.2` (Table `B:tab:certcard`), each setting admissible through the determinant
condition `(β₂ + c̄) β₁ > ā² c_G / 4` of Remark D.2.

Proposition: in the standing setting, for `n, m ≥ 1`, `rank G = min(m, n)`, `β₁ > 0`, `β₂ ≥ 0`
(`β₂ > 0` if `n < m`), `Ḡ ≥ 0` and `ā² s_min(G)⁻² / 4 < (β₂ + c̄) β₁`, there is `τ₀ > 0` such
that on every grid `τ = T / N ≤ τ₀`, for every `Pᵢ` satisfying the recursion and every exact
discrete solution whose initial datum `ξ₀ ∈ L²(Ω, 𝒢₀; ℝⁿ)` has `𝔼ξ₀ = 0`,
`Yᵢ = Pᵢ Xᵢ` almost surely at every node and on every backward coordinate.

Correspondence:

* "Centred" is `𝔼X₀ = 0`, the property of `N(0, 1)` the table reports; no other parameter is
  restricted: the initial datum is random and `ā, c̄, Ḡ` are free subject to Remark D.2.
* The hypotheses on `G`, `β₁, β₂`, `Ḡ` and the determinant condition (with `c_G = s_min(G)⁻²`,
  as in Remark D.2) are those under which the paper asserts Assumption 2.5 for the benchmark;
  the mesh `τ ≤ τ₀` is the regime of Theorem 3.8, in which "the exact discrete solution" exists
  and is unique. `τ₀` is not computed; it is `apostMesh` of the well-posedness theorem.
* "`pᵢ ≡ 0`" is the affine relation with no offset. Zero means and zero offset are derived, not
  assumed: the means solve the deterministic mean system (`integral_X_succ_of_benchCoeffs`, …),
  the shift by the means is again an exact solution with the same initial datum
  (`isScheme_shiftMean`, `follows_shiftMean`), and uniqueness forces the means to vanish.

Witness: `Dissertation.Acceptance.B.sec8_riccati_centred_hypotheses`, at the reported parameters
`n = m = d = 1`, `G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2`, `ν = δ₀`, `T = 1`,
with `ξ ∼ N(0, 1)` independent of the driver and `𝒢₀ = σ(ξ)` (`LevyDriver.exists_gaussianInitial`):
the coefficient conditions hold, and for every `τ₀ > 0` some grid with `τ ≤ τ₀` carries an exact
solution started at `ξ` and a solution of the recursion. The rank regimes `m ≠ n` are covered by
the proposition but not by the witness.

Verdict: broader (every benchmark in the admissible range of Remark D.2, any σ-finite `ν`, profile
`h₀`, horizon and centred square-integrable datum), in the mesh regime of Theorem 3.8; the printed
claim is its instance at the centred benchmark of Table `B:tab:setup`.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_riccati_centred ed839d34f480cba1f5fe3104cbf0e5f0 by=claude-author source=B:sec8:riccati-ref@d9d074c9ee15e8bbca95786914ee2af85dd28acc34e44bb8a13ea0fc87551702 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_riccati_centred--claude-auditor--2026-10-19T04_09_20Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_riccati_centred ed839d34f480cba1f5fe3104cbf0e5f0 by=claude-auditor source=B:sec8:riccati-ref@d9d074c9ee15e8bbca95786914ee2af85dd28acc34e44bb8a13ea0fc87551702 -->

## §8.1.1, the feedback systems: `Dissertation.PaperSpec.B.sec8_riccati_feedback`

Manuscript: "The integrands solve the implicit feedback `Zᵢ = P_{i+1} σᵢ`, `σᵢ = σ₀ − β₁ G* Zᵢ`,
`Uᵢ = P_{i+1} hᵢ`, `hᵢ = h₀ − β₁ G* Uᵢ`. Substituting these relations gives
`(I + β₁ P_{i+1} G*) Zᵢ = P_{i+1} σ₀`, `(I + β₁ P_{i+1} G*) Uᵢ = P_{i+1} h₀`."

Proposition: under the hypotheses of `sec8_riccati_affine`, at every step `i`, almost surely,
`(I + β₁ P_{i+1} Gᵀ) Zᵢ = P_{i+1} σ₀` as `m × d` matrices, and
`(I + β₁ P_{i+1} Gᵀ) Uᵢ(e) = P_{i+1} h₀(e)` for `ν`-almost every mark `e`.

Correspondence:

* `Zᵢ` is the matrix whose row `c` is the Brownian component of the integrand of the backward
  coordinate `c`, `σ₀ ∈ ℝ^{n×d}` the matrix `(a, j) ↦ σ₀(a, j)`; `Uᵢ(e) ∈ ℝᵐ` has coordinate `c`
  the jump component of that integrand at `e`, and `h₀(e) ∈ ℝⁿ`. The jump system holds in
  `L²(ν; ℝᵐ)`, i.e. mark by mark `ν`-almost everywhere.
* The implicit feedback of the first display is `HVecTuple.zuAt_ae_eq_of_benchCoeffs`
  (`(Zᵢ, Uᵢ) = P_{i+1} (σ₀ − β₁ Gᵀ Zᵢ, h₀ − β₁ Gᵀ Uᵢ)`), derived from the affine relation and the
  uniqueness of the one-step decomposition (`HBackwardData.Zv_eq_of_Y_succ`); the proposition is
  the printed substituted form. Neither the feedback identities nor invertibility is assumed.
* No `τ` enters, as printed.

Witness: `sec8_riccati_hypotheses` (with `σ₀ ≠ 0`, so the Brownian system is not trivial).

Verdict: broader in the parameters of `sec8_riccati_affine`, the printed systems being their
instance at the §8.1.1 benchmark on the paper's grids.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_riccati_feedback ed839d34f480cba18ac9c8e20195a0fa by=claude-author -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_riccati_feedback--claude-auditor--2026-10-19T04_09_20Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_riccati_feedback ed839d34f480cba18ac9c8e20195a0fa by=claude-auditor -->

## §8.1.1, the explicit feedback: `Dissertation.PaperSpec.B.sec8_riccati_feedback_explicit`

Manuscript: the systems are "uniquely solvable", so the integrands are
`Zᵢ = (I + β₁ P_{i+1} G*)⁻¹ P_{i+1} σ₀`, `Uᵢ = (I + β₁ P_{i+1} G*)⁻¹ P_{i+1} h₀` (the inverse
formulas that unique solvability gives; the continuous analogue is printed in the proof of
Prop. 8.2).

Proposition: under the hypotheses of `sec8_riccati_affine`, at every step, almost surely,
`Zᵢ = (I + β₁ P_{i+1} Gᵀ)⁻¹ P_{i+1} σ₀` and `Uᵢ(e) = (I + β₁ P_{i+1} Gᵀ)⁻¹ P_{i+1} h₀(e)` for
`ν`-almost every `e`.

Correspondence: as for `sec8_riccati_feedback`; `(·)⁻¹` is the matrix inverse of an invertible
matrix (`sec8_riccati_solvable`).

Witness: `sec8_riccati_hypotheses`.

Verdict: broader in the parameters of `sec8_riccati_affine` (no rank or mesh restriction), the
printed formulas being their instance at the §8.1.1 benchmark on the paper's grids.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_riccati_feedback_explicit ed839d34f480cba1d19a0250e3458d74 by=claude-author -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_riccati_feedback_explicit--claude-auditor--2026-10-19T04_09_20Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_riccati_feedback_explicit ed839d34f480cba1d19a0250e3458d74 by=claude-auditor -->

## §8.1.1, unique solvability: `Dissertation.PaperSpec.B.sec8_riccati_solvable`

Manuscript: "Both systems are uniquely solvable along the positive Riccati branch, since
`I + β₁ P_{i+1} G*` has eigenvalues at least `1` (Appendix `B:app:wp`)."

Proposition: for every grid `τ = T / N > 0`, `G ∈ ℝ^{m×n}`, `β₁, β₂ ≥ 0`, `σ₀ ∈ ℝ^{n×d}`,
`h₀ ∈ L²(ν; ℝⁿ)` and every sequence `Pᵢ` satisfying the printed recursion, at every step `i`:
`P_{i+1} Gᵀ` is symmetric positive semidefinite; every real eigenvalue of `I + β₁ P_{i+1} Gᵀ`
(element of `spectrum ℝ`) is at least `1`; `(I + β₁ P_{i+1} Gᵀ) Z = P_{i+1} σ₀` has exactly one
solution `Z ∈ ℝ^{m×d}`; and `(I + β₁ P_{i+1} Gᵀ) U(e) = P_{i+1} h₀(e)` for `ν`-almost every `e`
has exactly one solution `U ∈ L²(ν; ℝᵐ)`.

Correspondence:

* "along the positive Riccati branch" is `β₁, β₂ ≥ 0` with `Pᵢ` the recursion (its scalar modes
  `P⁽ᵏ⁾ᵢ ≥ 0`, `riccatiMat_eq`). The symmetry of `P_{i+1} Gᵀ` makes every complex eigenvalue of
  `I + β₁ P_{i+1} Gᵀ` real, so the real spectrum is all of it. The positive semidefiniteness is
  the reason given in Appendix `B:app:wp`, added as a conclusion.
* Every rank regime `m < n`, `m = n`, `m > n` is covered: `G` is arbitrary.
* No exact solution is involved, so no Lévy driver is quantified.

Witness: none needed beyond `sec8_riccati_hypotheses`, which exhibits a `Pᵢ` satisfying the
recursion (`riccatiMat`) on a grid with `τ > 0`.

Verdict: faithful (stronger by the positive semidefiniteness).

<!-- spec-review: Dissertation.PaperSpec.B.sec8_riccati_solvable ed839d34f480cba1ba8d4b667c6cf2db by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_riccati_solvable--claude-auditor--2026-10-19T03_58_14Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_riccati_solvable ed839d34f480cba1ba8d4b667c6cf2db by=claude-auditor -->

## Remark 8.1, the two sides: `Dissertation.PaperSpec.B.rem_exact_effectivity`

Manuscript (`paper/body.tex:1224`, Remark 8.1 "Exact effectivity for integrand perturbations",
and its computation in Appendix D.1, `appendices.tex:1012`): "On the scalar state-law affine
benchmark (`m = n = d = 1`, `G = 1`), perturb only `Z` and `U` by arbitrary square-integrable
`ℱ_{t_i}`-measurable integrands, with `X, Y, M` unchanged. Set
`A := ∑ᵢ τ E[|Ẑᵢ − Zᵢ|² + ‖Ûᵢ − Uᵢ‖²_{L²(ν)}]`. Then `Dπ = A` and `Eπ = (1 + β₁²) A` ... The
identity also holds with a deterministic mark-dependent jump profile."

Proposition: for every Lévy driver with one Brownian coordinate, every σ-finite `ν` on a
countably generated mark space, every initial σ-algebra independent of the driver, every grid
`τ = T / N > 0`, every choice of `ā, c̄, Ḡ, β₁, β₂, σ₀, h₀`: if `Θπ` solves the scheme of the
linear benchmark `benchCoeffs ν 1 ā c̄ Ḡ β₁ β₂ σ₀ h₀` (`IsScheme`, `Follows`) with initial
datum `ξ₀`, and the bare candidate `Θ` has the forward and backward states and the martingale of
`Θπ` almost surely, then `Dπ(Θ, Θπ) = A` and `Eπ(Θ) = (1 + β₁²) A` with
`A = ∑ᵢ τ ∑_c E‖Θ.Z_{c,i} − Θπ.Z_{c,i}‖²`.

Correspondence:

* The scalar state-law benchmark with `G = 1` is `benchCoeffs` at `n = m = d = 1`, `G = 1`:
  `b = ā G⁺G 𝔼X − β₁ Gᵀ Y` with `G⁺G = 1`, `σ = σ₀ − β₁ Z`, `h = h₀ − β₁ U`,
  `f = β₂ X + c̄ 𝔼X`, `g = X + Ḡ 𝔼X`; its law enters only through the state mean. The jump
  profile `h₀` is any element of `L²(ν)`, so the proposition covers the constant profile and the
  "deterministic mark-dependent jump profile" of the remark in one statement.
* "the exact tuple" is an exact discrete solution in the sense of §3 (`IsScheme` and `Follows`
  over the grid drivers of the enlarged filtration, `levyL2GridDriversEnl`); `Dπ` and `Eπ` are
  `HVecCand.Dpi` (Definition 3.10) and `HVecCand.Epi` (Definition 3.9, coefficients read along
  the candidate and its own laws).
* "perturb only `Z` and `U` by arbitrary square-integrable `ℱ_{t_i}`-measurable integrands, with
  `X, Y, M` unchanged" is a candidate with the states and the martingale of the exact tuple and
  any square-integrable node-adapted integrands. The integrand of the backward coordinate is the
  pair `(Z, U) ∈ ℝ ⊕₂ L²(ν)`, so `‖δ‖² = |δZ|² + ‖δU‖²_{L²(ν)}` and `A` is the printed `A`.
* The appendix's constant shifts are instances (`HVecCand.Dpi_Epi_bench_one_shiftZ`, with
  `norm_brownianShift_sq` for the Brownian shift; the jump shift `r 1_E` has
  `‖(0, r 1_E)‖² = r² ν(E)` and needs `ν(E) < ∞`, as printed).

Witness: `Dissertation.Acceptance.B.rem_exact_effectivity_hypotheses` (an exact solution of the
base benchmark at `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `ν = δ₀`, `T = 1`, and the shift of its
Brownian integrand by `1`).

Verdict: broader (every horizon, σ-finite mark measure, jump profile `h₀ ∈ L²(ν)` and real
parameters `ā, c̄, Ḡ, β₁, β₂, σ₀`), the printed remark being its instance at the scalar benchmark's
settings: `T = 1`, the benchmark's mark measures and profiles (a single mark, the continuous marks
with `h₀ χ`), and the parameters of the protocol.

<!-- spec-review: Dissertation.PaperSpec.B.rem_exact_effectivity ed839d34f480cba147e8dd0e6ccc5456 by=claude-author source=B:rem:exact-effectivity@66c40483cad19cc95090d4a7bc4ceb84f1a295b80868330007dd35668ff03797 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.rem_exact_effectivity--claude-auditor--2026-10-19T04_09_20Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_exact_effectivity ed839d34f480cba147e8dd0e6ccc5456 by=claude-auditor source=B:rem:exact-effectivity@66c40483cad19cc95090d4a7bc4ceb84f1a295b80868330007dd35668ff03797 -->

## Remark 8.1, the ratio: `Dissertation.PaperSpec.B.rem_exact_effectivity_ratio_corr`

Manuscript: "so that `Dπ/Eπ = (1 + β₁²)⁻¹` whenever `A > 0`".

Proposition: under the hypotheses of `rem_exact_effectivity` and `A > 0`, `0 < Eπ` and
`Dπ / Eπ = 1 / (1 + β₁²)`.

Correspondence: a ratio is asserted to be defined and to have a value; `0 < Eπ` states that it is
defined, so the proposition does not rest on Lean's `x / 0 = 0`. `A > 0` is the printed
condition; on every grid, as the hypotheses quantify over every grid.

Witness: `rem_exact_effectivity_hypotheses` (`A = 1`).

Verdict: broader in the same parameters as `rem_exact_effectivity`, the printed ratio being its
instance at the scalar benchmark's settings for every nonzero integrand perturbation.

<!-- spec-review: Dissertation.PaperSpec.B.rem_exact_effectivity_ratio_corr ed839d34f480cba18ce23f4a5b4300f7 by=claude-author source=B:rem:exact-effectivity@66c40483cad19cc95090d4a7bc4ceb84f1a295b80868330007dd35668ff03797 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.rem_exact_effectivity_ratio_corr--claude-auditor--2026-10-19T04_09_20Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_exact_effectivity_ratio_corr ed839d34f480cba18ce23f4a5b4300f7 by=claude-auditor source=B:rem:exact-effectivity@66c40483cad19cc95090d4a7bc4ceb84f1a295b80868330007dd35668ff03797 -->

## Remark 8.1 at the base coefficients: `Dissertation.PaperSpec.B.rem_exact_effectivity_base`

Manuscript: "At the base coefficients `β₁ = 1`, the effectivity is `½`."

Proposition: under the hypotheses of `rem_exact_effectivity` with `β₁ = 1` and `A > 0`,
`Dπ / Eπ = 1/2`.

Correspondence: the base coefficients fix `β₁ = 1`; the effectivity depends on no other
coefficient. "The effectivity" is the ratio of the preceding sentence, under its condition
`A > 0`.

Witness: `rem_exact_effectivity_hypotheses` (`β₁ = 1`, `A = 1`).

Verdict: broader in the horizon, the mark measure, the profile and the coefficients other than
`β₁ = 1`, the printed effectivity `½` being its instance at the base coefficients of the protocol.

<!-- spec-review: Dissertation.PaperSpec.B.rem_exact_effectivity_base ed839d34f480cba151659cdf03f1ae64 by=claude-author source=B:rem:exact-effectivity@66c40483cad19cc95090d4a7bc4ceb84f1a295b80868330007dd35668ff03797 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.rem_exact_effectivity_base--claude-auditor--2026-10-19T04_09_19Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_exact_effectivity_base ed839d34f480cba151659cdf03f1ae64 by=claude-auditor source=B:rem:exact-effectivity@66c40483cad19cc95090d4a7bc4ceb84f1a295b80868330007dd35668ff03797 -->

## Remark 8.1 for other increments: `Dissertation.PaperSpec.B.rem_exact_effectivity_driver`

Manuscript: "For covariance-completed increments it applies within the feature span on which the
increment isometries hold."

Proposition: for every probability space, every σ-finite `ν` on a countably generated mark
space, every filtration `ℱ`, horizon `T ≥ 0` and `N ≥ 1`, and every family of grid drivers
`D : HGridDrivers P N (ℝ ⊕₂ L²(ν))` with step `D.τ = T / N` and node σ-algebras inside `ℱ` at the
nodes: if `Θπ` solves the scheme of `benchCoeffs ν 1 ā c̄ Ḡ β₁ β₂ σ₀ h₀` over `D` with initial
datum `ξ₀` and `Θ` has the states and the martingale of `Θπ`, then `Dπ = A` and
`Eπ = (1 + β₁²) A`, `A = ∑ᵢ τ ∑_c E‖Θ.Z_{c,i} − Θπ.Z_{c,i}‖²`.

Correspondence:

* An `HGridDrivers` family is a grid of linear increment maps `Iᵢ` on the `ℱ_{t_i}`-measurable
  square-integrable integrands with values `ℱ_{t_{i+1}}`-measurable, orthogonal to every
  square-integrable `ℱ_{t_i}`-measurable variable, and isometric up to `τ`:
  `E|Iᵢ(a)|² = τ E‖a‖²`. On `ℝ ⊕₂ L²(ν)` polarisation gives the cross moments, including the
  orthogonality of the Brownian and the jump increments. The conditional identities of
  Definition 3.3 imply these, so the hypothesis is weaker than "the increment identities hold";
  "the increment isometries hold" is read as this hypothesis, and it is all that the proof of the
  identity uses.
* "Within the feature span": the drivers act on an integrand space `L²(ν)`, and every integrand,
  coefficient field and perturbation lives in it. The feature span of the covariance-completed
  increments is a finite-dimensional Hilbert space, isometric to `L²` of counting measure on an
  orthonormal basis of it, and the completed increments satisfy Definition 3.3 there
  (`sec8_infmark_completion`). The proposition is therefore stated for every driver
  satisfying the identities on its integrand space, which contains the covariance-completed case
  through that identification; the identification itself is not formalised.
* `D.τ = T / N` and the node σ-algebras inside `ℱ` are the grid of the scheme; they are what
  makes `Follows` (coefficients read at the nodes `t_i = i T / N`) the scheme on that grid.

Witness: `Dissertation.Acceptance.B.rem_exact_effectivity_driver_hypotheses` (the Lévy grid
drivers of `rem_exact_effectivity_hypotheses`, with the enlarged filtration).

Verdict: broader (every family of grid drivers with the step `T/N`, node σ-algebras inside `ℱ`),
the printed claim being its instance at the covariance-completed increments, through the isometric
identification of the feature span, which is not formalised.

<!-- spec-review: Dissertation.PaperSpec.B.rem_exact_effectivity_driver ed839d34f480cba196de33d32ab7af33 by=claude-author source=B:rem:exact-effectivity@66c40483cad19cc95090d4a7bc4ceb84f1a295b80868330007dd35668ff03797 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.rem_exact_effectivity_driver--claude-auditor--2026-10-19T04_08_41Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_exact_effectivity_driver ed839d34f480cba196de33d32ab7af33 by=claude-auditor source=B:rem:exact-effectivity@66c40483cad19cc95090d4a7bc4ceb84f1a295b80868330007dd35668ff03797 -->

## §8.2.4, the exact discrete reference: `Dissertation.PaperSpec.B.sec8_inventory_reference`

Manuscript (`paper/body.tex:1702–1709`): "The exact discrete reference uses the backward
recursions `P_N = Q_T`, `Pᵢ = ((1 − κτ)P_{i+1} + τQ)/(1 + κτ + τP_{i+1}/R)`, `Π_N = Q̄_T`,
`Πᵢ = ((1 − (κ + ā)τ)Π_{i+1} + τQ̄)/(1 + (κ + ā)τ + τΠ_{i+1}/R)`, the forward mean
`m_{i+1} = mᵢ(1 − τ(κ + ā + Πᵢ/R))` from `m₀ = 𝔼X₀`, and `Yᵢ = Pᵢ(Xᵢ − mᵢ) + Πᵢmᵢ`, with the
backward integrands at the next-node coefficients, `Zᵢ = P_{i+1}σ₀` and `Uᵢ = P_{i+1}h₀`."

Proposition: over the paper's filtration (a Lévy driver with any `d` and σ-finite `ν`, an
independent `𝒢₀`), on every grid `τ = T / N > 0`, for every `n`, `σ₀ ∈ ℝ^{n×d}`,
`h₀ ∈ L²(ν; ℝⁿ)`, `R > 0`, `Q, Q̄, Q_T, Q̄_T ≥ 0` and real `κ, ā` with `1 + κτ > 0` and
`1 + (κ + ā)τ > 0`, all `P, Π` satisfying the printed recursions, every exact discrete solution
`Θ` of `inventoryCoeffs` and `m` the printed mean recursion from `m₀ = 𝔼X₀`: the denominators of
both recursions are positive; `𝔼Xₖ = mₖ`; `Yₖ = Pₖ(Xₖ − mₖ) + Πₖmₖ` a.s.; a.s.
`Z_{c j, i} = P_{i+1}σ₀(c, j)` and `U_{c,i}(e) = P_{i+1}h₀(e)_c` for `ν`-a.e. `e`; and `M ≡ 0`
a.s.

Correspondence:

* The recursions are stated with real division; the first conclusion makes the printed quotients
  genuine, so no division-by-zero convention is used.
* The grid conditions are not printed. They hold on every grid when `κ, κ + ā ≥ 0`, and on the
  grids with `τ < 1/|κ|`, `τ < 1/|κ + ā|` otherwise. They hold on every grid of the paper's
  discrete results: the exact discrete solution there is that of Theorem 3.8, for
  `τ < τ₀ ≤ τ_stab ≤ 1/(2C_θ)`, `C_θ = 1 + 6L + 18L²` (Appendix A.1), and every Lipschitz
  constant `L` of the inventory coefficients is at least `|κ| + 1/R` (the inputs `(0, ±ε, 0, 0)`
  with `ε` symmetric, of equal laws) and at least `(|κ + ā| + 1/R)/2` (the deterministic inputs
  `(0, y, 0, 0)` and `0`), so `|κ|τ < 1/12` and `|κ + ā|τ < 1/6`. Without a grid condition the
  printed quotients can be undefined (`κ < 0` on a coarse grid).
* "The exact discrete reference" is read as a property of every exact discrete solution
  (`IsScheme`, `Follows` with the coefficients at the solution's own laws): the formulas are
  derived, not assumed. `M ≡ 0` is the martingale of this affine benchmark.
* Every `n`, with the scalar coefficients on each coordinate; the paper's benchmark is
  `n = d = 1` with a Poisson process of rate `ν(E)`, a single mark. Existence and uniqueness are
  `sec8_inventory_wellposed`.

Witness: `Dissertation.Acceptance.B.sec8_inventory_reference_hypotheses`: `n = d = 1`, `ν = δ₀`,
`T = 1`, the canonical costs `Q = 1`, `Q̄ = 4/5`, `Q_T = 9/10`, `Q̄_T = 7/10` (Appendix D.2), and
`κ = 1/2`, `ā = 3/10`, `R = 1`, `σ₀ = h₀ = 1/2`, `X₀ = 1`, which the paper does not print: on
grids of every fineness, an exact discrete solution with solutions of the three recursions
(`m₀ = 1 ≠ 0` exercises `Π`). Not degenerate.

Verdict: broader (every dimension, driver, mark measure, nonnegative costs, sign of `κ` and `ā` on
the grids above, and every exact discrete solution), the printed reference being its instance at
the paper's benchmark on the grids of Theorem 3.8.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_reference ed839d34f480cba143f0870690bcc2c0 by=claude-author source=B:ssec:lqinv@38cc8451890ddfc5e55591eb8090b19ba364109d9970d944a9f351f7d7dfa9a6 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_inventory_reference--claude-auditor--2026-10-19T08_05_19Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_reference ed839d34f480cba143f0870690bcc2c0 by=claude-auditor source=B:ssec:lqinv@38cc8451890ddfc5e55591eb8090b19ba364109d9970d944a9f351f7d7dfa9a6 -->

## §8.2.4, the reference is the exact discrete solution: `Dissertation.PaperSpec.B.sec8_inventory_wellposed`

Manuscript: as for `sec8_inventory_reference`; "the exact discrete reference" presupposes one
exact discrete solution of the scheme, which the printed formulas describe.

Proposition: in the setting of `sec8_inventory_reference` (`R > 0`, `Q, Q̄, Q_T, Q̄_T ≥ 0`, a
grid `τ = T / N > 0` with `1 + κτ > 0` and `1 + (κ + ā)τ > 0`), for every initial datum
`ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)`, `ℱ₀ = enlJoint 𝒢₀ D h𝒢₀ 0`, the scheme has an exact discrete solution of
`inventoryCoeffs` with `X₀ = ξ₀`, and every exact discrete solution started almost surely at
`ξ₀` agrees with it almost surely in `X`, `Y`, the integrands `(Z, U)` and `M` at every node.

Correspondence:

* Existence and uniqueness on the grids of the two conditions, with no small-mesh threshold.
  Theorem 3.8 gives both for `τ < τ₀`, where the conditions hold (`sec8_inventory_reference`), so
  the proposition contains the paper's discrete solution on the paper's grids; with
  `sec8_inventory_reference` it identifies the printed reference with that solution.
* The datum is measurable for the completed σ-algebra at time `0` of the paper's filtration, the
  paper's `L²(Ω, ℱ₀)`. The costs need only be nonnegative.

Witness: `Dissertation.Acceptance.B.sec8_inventory_wellposed_hypotheses`: the canonical costs with
`κ = 1/2`, `ā = 3/10`, `R = 1` meet the sign conditions and the grid conditions on every grid of
`T = 1`, and over a probability space carrying a Lévy driver the datum `1` is square integrable
and measurable for the trivial σ-algebra, hence `ℱ₀`-measurable. The datum is deterministic.

Verdict: broader (as `sec8_inventory_reference`, on every grid with the two conditions rather
than below a threshold), the printed claim being its instance at the paper's benchmark on the
grids of Theorem 3.8.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_wellposed ed839d34f480cba1f8e02086f85a26e8 by=claude-author source=B:ssec:lqinv@38cc8451890ddfc5e55591eb8090b19ba364109d9970d944a9f351f7d7dfa9a6 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_inventory_wellposed--claude-auditor--2026-10-19T08_05_29Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_wellposed ed839d34f480cba1f8e02086f85a26e8 by=claude-auditor source=B:ssec:lqinv@38cc8451890ddfc5e55591eb8090b19ba364109d9970d944a9f351f7d7dfa9a6 -->

## §8.2.4, the continuous exact solution: `Dissertation.PaperSpec.B.sec8_inventory_continuous`

Manuscript (`paper/body.tex:1694`): "The exact solution is affine,
`Y_t = P_t(X_t − m_t) + Π_t m_t`, `Z_t = P_t σ₀`, `U_t = P_t h₀`, with `(P, Π)` solving two scalar
Riccati equations", for the displayed Hamiltonian system with `m_t = 𝔼[X_t]`.

Proposition: for every Lévy driver, `T > 0`, `n ≥ 0`, `σ₀ ∈ ℝ^{n×d}`, `h₀ ∈ L²(ν; ℝⁿ)`, with
`R > 0`, `Q, Q̄ > 0`, `Q_T, Q̄_T ≥ 0`: (i) the Riccati equations `P' = 2κP + P²/R − Q`,
`P(T) = Q_T` and `Π' = 2(κ + ā)Π + Π²/R − Q̄`, `Π(T) = Q̄_T` have solutions on `[0, T]`
(derivatives within `[0, T]`); (ii) for any such `P`, `Π`, every initial datum `ξ₀` and every
solution `(X, Y, Z, U)` of `inventoryCoeffs` in the sense of `PaperSpec.A.Solution`, on every
coordinate `c`: a.s. `Y_t = P_t(X_t − m_t) + Π_t m_t` for every `t ∈ [0, T]`, with
`m_t = 𝔼X_{c,t}`; and at a.e. `t ∈ [0, T]`, a.s., `Z_{c j, t} = P_tσ₀(c, j)` and
`U_{c,t}(e) = P_t h₀(e)_c` for `ν`-a.e. `e`.

Correspondence:

* The Riccati equations are not printed; they are the ones the affine ansatz forces for the
  displayed system and the continuous limits of the printed discrete recursions of
  `sec8_inventory_reference`. `R > 0` is the printed `R⁻¹`; `Q, Q̄ > 0`
  and `Q_T, Q̄_T ≥ 0` are the positivity used for the closed-form solutions
  (`Aposteriori/InventoryRiccatiODE.lean`, `ricSol`), which exist on the whole half-line `t ≤ T`
  and lie between the terminal value and the positive root. Part (ii) does not use the signs: it
  holds for any solutions of the two equations on `[0, T]`.
* The solution notion is the one of the well-posedness paper over the enlarged filtration
  (`PaperSpec.A.Solution`: `ℍ`, càdlàg states). The a-posteriori paper's class `𝒮` coincides with
  it there (Remark 3.2 of the well-posedness paper; `solutionS_of_paperWeakSolution_enl`), and its
  standing existence and uniqueness is that paper's Theorem 3.5. Existence and uniqueness for the
  inventory benchmark is `sec8_inventory_continuous_wellposed`; this proposition describes every
  solution, whether or not one exists.
* "Exact" is a property of every solution: the affine form is derived, not assumed. `Y − PX`
  solves a linear backward equation with a deterministic terminal value and a drift affine in it
  with deterministic bounded coefficients, so its integrands vanish (`Z = Pσ₀`, `U = Ph₀`) and it
  is deterministic on `[0, T]`; the mean `𝔼Y − Π m` solves a homogeneous linear integral equation
  with zero terminal value and vanishes by Grönwall (`Aposteriori/InventoryContinuous.lean`).
* `Z` and `U` are determined up to `dt ⊗ dP`-null sets, so the integrand identities are at almost
  every time, almost surely; `U` is compared with `h₀` mark by mark, `ν`-a.e. The backward state is
  identified on all of `[0, T]` up to one null set.
* The proposition is for every `n` with the scalar coefficients on each coordinate; the paper's
  benchmark is `n = d = 1`. The cited mean-field Pontryagin principle that produces the system
  from the control problem is a separate clause and is not covered.

Witness: `Dissertation.Acceptance.B.sec8_inventory_continuous_hypotheses`, at `n = d = 1`,
`ν = δ₀`, `T = 1` and the costs of `sec8_inventory_reference_hypotheses` (`κ = 1/2`, `ā = 3/10`,
`R = 1`, `Q = 1`, `Q̄ = 4/5`, `Q_T = 9/10`, `Q̄_T = 7/10`, `σ₀ = h₀ = 1/2`): the sign conditions
hold, both Riccati equations have solutions on `[0, 1]`, and the benchmark has a solution started
at `X₀ = 1`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_continuous ed839d34f480cba1e7046b66e8b911c7 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_inventory_continuous--claude-auditor--2026-10-19T04_09_49Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_continuous ed839d34f480cba1e7046b66e8b911c7 by=claude-auditor -->

## §8.2.4, the continuous system is well posed: `Dissertation.PaperSpec.B.sec8_inventory_continuous_wellposed`

Manuscript: as for `sec8_inventory_continuous`; "the exact solution" presupposes that the displayed
system has exactly one solution. Appendix D.2 verifies the standing assumptions for the benchmark.

Proposition: for every Lévy driver with `d ≥ 1`, `n ≥ 1`, `T > 0`, `R > 0`,
`Q, Q̄, Q_T, Q̄_T > 0`, `σ₀`, `h₀` and every `ξ₀ ∈ L²(Ω, 𝒢₀; ℝⁿ)`, `inventoryCoeffs` has a solution
in the sense of `PaperSpec.A.Solution` started at `ξ₀`, and any two such solutions have
indistinguishable `X` and `Y` on `[0, T]` and `Z`, `U` differing by zero energy, coordinatewise.

Correspondence:

* This is Theorem 3.5 of the well-posedness paper (`Acceptance.A.thm_cwp`) at the inventory
  benchmark, whose hypotheses are Appendix D.2 (`Spec.inventory_assumptionsB`: Assumption 2.5 with
  `G = 1`, `α = min(Q_T, Q̄_T)`, `β₁ = 0`, `β₂ = min(Q, Q̄)`). The cost positivity is that of
  Appendix D.2; `d, n ≥ 1` are Theorem 3.5's dimensions.
* The uniqueness conclusion is the one of `PaperSpec.A.thm_cwp`, word for word.

Witness: `Dissertation.Acceptance.B.sec8_inventory_continuous_wellposed_hypotheses`: at
`d = n = 1`, `T = 1`, `R = 1` and the reported costs the sign conditions hold, and the initial
datum `1` is square integrable and `⊥`-measurable over a probability space carrying a Lévy driver.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_continuous_wellposed ed839d34f480cba1d1309bd4e80144be by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_inventory_continuous_wellposed--claude-auditor--2026-10-19T04_10_31Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_continuous_wellposed ed839d34f480cba1d1309bd4e80144be by=claude-auditor -->

## (8.1): `Dissertation.PaperSpec.B.eq_training_backward_bound`

Manuscript (`paper/body.tex:1594`, §8.2.1): "Let `ρⱼ` denote the per-step backward defects summed
by `𝓛`, so that `Cʸᵢ = ∑_{j ≤ i} ρⱼ`. Since `𝓛` weights each squared per-step defect by `τ⁻¹`,
Cauchy–Schwarz gives the `N`-uniform bound `E|Cʸᵢ|² ≤ N ∑ⱼ E|ρⱼ|² = T ∑ⱼ τ⁻¹ E|ρⱼ|²` uniformly
in `i`."

Proposition: for every training batch (`TrainBatch`, `B ≥ 1` particles, `N ≥ 1` steps), every
coefficient system, every measure `μ` on the sample space, if the defects are almost everywhere
measurable then at every node `i`
`(1/B) ∑_b ∑_c E|Cʸ_{i,c}|² ≤ N (1/B) ∑_b ∑ⱼ ∑_c E|ρ_{j,c}|²`, and for `T > 0` the right side
equals `T τ⁻¹ (1/B) ∑_b ∑ⱼ ∑_c E|ρ_{j,c}|²`, `τ = T / N`, in `[0, ∞]`.

Correspondence:

* The training candidates of §8.2.1 are a batch of particles whose McKean–Vlasov terms are read
  at the same-batch empirical laws: `TrainBatch.lawHat` is `μ̂ᵢ = (1/B) ∑_b δ_{Θ^{(b)}_i}`
  (`P2.empirical`), `lawHatT` is `ρ̂_N`. The realised increments `w ↦ I^{(b)}_i w` are part of the
  batch (for `w = (z, u)`, `z ΔW^{(b)}_i + ∫ u dΔÑ^{(b)}_i`); the identities do not use their form.
* `defect` is the printed per-step defect `Y_{i+1} − Y_i + f_i τ − Z_i ΔW_i − ∫ U_i ΔÑ_i` with
  `f_i` read at `μ̂ᵢ`; `resY` is `Cʸᵢ` of Definition 3.9 at the empirical laws with no orthogonal
  martingale (the training candidates carry none).
* `E` is a `[0, ∞]`-valued integral against any measure `μ`, averaged over the particles: the
  population expectation of the batch, or, at the Dirac mass of one realised batch, the batch
  average. The almost everywhere measurability of the defects is the condition for the integrals
  to add up; at a Dirac mass it always holds (`TrainBatch.aemeasurable_dirac`).
* The proposition is the printed inequality for every batch, not only forward-simulated ones (the
  identity `Cʸᵢ = ∑_{j ≤ i} ρⱼ` holds for every batch without martingale).

Witness: `Dissertation.Acceptance.B.sec8_training_bound_hypotheses` (one particle at the origin of
the linear benchmark, at the Dirac mass of its sample).

Verdict: broader (every batch, coefficient system and dimensions, any increment functionals and any
measure `μ` on the sample space), the printed (8.1) being its instance at the trained batch with
its simulated increments and `μ` the Dirac mass of the realised batch (the batch mean), or the
population expectation of the batch.

<!-- spec-review: Dissertation.PaperSpec.B.eq_training_backward_bound ed839d34f480cba15c6d1009958f9e83 by=claude-author -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.eq_training_backward_bound--claude-auditor--2026-10-19T04_02_19Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.eq_training_backward_bound ed839d34f480cba15c6d1009958f9e83 by=claude-auditor -->

## §8.2.1, the training-loss bound: `Dissertation.PaperSpec.B.sec8_training_bound`

Manuscript: "Write `Eπ^train` for (3.9) with the interior coefficients evaluated at `μ̂ᵢ`, `i < N`,
and the terminal datum evaluated at `ρ̂_N`. … For these forward-simulated candidates, `r₀ˣ = 0`
and the forward per-step residuals vanish. Applying (8.1) and adding the common terminal term
gives `Eπ^train ≤ max(1, T) 𝓛`."

Proposition: for every training batch forward simulated from initial data `ξ₀`
(`IsForwardSimulated`: `X₀ = ξ₀`, `X_{i+1} = Xᵢ + b(tᵢ, Θᵢ, μ̂ᵢ) τ + Iᵢ (σ, h)(tᵢ, Θᵢ, μ̂ᵢ)`),
`T > 0`, with almost everywhere measurable defects,
`TrainBatch.estimator ≤ max(1, T) TrainBatch.loss`, in `[0, ∞]`.

Correspondence:

* `loss` is `𝓛 = E|Y_N − g(X_N, ρ̂_N)|² + ∑ᵢ τ⁻¹ E|ρᵢ|²` averaged over the particles; `estimator`
  is (3.9) with the coefficients read at `μ̂ᵢ`, `ρ̂_N`: the initial term, the terminal term and the
  maxima of the cumulative forward and backward residual paths, each averaged over the particles.
* The `[0, ∞]`-valued form needs no finiteness; `TrainBatch.estimator_toReal_le` gives the real
  inequality when `𝓛 < ∞`, and `estimator_toReal_le_dirac` at one realised batch, where `𝓛 < ∞`
  is proved.

Witness: `Dissertation.Acceptance.B.sec8_training_bound_hypotheses`.

Verdict: broader (every forward-simulated batch, coefficient system and dimensions, any increment
functionals and any measure on the sample space), the printed bound being its instance at the
trained batch of §8.2.1 with its simulated increments, the expectation being the batch mean (the
Dirac mass of the realised batch) or the population expectation.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_training_bound ed839d34f480cba13faf89a453ba5468 by=claude-author -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_training_bound--claude-auditor--2026-10-19T04_06_30Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_training_bound ed839d34f480cba13faf89a453ba5468 by=claude-auditor -->

## §9.1.2, a state perturbation in `ker G`: `Dissertation.PaperSpec.B.sec9_rank_kernel_state`

Manuscript (`paper/body.tex:1791`): "When `m<n`, a state perturbation with `G δX=0` leaves `b`, `f`
and `g` unchanged, the forward residual telescopes, and
`Eπ=E|δX₀|²+max_{0≤i≤N−1}E|δX_{i+1}−δX₀|²`. This expression contains no coupling term, whereas
all three coefficients respond along `ran(G*)`."

Proposition: for every Lévy driver, grid `τ = T / N > 0`, `n, m`, coupling `G ∈ ℝ^{m×n}`, benchmark
parameters, `σ₀`, `h₀`, every exact discrete solution `Θπ` of `benchCoeffs` with initial datum
`ξ₀`, and every bare candidate `Θ` with the backward states, integrands and martingale of `Θπ`
almost surely and `G (X̂ₖ − Xₖ) = 0` almost surely at every node: the drift, driver and terminal
value read along `Θ` (with its own laws) equal those read along `Θπ` almost surely, and
`Eπ = E|δX₀|² + maxᵢ E|δX_{i+1} − δX₀|²`, `Dπ = maxₖ E|δXₖ|²`.

Correspondence:

* "Leaves `b`, `f` and `g` unchanged" is the first three conclusions: `b` reads the value through
  `Gᵀ` and the law through `G⁺G 𝔼X`, `f` and `g` read the state and its mean through `G`, and
  `G 𝔼 δX = 𝔼 G δX = 0`; the candidate's own law is used, as the paper's `Eπ` does, not a frozen
  law (`Aposteriori/KernelEffectivity.lean`).
* "The forward residual telescopes" and the displayed `Eπ` are the fourth conclusion, with `Eπ`
  the estimator of Definition 3.9 and `E|·|²` the sum over the coordinates. The backward residual
  and the terminal residual vanish, so they do not appear.
* `Dπ = maxₖ E|δXₖ|²` is not printed; it is the true error of the same perturbation, recorded so
  that the effectivity `Dπ / Eπ` of the comparison in the paper is determined.
* The proposition does not assume `m < n`: for `G` injective `ker G = 0` and the identity is about
  the zero perturbation. The printed case `m < n` is an instance. "Contains no coupling term" is
  read from the displayed formula. The measured separation factors between range and kernel
  directions (Table `rankgeom`) are measurements and are not claimed.

Witness: `Dissertation.Acceptance.B.sec9_rank_kernel_state_hypotheses`: at `G = (1 0)`
(`m = 1 < n = 2`), `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 0`, `ν = δ₀`, `T = 1`, an
exact solution (from Theorem 3.8's well-posedness at full rank, `bench_instance_rank`) and the
candidate whose states are shifted by `e₂ ∈ ker G`, with `E|δX₀|² = 1`. Then `Eπ = Dπ = 1`.

Verdict: broader (every coupling matrix, driver, mark measure, profile, parameters and grid, and
the added identity for `Dπ`), the printed identity being its instance at the §8.1.1 benchmark with
`m < n` (`(n, m) = (2, 1)`, `G` of full rank) and a state perturbation in `ker G`.

<!-- spec-review: Dissertation.PaperSpec.B.sec9_rank_kernel_state ed839d34f480cba181005ef9a1295e04 by=claude-author source=B:ssec:rank@e0012c76a9fbadda01475a2590e01814760387c63c0752fc20b4d58f7a2a127e -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec9_rank_kernel_state--claude-auditor--2026-10-19T04_09_21Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec9_rank_kernel_state ed839d34f480cba181005ef9a1295e04 by=claude-auditor source=B:ssec:rank@e0012c76a9fbadda01475a2590e01814760387c63c0752fc20b4d58f7a2a127e -->

## §9.1.2, a value perturbation in `ker Gᵀ`: `Dissertation.PaperSpec.B.sec9_rank_kernel_value`

Manuscript (`paper/body.tex:1797`): "When `m>n`, the analogous comparison is between value
directions in `ker(G*)` and `ran(G)`."

Proposition: in the setting of `sec9_rank_kernel_state`, for every bare candidate `Θ` with the
forward states, integrands and martingale of `Θπ` almost surely and `Gᵀ (Ŷₖ − Yₖ) = 0` almost surely
at every node: `b`, `f`, `g` read along `Θ` equal those along `Θπ` almost surely, and
`Eπ = E|δY_N|² + maxᵢ E|δY_{i+1} − δY₀|²`, `Dπ = maxₖ E|δYₖ|²`.

Correspondence:

* The paper prints no formula for `m > n`; "analogous" is read as the identity for the value
  perturbation, derived (not substituted letter for letter from the state case): the boundary term
  is the terminal residual `E|δY_N|²`, not an initial one, since the value has no initial
  condition and the terminal condition `Y_N = g(X_N, Law X_N)` sees the perturbation. `b` reads the
  value only through `Gᵀ`, and `f`, `g` do not read it.
* As for the state case, the proposition does not assume `m > n`, and the measured separation
  factors are not claimed.

Witness: `Dissertation.Acceptance.B.sec9_rank_kernel_value_hypotheses`: at `G = (1 0)ᵀ`
(`m = 2 > n = 1`) and the parameters of the state witness, the candidate whose backward states are
shifted by `e₂ ∈ ker Gᵀ`, with `E|δY_N|² = 1`. Then `Eπ = Dπ = 1`.

Verdict: broader (every coupling matrix, driver, mark measure, profile, parameters and grid, and
the added identity for `Dπ`), the printed comparison being its instance at the §8.1.1 benchmark
with `m > n` (`(n, m) = (1, 2)`, `G` of full rank) and a value perturbation in `ker Gᵀ`; with the
recorded reading of "analogous".

<!-- spec-review: Dissertation.PaperSpec.B.sec9_rank_kernel_value ed839d34f480cba1f4fe982bd0476b9d by=claude-author source=B:ssec:rank@e0012c76a9fbadda01475a2590e01814760387c63c0752fc20b4d58f7a2a127e -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec9_rank_kernel_value--claude-auditor--2026-10-19T04_09_21Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec9_rank_kernel_value ed839d34f480cba1f4fe982bd0476b9d by=claude-auditor source=B:ssec:rank@e0012c76a9fbadda01475a2590e01814760387c63c0752fc20b4d58f7a2a127e -->

## §9.1.2, a state perturbation in `ran Gᵀ`: `Dissertation.PaperSpec.B.sec9_rank_range_state`

Manuscript (`paper/body.tex:1790–1798`): "Within each rank-deficient case, effectivity differs
between range and kernel perturbations. When `m<n`, a state perturbation with `G δX=0` leaves `b`,
`f` and `g` unchanged, the forward residual telescopes, and
`Eπ=E|δX₀|²+max_{0≤i≤N−1}E|δX_{i+1}−δX₀|²`. This expression contains no coupling term, whereas
all three coefficients respond along `ran(G*)`. When `m>n`, the analogous comparison is between
value directions in `ker(G*)` and `ran(G)`." The assertion read here is the clause after
"whereas" (lines 1796–1797).

Reading of the passage: what responds is the three coefficients `b`, `f` and `g` that the
preceding sentence says a kernel perturbation leaves unchanged, read along the candidate at its
own laws as in Definition 3.9; they respond to a state perturbation `δX` along `ran(G*)`, the
range directions of "range and kernel perturbations" (`ran(G*) = (ker G)^⊥`, §8.1.1); the regime
is `m < n`, the sentence continuing the case `m < n` (for `G` of full rank with `m ≥ n`,
`ran(G*) = ℝⁿ`).

Proposition: in the setting of `sec9_rank_kernel_state` (every Lévy driver, grid `τ = T / N > 0`,
`n, m`, coupling `G ∈ ℝ^{m×n}`, benchmark parameters, `σ₀`, `h₀`, an exact discrete solution `Θπ`
of `benchCoeffs` with initial datum `ξ₀`), for every bare candidate `Θ` with the backward states,
integrands and martingale of `Θπ` almost surely and `X̂ₖ − Xₖ = Gᵀ y` for some `y` almost surely
at every node: almost surely, on every coordinate,
`b̂ᵢ = bᵢ + ā E[δXᵢ]`, `f̂ᵢ = fᵢ + β₂ (G δXᵢ) + c̄ (G E[δXᵢ])`,
`ĝ = g + (G δX_N) + Ḡ (G E[δX_N])`, and `G (Gᵀ y) = 0` forces `Gᵀ y = 0`.

Correspondence:

* "All three coefficients respond" is the three identities: the change of each coefficient is
  an explicit image of the perturbation, where the kernel case of `sec9_rank_kernel_state` has
  none. The drift reads the state only through `ā G⁺G E X`, and `G⁺G` fixes `ran(G*)`, which
  contains `E[δXᵢ]`; the driver and the terminal value read it through `G` and `G E`.
* "Along `ran(G*)`" is the hypothesis `δXₖ ∈ ran Gᵀ`, with the fourth conclusion: `G` vanishes
  on no nonzero vector of `ran(G*)`, so the driver's change vanishes only when
  `β₂ δXᵢ + c̄ E[δXᵢ] = 0` and the terminal change only when `δX_N + Ḡ E[δX_N] = 0`.
* The reading of "respond": the drift responds through the mean alone. A perturbation along
  `ran(G*)` with `E[δXᵢ] = 0`, or the coupling `ā = 0`, leaves `b` unchanged, so "every
  perturbation along `ran(G*)` changes `b`, `f` and `g`" would be false. The proposition states
  the exact responses instead; the printed sentence holds as "the three coefficients depend on
  the state along `ran(G*)`", and for a perturbation of nonzero mean at the reported couplings
  (`ā = c̄ = Ḡ = 0.15`, Table 10) all three changes are nonzero, as in the witness.
* The hypotheses on `Θπ` (scheme, coefficients, initial datum) and on the integrands and the
  martingale are those of the kernel statement; the identities do not use them, and they keep
  `δX` the perturbation of the exact solution that the paper compares.
* The proposition does not assume `m < n`; the printed case is its instance with `(n, m) = (2, 1)`.
  `Eπ` of a range perturbation is not printed and not claimed, nor are the measured separation
  factors (Table `rankgeom`).

Witness: `Dissertation.Acceptance.B.sec9_rank_range_state_hypotheses`: at `G = (1 1/2)`
(`m = 1 < n = 2`, the `m < n` matrix of the paper's benchmark code, not printed in the
manuscript), `ā = c̄ = Ḡ = 3/20` (Table 10's rank row), `β₁ = β₂ = 1`, `σ₀ = h₀ = 0`, `ν = δ₀`,
`T = 1`, an exact solution (Theorem 3.8's well-posedness at full rank under the determinant
condition of Remark D.2, from `tab_certcard_rank_geometry`; `bench_instance_rank_coupled`) and the
candidate whose states are shifted by `(1, 1/2) = Gᵀ 1`; its perturbation is `(1, 1/2)` at every
node, so the drift moves by `(3/20, 3/40)` and the driver and the terminal value by
`(23/20)(5/4) = 23/16`, all nonzero. `σ₀` and `h₀` enter none of the three changes.

Verdict: broader (every coupling matrix, driver, mark measure, profile, parameters, grid and
perturbation along `ran Gᵀ`), the printed assertion being its instance at the §8.1.1 benchmark
with `m < n` and the reported couplings, with the recorded reading of "respond" (exact changes;
the drift through the mean).

<!-- spec-review: Dissertation.PaperSpec.B.sec9_rank_range_state ed839d34f480cba1a743d508ed214254 by=claude-author source=B:ssec:rank@f100b80901712fb19f648e41c2a98eb7e41dc8981164aea1f145c0fcc4cf1f25 -->

## §9.1.2, the corrected statement: a deterministic range perturbation changes `b`, `f` and `g`: `Dissertation.PaperSpec.B.sec9_rank_range_state_respond_det`

Manuscript (`paper/body.tex:1796–1797`): "This expression contains no coupling term, whereas all
three coefficients respond along `ran(G*)`." The clause `sec9_rank_range_state_respond` states this
in its natural reading and is refuted; this proposition is its correction (`corrects`), the
sentence restricted to deterministic perturbations: "whereas all three coefficients respond to
every deterministic perturbation along `ran(G*)`" (for `ā ≠ 0`, which the reported couplings
satisfy).

Proposition: in the setting of `sec9_rank_range_state`, assume `ā ≠ 0`, `β₂ + c̄ ≠ 0` and
`1 + Ḡ ≠ 0`. For deterministic `δ₀, …, δ_N ∈ ran Gᵀ` and every bare candidate `Θ` with the
backward states, integrands and martingale of `Θπ` almost surely and `X̂ₖ − Xₖ = δₖ` almost surely
at every node: at every node `i < N` with `δᵢ ≠ 0`, the drift read along `Θ` is not almost surely
equal to the drift read along `Θπ` on every coordinate, and neither is the driver; and the terminal
value is not, when `δ_N ≠ 0`.

Correspondence:

* "Respond" and the node-by-node reading are those of `sec9_rank_range_state_respond`; the class of
  candidates is the same, with the perturbation deterministic.
* The conditions are the ones the coefficients require, checked against `benchCoeffs` (§8.1.1:
  `b = ā G⁺G E X − β₁ Gᵀ Y`, `f = β₂ G X + c̄ G E X`, `g = G X + Ḡ G E X`). With `Y` unchanged and
  `δᵢ` deterministic in `ran Gᵀ = (ker G)^⊥`, which `G⁺G` fixes, the drift, the driver and the
  terminal value move by `ā δᵢ`, `(β₂ + c̄) G δᵢ` and `(1 + Ḡ) G δ_N`
  (`HVecCand.eval_bench_range_det`, from the formulas of `sec9_rank_range_state`), and `G` vanishes
  on no nonzero vector of `ran Gᵀ`. So for `δᵢ ≠ 0` the drift changes exactly when `ā ≠ 0` and the
  driver exactly when `β₂ + c̄ ≠ 0`, and for `δ_N ≠ 0` the terminal value changes exactly when
  `1 + Ḡ ≠ 0`. Each condition is necessary as well as sufficient; the necessity is read off the
  formulas of `sec9_rank_range_state` and is not a separate proposition. No rank, sign or
  admissibility condition is needed. Under the admissibility conditions used for the benchmark's
  well-posedness here (`β₁ > 0`, `Ḡ ≥ 0`, `ā² s_min(G)⁻²/4 < (β₂ + c̄) β₁`), `β₂ + c̄ > 0` and
  `1 + Ḡ ≥ 1` hold, so only `ā ≠ 0` restricts an admissible benchmark.
* The hypotheses `m < n` and `β₂ ≠ 0` of the refuted clause are dropped: a deterministic
  perturbation needs neither. The printed case `m < n` is an instance. `β₁`, `σ₀` and `h₀` enter
  none of the changes; `σ` and `h` read the integrands, which are kept, and are not among the three
  coefficients `b`, `f`, `g` of the kernel sentence.
* The reported couplings meet the conditions: `ā = 3/20 ≠ 0`, `β₂ + c̄ = 1 + 3/20 ≠ 0` and
  `1 + Ḡ = 1 + 3/20 ≠ 0`, proved in the witness.

Witness: `Dissertation.Acceptance.B.sec9_rank_range_state_respond_det_hypotheses`: the instance of
`sec9_rank_range_state_hypotheses` (`G = (1 1/2)`, `m = 1 < n = 2`, `ā = c̄ = Ḡ = 3/20`,
`β₁ = β₂ = 1`, `σ₀ = h₀ = 0`, `ν = δ₀`, `T = 1`), with the deterministic
`δₖ = (1, 1/2) = Gᵀ 1 ≠ 0` at every node. It states the three conditions, every hypothesis of the
proposition, and that the drift and the driver at every node and the terminal value all change
(by `(3/20, 3/40)`, `(23/20)(5/4) = 23/16` and `23/16`).

Verdict: broader (every coupling matrix, driver, mark measure, profile, parameters, grid and
deterministic perturbation along `ran Gᵀ`), the corrected sentence at the §8.1.1 benchmark with
`m < n` and the reported couplings being its instance; the conditions are exactly those under
which the three changes are nonzero.

<!-- spec-review: Dissertation.PaperSpec.B.sec9_rank_range_state_respond_det ed839d34f480cba1d496a6c89b24397e by=claude-author source=B:ssec:rank@f100b80901712fb19f648e41c2a98eb7e41dc8981164aea1f145c0fcc4cf1f25 -->

## §8.2.3, the Picard/LSMC identities: `Dissertation.PaperSpec.B.sec8_lsmc_identities`

Manuscript (`paper/body.tex:1645–1654`): "ordinary least squares … fits `(Y_i, Z_i, U_i)` using
the conditional-expectation identities obtained from Definition 3.3 and the discrete backward
equation: `Y_i = E_i[Y_{i+1}] + f_i τ`, `Z_i = τ⁻¹ E_i[Y_{i+1} ΔW_i]`,
`U_i = (τ ν(E))⁻¹ E_i[Y_{i+1} ΔÑ_i]`, the last by the Riesz representation of Lemma 3.4 in this
scalar single-mark benchmark."

Proposition: for every coefficient set `C` and every exact discrete solution `Θπ` over the grid
drivers of the enlarged filtration on the uniform grid `τ = T / N` (`IsScheme`, `Follows C T`), at
every interior node `i` and backward coordinate `c`, almost surely:
`Yᵢ = Eᵢ[Yᵢ₊₁] + τ f(tᵢ, Θᵢ, Law Θᵢ)`; `Zᵢⱼ = τ⁻¹ Eᵢ[Yᵢ₊₁ ΔWᵢʲ]` for every `j`; and
`Eᵢ[Yᵢ₊₁ ∫ a ΔÑᵢ] = τ ∫ Uᵢ a dν` for every square-integrable random mark profile `a` measurable at
`tᵢ`.

Correspondence:

* `Eᵢ` is the conditional expectation given the enlarged filtration at `tᵢ = iτ`
  (`enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)`), the filtration of the scheme; `ΔWᵢʲ` is `gridDW`, the
  increment of the driver's Brownian motion over the cell; `∫ a ΔÑᵢ` is `gridJump`, the
  compensated integral over the cell. `fᵢ` is the driver read along the node state and its law
  (`evalF`, through `Follows`), as in the scheme.
* The paper's benchmark is scalar (`d = m = 1`); the proposition holds for every `d`, `m`
  (coordinatewise; for `d > 1` the `Z` identity is the vector of the coordinate identities) and
  for every coefficient set, of which the scalar benchmark is an instance.
* The identities are derived, not assumed: `Yᵢ₊₁ − (Yᵢ − τ fᵢ)` is the decomposition of Lemma 3.4
  with coefficient `(Zᵢ, Uᵢ)` and the admissible remainder `ΔMᵢ` of the tuple's martingale, and the
  node-measurable part `Yᵢ − τ fᵢ` pairs to zero with the centred increments. The products
  `Yᵢ₊₁ ΔWᵢʲ`, `Yᵢ₊₁ ∫ a ΔÑᵢ` are integrable (two square-integrable factors); they are not assumed
  square integrable.
* The third clause is the general-mark form of the `U` identity: division by `ν(E)` is not the
  general formula, and it is stated only for a single atom (`sec8_lsmc_single_mark`).
* Not claimed: convergence of the (damped or undamped) Picard iteration, consistency of the
  regressions, or a finite-sample error bound; the instability and the under-relaxation
  `θ = 3/4` are numerical observations.

Witness: `Dissertation.Acceptance.B.sec8_lsmc_hypotheses`: over a Lévy driver with `d = 1` and
`ν = δ₀` on `ℝ`, `𝒢₀ = ⊥`, `T = 1`, the exact discrete solution of the inventory benchmark of
§8.2.4 at the reported costs (`σ₀ = h₀ = 1/2`, `n = m = 1`) solves the scheme and follows its
coefficients, with `Zᵢ ≠ 0` almost surely and `Uᵢ ≠ 0` `ν`-almost everywhere at every interior
node.

Verdict: faithful, stated for vector coordinates and arbitrary coefficients.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_lsmc_identities ed839d34f480cba11fa1a441cf5aa260 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_lsmc_identities--claude-auditor--2026-10-19T04_09_32Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_lsmc_identities ed839d34f480cba11fa1a441cf5aa260 by=claude-auditor -->

## §8.2.3, the `U` formula for a single mark: `Dissertation.PaperSpec.B.sec8_lsmc_single_mark`

Manuscript (`paper/body.tex:1651–1654`): "`U_i = (τ ν(E))⁻¹ E_i[Y_{i+1} ΔÑ_i]`, the last by the
Riesz representation of Lemma 3.4 in this scalar single-mark benchmark."

Proposition: if the Lévy measure is a single atom, `ν = λ δ_{e₀}` with `λ > 0`, then for every
tuple solving the Euler scheme over the grid drivers of the enlarged filtration on the uniform grid
`τ = T / N`, at every interior node `i` and backward coordinate `c`, almost surely
`Uᵢ = (τ ν(E))⁻¹ Eᵢ[Yᵢ₊₁ ΔÑᵢ]` `ν`-almost everywhere, with
`ΔÑᵢ = N((tᵢ, tᵢ₊₁] × E) − τ ν(E)`.

Correspondence:

* "Single-mark" is read as a Lévy measure carried by one atom of positive finite mass
  (`λ : ℝ≥0`, `λ > 0`), so `ν(E) = λ`. `Uᵢ ∈ L²(ν)` is a class; with one atom it is its value at
  `e₀`, and the identity is stated `ν`-almost everywhere, that is at `e₀`.
* `ΔÑᵢ` is the compensated count of the cell, read from the driver's Poisson random measure `N`:
  `N((tᵢ, tᵢ₊₁] × E) − τ ν(E)`. It agrees almost surely with the compensated integral of the
  constant profile `1` (`gridJump_one_ae_eq`), which is how the Riesz identity enters.
* The proposition assumes the Euler scheme only (no `Follows`): the formula does not involve the
  coefficients. It does not assume `d = 1`, `m = 1`.
* `λ = 0` is excluded: `L²(0)` is the zero space and the quotient is undefined.

Witness: `Dissertation.Acceptance.B.sec8_lsmc_hypotheses`, at `ν = δ₀ = 1 • δ₀` with
`Uᵢ ≠ 0` at every interior node.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_lsmc_single_mark ed839d34f480cba1feb9bc6e999e7357 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_lsmc_single_mark--claude-auditor--2026-10-19T04_08_06Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_lsmc_single_mark ed839d34f480cba1feb9bc6e999e7357 by=claude-auditor -->

## §8.1.5, the Gaussian completion of the small jumps: `Dissertation.PaperSpec.B.sec8_infmark_completion`

Manuscript (`paper/body.tex:1425–1432`): "The small-jump channel `(0, η]` contributes the
closed-form covariance `Σ(η) = O(η)` on `V_J`. Each cell carries this contribution through a
Gaussian increment with covariance `τΣ(η)`; these increments are independent across cells and of
`ΔW`. For integrands in `V_J`, the completed increments satisfy the identities of Definition 3.3
with respect to the *full* Lévy measure, for every `η`."

Proposition: for `τ > 0`, `Λ > 0`, `0 < η < 1`, on any probability space with a sub-σ-algebra `m`:
let `L = (L₀, …, L₃)` be square integrable with `E[Lⱼ | m] = 0`, `E[LⱼLₖ | m] = τ Γ(η)ⱼₖ` and
`E[W Lⱼ | m] = 0` for a square-integrable `W`, and let `G` have law `N(0, τΣ(η))` and be
independent of `m ∨ σ(L) ∨ σ(W)`. Then for all `m`-measurable `a, b` with
`E ‖∑ⱼ aⱼqⱼ‖²_{L²(ν)} < ∞` and `E ‖∑ₖ bₖqₖ‖²_{L²(ν)} < ∞`, writing `Sⱼ = Lⱼ + Gⱼ`:
`E[∑ aⱼSⱼ | m] = 0`, `E[W ∑ aⱼSⱼ | m] = 0` and
`E[(∑ aⱼSⱼ)(∑ bₖSₖ) | m] = τ ∫ (∑ aⱼqⱼ)(∑ bₖqₖ) dν`, with `ν = Λe⁻²de` on `(0, 1]` (`nuInf`).

Correspondence:

* `Σ(η)` and `Γ(η)` are the Grams of the features `qⱼ` over `(0, η]` and `(η, ∞)` (`markGram`);
  their sum is the Gram of `ν`. The paper's `Σ(η)` is per unit time, and a cell carries `τΣ(η)`.
  `J = 4`, the paper's value.
* `m` is the node σ-algebra `ℱ_{tᵢ}` and `W` the Brownian increment `ΔWᵢ` (one coordinate; the
  identities are coordinatewise). The exactly simulated large jumps enter through their
  Definition 3.3 identities for the large-jump measure over a cell: centred, conditional second
  moments `τΓ(η)`, conditionally orthogonal to `ΔWᵢ`. The proposition holds for every `L` with
  these moments; its conclusion uses no other property of the large jumps. "Independent across
  cells and of `ΔW`" is the independence of `G` from `m` (which carries the earlier cells), `L`
  and `W`.
* "Integrands in `V_J`" are the `∑ aⱼqⱼ` with `m`-measurable coefficients and finite
  `E ‖·‖²_{L²(ν)}`: Definition 3.3's square-integrable `ℱ_{tᵢ}`-measurable integrands, restricted
  to `V_J` (the Gram being `ΛI`, this is `aⱼ ∈ L²`). The completed increment of `∑ aⱼqⱼ` is
  `∑ aⱼSⱼ`. Every product in the conclusion is integrable under the hypotheses
  (`E[aⱼ² Lⱼ²] = τΓ(η)ⱼⱼ E[aⱼ²]`, and `G` is independent), so the conditional expectations are
  not the junk value of a non-integrable function.
* The conclusion is the jump part of Definition 3.3 for the full measure: centring, orthogonality
  to `ΔWᵢ`, and `Eᵢ[(∫ a ΔÑᵢ)(∫ a' ΔÑᵢ)] = τ ∫ a a' dν`; the completion leaves the Brownian
  identities untouched. "For every `η`" is every cutoff in `(0, 1)`, the interior of `E = (0, 1]`,
  where there are marks to simulate.
* Covariance matching is not equality in law with the omitted small jumps; the next printed
  sentence says so, and no higher moment is claimed.

Witness: `Dissertation.Acceptance.B.sec8_infmark_completion_hypotheses`, at the printed `Λ = 1`,
`η = 10⁻³` and grid of `N = 20` steps (`τ = 1/20`), over a Lévy driver with mark measure `ν_∞` and
the filtration enlarged by a standard Gaussian initial datum, on the cell `(t₁, t₂]`: `Lⱼ` is the
compensated integral `∫ 1_{(η, ∞)} qⱼ ΔÑ₁` of the large marks (almost surely their integral
against the marks of the cell minus its compensator), `W = ΔW₁`, the node σ-algebra is `ℱ_{t₁}`,
and `G` has law `N(0, τΣ(η))`, independent of all three; `Σ(η)₀₀ = 1/1000` and
`Γ(η)₀₀ = 999/1000` are positive. It instantiates one cell, with one completion.

Verdict: faithful with representation choices.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_completion ed839d34f480cba16868b0b03d26aeac by=claude-author source=B:sec9:second-moments@ee21745f18b2a7bee62d7efdee357ee3074228a22dd495777c40393944dd5367 source=B:ssec:infmark@c3c7125d6f599f2527defebd62b1ca099e686eb095788d0b51349e64ed6f47b4 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_infmark_completion--claude-auditor--2026-10-19T08_06_50Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_completion ed839d34f480cba16868b0b03d26aeac by=claude-auditor source=B:sec9:second-moments@ee21745f18b2a7bee62d7efdee357ee3074228a22dd495777c40393944dd5367 source=B:ssec:infmark@c3c7125d6f599f2527defebd62b1ca099e686eb095788d0b51349e64ed6f47b4 -->

## §8.1.5, the moments of the Lévy measure: `Dissertation.PaperSpec.B.sec8_infmark_measure`

Manuscript (body.tex:1389–1401): "take `E = (0,1]`, `ν(de) = Λ e⁻² de`, `Λ = 1`, so that
`ν(E) = ∞`, `∫_E e ν(de) = ∞`, `∫_E e² ν(de) = Λ`. Multiplication by `ρ(e) = e` is an isometry
`L²(ρ²ν) → L²_ν`, since `ρ²ν = Λ de`."

Proposition: for every `Λ > 0`, with `nuInf Λ` the measure `Λ e⁻² de` on `(0, 1]`:
`nuInf Λ univ = ⊤`; `∫⁻ e dν = ⊤`; `∫⁻ e² dν = Λ`; `e² ν = Λ · (Lebesgue on (0, 1])`; and
`∫⁻ ‖e f(e)‖² dν = ∫⁻ ‖f(e)‖² d(e² ν)` for every measurable `f : ℝ → ℝ`.

Correspondence:

* `E = (0, 1]` is represented by a measure on `ℝ` carried by `(0, 1]` (`nuInf`,
  `Aposteriori/BenchmarkInfActivity.lean`); integrals over `ℝ` are integrals over `E`, and on the
  support `e > 0`, so `ofReal e = e`.
* The isometry is stated as the equality of the squared `L²` norms for every measurable function;
  every class of `L²(ρ²ν)` has a measurable representative, and linearity of multiplication by `ρ`
  is immediate. The proposition does not state that the map is onto `L²(ν)` (the paper does not
  claim it).
* `Λ > 0` covers the printed `Λ = 1` (`\infLambdaVal`): the proposition is broader in `Λ`, the
  printed claim being its instance at `Λ = 1`.

Witness: `Dissertation.Acceptance.B.sec8_infmark_Lambda_hypotheses` (`0 < 1`, the printed `Λ`).

Verdict: broader (every `Λ > 0`), the printed claim being its instance at `Λ = 1`; with
representation choices (the measure space `ℝ`; the isometry as a norm identity on measurable
functions).

<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_measure ed839d34f480cba1fadb757de46f49e3 by=claude-author source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_infmark_measure--claude-auditor--2026-10-19T03_50_41Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_measure ed839d34f480cba1fadb757de46f49e3 by=claude-auditor source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e -->

## §8.1.5, the Gram matrix of the weighted features: `Dissertation.PaperSpec.B.sec8_infmark_gram`

Manuscript (body.tex:1401–1405): "Writing `φ_j` for the cosine basis of Section 8.1.4, the
weighted features `q_j(e) := e φ_j(e)` have Gram `(⟨q_j, q_k⟩_{L²_ν})_{j,k} = Λ I`". Section 8.1.4
names "the orthonormal cosine basis of `L²([0,1], de)`", that is `φ₀ = 1`, `φⱼ = √2 cos(jπe)`
(`cosBasis`).

Proposition: for `Λ > 0` and all `j, k ∈ ℕ`, `qⱼ ∈ L²(ν)` and `∫ qⱼ qₖ dν = Λ δⱼₖ`.

Correspondence: the integral is the `L²(ν)` inner product because both features are in `L²(ν)`
(the first conjunct; the integrability of the product follows). All indices are covered, so every
`V_J` is. The proof reduces to `∫₀¹ φⱼ φₖ de = δⱼₖ` (`integral_cosBasis_mul`, product to sum and
`∫₀¹ cos(mπe) de = 0` for `m ≠ 0`), since `e² ν = Λ de`.

Witness: `Dissertation.Acceptance.B.sec8_infmark_Lambda_hypotheses`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_gram ed839d34f480cba1d16ec71c0e36fe43 by=claude-author source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_infmark_gram--claude-auditor--2026-10-19T04_00_01Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_gram ed839d34f480cba1d16ec71c0e36fe43 by=claude-auditor source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d -->

## §8.1.5, the small-jump covariance is `O(η)`: `Dissertation.PaperSpec.B.sec8_infmark_cov`

Manuscript (body.tex:1425–1426): "The small-jump channel `(0, η]` contributes the closed-form
covariance `Σ(η) = O(η)` on `V_J`."

Proposition: for `Λ > 0`, `0 ≤ η ≤ 1` and all `j, k`,
`|Σ(η)ⱼₖ| = |∫_{(0,η]} qⱼ qₖ dν| ≤ 2 Λ η`.

Correspondence: `Σ(η)` is the Gram of the features on the small marks, as in
`sec8_infmark_completion`. An entrywise bound with a constant independent of `η`, `j`, `k` gives
`Σ(η) = O(η)` in any matrix norm on `V_J` (with a constant depending on `J`). The adjective
"closed-form" is not formalised: no closed form of `Σ(η)` is stated (`Σ(η)₀₀ = Λ η` is
`markGram_zero_zero_Ioc`).

Witness: `Dissertation.Acceptance.B.sec8_infmark_cov_hypotheses` (`Λ = 1`, `η = 10⁻³`, the
printed values).

Verdict: faithful (the `O(η)` with an explicit constant).

<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_cov ed839d34f480cba172a7e0b906b2b7aa by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_infmark_cov--claude-auditor--2026-10-19T04_00_02Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_cov ed839d34f480cba172a7e0b906b2b7aa by=claude-auditor -->

## §8.1.5, the off-profile ratio under truncation-only scoring: `Dissertation.PaperSpec.B.sec8_infmark_offprofile`

Manuscript (body.tex:1439–1444): "Discarding the sub-`η` marks instead would mis-score mark-shape
errors, charging them at the truncated Gram `ΛI − Σ(η)` only, so that scoring the full-measure
`Dπ` against its `Eπ` inflates the off-profile ratio over matched scoring by exactly
`Λ / (Λ − Σ(η)₂₂) = 1 + O(η)`."

Proposition: for `Λ > 0`, `0 ≤ η < 1`, every feature index `j`, grid of `N` steps of length `τ`
and coefficients `aᵢ : Ω → ℝ`, with `σⱼⱼ = Σ(η)ⱼⱼ`, `S = ∑ᵢ τ E aᵢ²`,
`D_full = ∑ᵢ τ E ∫ (aᵢ qⱼ)² dν` and `D_trunc = ∑ᵢ τ E ∫_{(η,∞)} (aᵢ qⱼ)² dν`:
`D_full = Λ S`, `D_trunc = (Λ − σⱼⱼ) S`, `Λ − σⱼⱼ > 0`,
`D_full / Eπ = Λ / (Λ − σⱼⱼ) · D_trunc / Eπ` for every real `Eπ`, `1 ≤ Λ / (Λ − σⱼⱼ)`, and
`Λ / (Λ − σⱼⱼ) ≤ 1 + 4η` when `η ≤ 1/4`.

Correspondence:

* The off-profile error is the perturbation of the jump integrand alone by `aᵢ qⱼ`; the paper's
  direction is the basis direction orthogonal to the profile `χ_∞ = q₀ + ½ q₁`, so `j ≥ 2`. The
  index `Σ(η)₂₂` is `q₂` when the features are numbered from `0`; the proposition holds for every
  `j`, so it covers either numbering.
* **Not in the Lean statement**: `D_full` and `D_trunc` are the charges of the perturbation in
  `L²(ν)` and in `L²(ν|_{(η,∞)})`. `D_full` is the whole `Dπ` of the perturbed candidate: for a
  candidate equal to the exact tuple except `Uᵢ ↦ Uᵢ + aᵢ qⱼ`, every other term of
  `HVecCand.Dpi` (`Aposteriori/HVecBare.lean`) vanishes and its jump term is
  `∑ᵢ τ E ‖aᵢ qⱼ‖²_{L²(ν)}` (`Dpi_eq_fst_add_snd`), which is `D_full`. This identification is by
  inspection of the definitions, not a theorem.
* "Charging them at the truncated Gram `ΛI − Σ(η)`": the proposition derives
  `∫_{(η,∞)} qⱼ² dν = Λ − Σ(η)ⱼⱼ` (`setIntegral_Ioi_weightedFeature_sq`), from the full Gram
  `Λ I`.
* The two ratios have the same `Dπ`, the full-measure `D_full`, and different estimators.
  "Matched scoring" is scoring with the covariance-completed increments of the preceding
  paragraph, whose jump contributions to `Eπ` "retain their second moments" and so charge the
  perturbation at the full Gram `ΛI`; discarding the sub-`η` marks charges it at the truncated
  Gram. The printed factor is `(Dπ / Eπ_trunc) / (Dπ / Eπ_matched) = Eπ_matched / Eπ_trunc`. It
  equals `D_full / D_trunc = Λ / (Λ − σⱼⱼ)` when each estimator is the same multiple of the charge
  in its own increments, which for an integrand perturbation of the affine benchmark is Remark 8.1:
  `Eπ = (1 + β₁²)` times that charge for any admissible drivers (`rem_exact_effectivity_driver`),
  applied in each scoring to the drivers it uses (the completed increments on the feature span,
  the truncated ones on `L²(ν|_{(η,∞)})`). That step is not part of the
  proposition: its clause `D_full / Eπ = Λ / (Λ − σⱼⱼ) · D_trunc / Eπ` for every real `Eπ` is the
  identity of the two charges divided by a common number, not the comparison of the two
  estimators. A clause stating the printed comparison (the two estimators of the perturbed
  candidate and their ratio) is missing.
* "Exactly": the identity holds for every cutoff `η ∈ [0, 1)`, with `Λ − Σ(η)ⱼⱼ > 0` proved from
  `∫_η^1 φⱼ² de > 0`. "`= 1 + O(η)`": `0 ≤ Λ / (Λ − Σ(η)ⱼⱼ) − 1 ≤ 4η` for `η ≤ 1/4`, from
  `0 ≤ Σ(η)ⱼⱼ ≤ 2Λη`.
* The proposition says nothing about the effectivities of two separately simulated nonlinear
  models; the paper's sentence does not claim that either.

Witness: `Dissertation.Acceptance.B.sec8_infmark_offprofile_hypotheses`: `Λ = 1`, `η = 10⁻³` (the
printed values) meet the hypotheses, and `a ≡ 1` on one unit step over a one-point space has
`S = 1 > 0`, so the identity is not between zeros.

Verdict: faithful for the Gram charges and the factor `Λ / (Λ − σⱼⱼ) = 1 + O(η)`, with a
representation choice (`Dπ` of a `U`-only perturbation as its jump term); the comparison of the
truncation-only and the matched estimators, which goes through Remark 8.1, is the claim's clause
`sec8_infmark_truncated_scoring`, reviewed below.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_offprofile ed839d34f480cba1728a77ed8efd119b by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.sec8_infmark_offprofile--claude-auditor--2026-10-19T03_58_30Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_offprofile ed839d34f480cba1728a77ed8efd119b by=claude-auditor -->

## §8.1.5, truncation-only scoring: `Dissertation.PaperSpec.B.sec8_infmark_truncated_scoring`

Manuscript (`paper/body.tex:1439–1445`): "Discarding the sub-`η` marks instead would mis-score
mark-shape errors, charging them at the truncated Gram `ΛI − Σ(η)` only, so that scoring the
full-measure `Dπ` against its `Eπ` inflates the off-profile ratio over matched scoring by exactly
`Λ/(Λ − Σ(η)₂₂) = 1 + O(η)`."

Proposition: for `Λ > 0`, `0 ≤ η < 1`, `T ≥ 0`, on a probability space with a filtration, take
grid drivers of step `τ = T / N` with node σ-algebras in the filtration: `D` on `ℝ ⊕₂ L²(ν)`
(matched) and `Dη` on `ℝ ⊕₂ L²(ν_η)`, `ν_η = ν|_{(η, ∞)}` (truncated), `ν = Λe⁻²de` on `(0, 1]`.
Over each let `Θπ`, `Θπ_η` be exact discrete solutions of the scalar linear benchmark
(`benchCoeffs` over `ν`, resp. `ν_η`) with the same `ā, c̄, Ḡ, β₁, β₂, σ₀`, jump floors
`h₀ ∈ L²(ν)`, `h₀η ∈ L²(ν_η)`, and the same initial datum `ξ₀`; let the candidates `Θ`, `Θ_η`
have the exact states and martingales and the jump integrands `Uᵢ + aᵢ v`, with the same mark
shape `v = ∑ₖ wₖqₖ` (in `L²(ν)`, resp. `L²(ν_η)`) and coefficients `aᵢ`. With
`S = ∑ᵢ τ E aᵢ²`: `Dπ(Θ, Θπ) = Λ|w|²S`, `Eπ(Θ) = (1 + β₁²) Λ|w|²S`,
`Eπ(Θ_η) = (1 + β₁²) wᵀ(ΛI − Σ(η))w S`, and for `w = eⱼ` the ratio `Dπ / Eπ(Θ_η)` is
`Λ/(Λ − Σ(η)ⱼⱼ)` times `Dπ / Eπ(Θ)`.

Correspondence:

* "Discarding the sub-`η` marks" is scoring with the increments of the marks `e > η`, which are
  increments for the integrands of `L²(ν_η)`: the drivers `Dη`. Their exact discrete solution has
  the printed affine form, the pointwise Kunita–Watanabe identification not depending on the mark
  measure (§8.1.5), so the truncated candidate is that solution with the same mark-shape error.
* A mark-shape error is `aᵢ v` with `v ∈ V_4` (`J = 4`). "Charging them at the truncated Gram" is
  the third identity: the energy of `v` in `L²(ν_η)` is `wᵀ(ΛI − Σ(η))w`, the Gram `ΛI` of the
  full measure minus the small-jump Gram `Σ(η)`. The factor `1 + β₁²` is the forward residual
  (`h = h₀ − β₁U`) and the backward one.
* "Matched scoring" is scoring with increments isometric for the full measure, the drivers `D`:
  the witness takes the exact compensated-Poisson increments of a Lévy driver; the
  covariance-completed increments of `sec8_infmark_completion` have the same second moments on
  `V_J` (an instance once extended isometrically off `V_J`), and the perturbation lies in `V_J`.
* "The full-measure `Dπ`" is `Dπ` of the matched pair, the `L²(ν)` error `Λ|w|²S` of the same
  perturbation; "the off-profile ratio" is `Dπ/Eπ` along an off-profile direction. The printed
  `Σ(η)₂₂` is the direction `q₂` (the profile `χ_∞ = q₀ + q₁/2` spans `q₀, q₁`; the indices start
  at `0`, as in `V_J = span{q₀, …, q_{J−1}}`); the proposition has every `qⱼ`. The bound
  `1 + O(η)` and the two charges alone are `sec8_infmark_offprofile`; this clause is the comparison
  of the two estimators of the perturbed candidates that the entry of that clause finds missing.
* `η = 0` (no truncation) and any jump floor `h₀η` of the truncated model are allowed; neither
  enters the conclusion.

Witness: `Dissertation.Acceptance.B.sec8_infmark_truncated_scoring_hypotheses`: `Λ = 1` and
`η = 10⁻³` (`\infLambdaVal`, `\infEpsVal`), `T = 1`, over a probability space with a Lévy driver
of mark measure `ν` and the enlarged filtration: its grid drivers and its truncated increments
(integrands extended by zero from `(η, ∞)`) carry exact discrete solutions of the scalar
benchmark at `ā = 0` (the base setting has `0.2`; the conclusion does not involve `ā`),
`c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = 1/2`, `h₀ = χ_∞/2` and its restriction, from `ξ₀ = 0`; the
candidates are shifted along the off-profile direction `q₂` with `aᵢ = 1`, so `S = 1 > 0`.

Verdict: broader (every `Λ`, cutoff, horizon, grid drivers, benchmark parameters, mark shape and
direction `qⱼ`), with the representation of truncated scoring above; the printed claim is its
instance at `Λ = 1`, `η = 10⁻³` and the direction `q₂`.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_truncated_scoring ed839d34f480cba181f1c984b4a6c8c6 by=claude-author source=B:ssec:infmark@c3c7125d6f599f2527defebd62b1ca099e686eb095788d0b51349e64ed6f47b4 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_infmark_truncated_scoring--claude-auditor--2026-10-19T08_06_57Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_truncated_scoring ed839d34f480cba181f1c984b4a6c8c6 by=claude-auditor source=B:ssec:infmark@c3c7125d6f599f2527defebd62b1ca099e686eb095788d0b51349e64ed6f47b4 -->

## §8.1.5, the exact jump integrand lies in `V_J`: `Dissertation.PaperSpec.B.sec8_infmark_integrand`

Manuscript (body.tex:1409–1416): "For the driving profile `χ_∞(e) := e χ(e)`, the affine
decoupling has the same form, while the pointwise Kunita–Watanabe identification is independent of
`ν(E)`. The exact jump integrand is `U_i(e) = A_{i+1} h_0 χ_∞(e) / (1 + β_1 A_{i+1})`, an element
of the feature span `V_J := span{q_0, …, q_{J−1}}`, with `J = 4` throughout."

Proposition: for `Λ > 0`, `ν = nuInf Λ`, the linear benchmark (`benchCoeffs`) at
`n = m = 1`, `G = 1`, `β₁, β₂ ≥ 0`, any `ā, c̄, Ḡ`, `σ₀` and `d`, on the grid drivers of the
enlarged filtration over `ν` with any independent `𝒢₀`, on the uniform grid `τ = T / N`, with a
jump floor `h₀ ∈ L²(ν)` equal to `h χ_∞` `ν`-almost everywhere and `A` the scalar Riccati
recursion: every exact discrete solution has `Yₖ = Aₖ Xₖ + pₖ` almost surely for some `pₖ ∈ ℝ`,
and, almost surely, for `ν`-almost every `e`,
`Uᵢ(e) = κᵢ h χ_∞(e) = κᵢ h q₀(e) + ½ κᵢ h q₁(e)`, `κᵢ = A_{i+1} / (1 + β₁ A_{i+1})`.

Correspondence:

* "The affine decoupling has the same form": the affine relation with the scalar Riccati
  coefficient, the first conjunct.
* "An element of `V_J`": the explicit expansion in `q₀, q₁`, so `Uᵢ ∈ span{q₀, q₁} ⊆ V_4` (and
  `⊆ V_J` for every `J ≥ 2`). The equality is `ν`-almost everywhere in the mark, almost surely,
  which is equality in `L²(ν)`.
* The paper's `h₀` is the scalar `h`; the jump floor is the function `h χ_∞`, given as an element
  of `L²(ν; ℝ¹)` with that representative. The coefficients `ā, c̄, Ḡ` of the base protocol are
  left free (the proposition is broader).
* The proof is the scalar form of the explicit feedback (`HVecTuple.scalarBench_profile`,
  `Aposteriori/MarkProfileFeedback.lean`): at `Pᵢ = Aᵢ • 1` the matrix Riccati step and the
  feedback matrix are the scalar ones (`riccati_step_scalar`, `inv_one_add_smul_scalar_mul`).

Witness: `Dissertation.Acceptance.B.sec8_infmark_integrand_hypotheses`: at `Λ = 1` with the jump
floor `h0Inf 1 e₀ = χ_∞` (`h = 1`), `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = 1`, `T = 1`, an
exact discrete solution exists on some grid and the Riccati solution is positive, so `κᵢ > 0` and
the integrand is not zero. The protocol's `σ₀ = h₀ = 0.5` is not the witness's; any positive
values exercise the statement.

Verdict: faithful (broader in `ā, c̄, Ḡ`, `σ₀`, `d`).

<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_integrand ed839d34f480cba165caf4dcae23b908 by=claude-author source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:ssec:infmark@c3c7125d6f599f2527defebd62b1ca099e686eb095788d0b51349e64ed6f47b4 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_infmark_integrand--claude-auditor--2026-10-19T04_10_39Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_integrand ed839d34f480cba165caf4dcae23b908 by=claude-auditor source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:ssec:infmark@c3c7125d6f599f2527defebd62b1ca099e686eb095788d0b51349e64ed6f47b4 -->

## §8.1.4, the continuous-mark reference: `Dissertation.PaperSpec.B.sec8_contmark_reference`

Manuscript (body.tex:1357–1375): "take instead `E = [0,1]`, `ν(de) = Λ de`, `Λ = 1`, with
mark-dependent jump coefficient `h(e) = h_0 χ(e) − β_1 U(e)`, `χ(e) = 1 + (√2/2) cos(πe)`, under
the protocol of Table 3. Because the compensated integral has zero conditional mean, the affine
coefficient `A_i` satisfies the Riccati recursion of Section 8.1.1. The exact jump integrand is
`U_i(e) = A_{i+1} h_0 χ(e) / (1 + β_1 A_{i+1})`."

Proposition: for every σ-finite `ν` on `ℝ` and the linear benchmark at `n = m = 1`, `G = 1`,
`β₁, β₂ ≥ 0`, any `ā, c̄, Ḡ`, `σ₀`, `d`, on the grid drivers of the enlarged filtration, uniform
grid `τ = T / N`, jump floor `h₀ ∈ L²(ν)` equal to `h χ` `ν`-almost everywhere and `A` the scalar
Riccati recursion: every exact discrete solution has `Yₖ = Aₖ Xₖ + pₖ` almost surely for some
`pₖ ∈ ℝ`, and almost surely `Uᵢ(e) = A_{i+1} h χ(e) / (1 + β₁ A_{i+1})` for `ν`-almost every `e`.

Correspondence:

* Broader in the mark measure: the printed `ν = Λ de` on `[0, 1]` is one σ-finite measure on
  `ℝ`; the statement does not use its form (the paper's own reason, "zero conditional mean", is
  independent of `ν`). Broader in `ā, c̄, Ḡ`, `σ₀`, `d`.
* "`A_i` satisfies the Riccati recursion": `Yₖ = Aₖ Xₖ + pₖ` with `A` the printed scalar
  recursion `A_N = 1`, `Aᵢ = (A_{i+1} + τβ₂) / (1 + τβ₁ A_{i+1})` (the scalar case `G = 1` of
  §8.1.1).
* The paper's `h₀` is the scalar `h`, as for `sec8_infmark_integrand`.

Witness: `Dissertation.Acceptance.B.sec8_contmark_reference_hypotheses`: at `ν = de` on
`[0, 1]` (the printed `Λ = 1`) with the jump floor `χ` (`h = 1`), `ā = 0`, `c̄ = Ḡ = 1/5`,
`β₁ = β₂ = 1`, `σ₀ = 1`, `T = 1`, an exact discrete solution exists on some grid
(`exists_scalarBench_solution`, on a sufficiently fine grid) and `A > 0`.

Verdict: faithful (broader in `ν`, `ā, c̄, Ḡ`, `σ₀`, `d`).

<!-- spec-review: Dissertation.PaperSpec.B.sec8_contmark_reference ed839d34f480cba129c7a3634aa7e195 by=claude-author source=B:ssec:contmark@91299254a7c503f89e1da9f6f3d2273d63789a96db0048919a2cae787f7b41d7 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_contmark_reference--claude-auditor--2026-10-19T04_10_31Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_contmark_reference ed839d34f480cba129c7a3634aa7e195 by=claude-auditor source=B:ssec:contmark@91299254a7c503f89e1da9f6f3d2273d63789a96db0048919a2cae787f7b41d7 -->

## §8.1.4, the cosine basis and the off-profile directions: `Dissertation.PaperSpec.B.sec8_contmark_basis`

Manuscript (body.tex:1377–1382): "Candidate `U`-fields are represented in the orthonormal cosine
basis of `L²([0,1], de)`, so their `L²_ν` norms and the compensated-Poisson second moments
required for scoring are computed exactly in that basis. Besides perturbing along `χ`, we perturb
along a basis direction orthogonal to it. Such an off-profile error changes the shape of `U_i(e)`
while leaving its component along the exact profile intact".

Proposition: for `Λ > 0` and `ν = Λ · (Lebesgue on [0, 1])`: every `φⱼ ∈ L²(ν)`;
`∫ φⱼ φₖ dν = Λ δⱼₖ`; `χ = φ₀ + ½ φ₁` pointwise; `∫ φⱼ χ dν = 0` for `j ≥ 2`.

Correspondence:

* "Orthonormal cosine basis of `L²([0,1], de)`", read in `L²_ν`: the Gram is `Λ I`, so the
  `L²_ν` norm of `∑ cⱼ φⱼ` is `Λ ∑ cⱼ²`, computed exactly from the coefficients. Completeness of the
  basis is not stated (the paper uses only finitely many directions).
* "A basis direction orthogonal to it": `χ = φ₀ + ½ φ₁`, and every `φⱼ`, `j ≥ 2`, is orthogonal
  to `χ` in `L²(ν)`; an error along `φⱼ` has zero component along `χ`.
* The compensated-Poisson second moments are the third clause of the claim, open.

Witness: `Dissertation.Acceptance.B.sec8_contmark_basis_hypotheses` (`0 < 1`, the printed `Λ`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_contmark_basis ed839d34f480cba16cd0e37b08a76bf0 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_contmark_basis--claude-auditor--2026-10-19T04_00_01Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_contmark_basis ed839d34f480cba16cd0e37b08a76bf0 by=claude-auditor -->

## §8.1.4, the compensated-Poisson isometry: `Dissertation.PaperSpec.B.sec8_contmark_isometry`

Manuscript (body.tex:1382–1386): "Its contribution to `Eπ` is determined by the compensated-Poisson
isometry `E[(∫_E g(e) ΔÑ_i(de))²] = τ ‖g‖²_{L²_ν}`."

Proposition: for a σ-finite `ν` on `ℝ`, a Lévy driver `D` with intensity `ν`, `T ≥ 0`, `N`, every
step `i` and every `g ∈ L²(ν)`:
`∫ (compensatedProfile D.N g (iτ) ((i+1)τ))² dP = τ ∫ g² dν`, `τ = T / N`.

Correspondence:

* `ΔÑ_i` is the compensated Poisson random measure of the driver over the cell `(iτ, (i+1)τ]`;
  `compensatedProfile D.N g a b` is the `L²(P)` limit of the compensated step integrals of simple
  profiles converging to `g` (`LevyStochCalc/Poisson/CompensatedProfile.lean`). The scheme's jump
  increment of a deterministic profile is this integral
  (`coeFn_levyL2StepOver_I_indicator_jump`), so the proposition is about the same random
  variable that enters the scored increments.
* The proposition is the cell case of `integral_compensatedProfile_sq` of the stochastic layer;
  it is broader than the continuous-mark setting (any σ-finite `ν`), and the paper uses it with
  `ν = Λ de`.

Witness: `Dissertation.Acceptance.B.sec8_contmark_isometry_hypotheses`: `T = 1 ≥ 0` and the
profile `χ` is in `L²(de)` on `[0, 1]` (the printed `Λ = 1`).

Verdict: broader (every σ-finite `ν` on `ℝ`, every `g ∈ L²(ν)`, every Lévy driver and grid), the
printed isometry being its instance at `ν = Λ de` on `[0, 1]` and the off-profile directions `g`
of §8.1.4.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_contmark_isometry ed839d34f480cba1189dcb86f1865530 by=claude-author -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_contmark_isometry--claude-auditor--2026-10-19T03_57_27Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_contmark_isometry ed839d34f480cba1189dcb86f1865530 by=claude-auditor -->

## §8.1.4, no off-profile error with a single mark: `Dissertation.PaperSpec.B.sec8_contmark_single_mark`

Manuscript (`paper/body.tex:1358, 1379–1382`): "The benchmarks above carry a single jump mark,
so `Uᵢ` has one degree of freedom per step"; an error along a basis direction orthogonal to the
profile "changes the shape of `Uᵢ(e)` while leaving its component along the exact profile
intact, so it is a pure mark-shape error and cannot arise in a single-mark model."

Proposition: for every measurable space `E`, mark `e₀ ∈ E` and finite mass `c`, with
`ν = c δ_{e₀}`, and every nonzero `χ ∈ L²(ν)`: every `g ∈ L²(ν)` is a real multiple of `χ`, and
every `δ ∈ L²(ν)` orthogonal to `χ` is zero.

Correspondence:

* "A single jump mark" of "intensity mass `ν(E)`" (§8.1.1) is `ν = ν(E) δ_{e₀}` with
  `ν(E) < ∞`; the benchmarks have `ν(E) = 1`.
* "One degree of freedom per step": the values of `Uᵢ` lie in `L²(ν)`, spanned by any nonzero
  profile, so `Uᵢ(ω) = rᵢ(ω) χ` with one real coefficient per step and path.
* "Cannot arise": an error orthogonal to the profile is zero. `χ` is any nonzero profile, the
  exact jump integrand included where it is nonzero.
* At `c = 0`, `L²(ν) = {0}` and no `χ ≠ 0` exists; the witness has `c = 1`.

Witness: `Dissertation.Acceptance.B.sec8_contmark_single_mark_hypotheses`: the mark `0 ∈ ℝ` of
unit mass and the nonzero profile `1_{{0}}`.

Verdict: broader (every measurable mark space, mark, finite mass and nonzero profile), the printed
sentence being its instance at the benchmarks' single mark of mass `1`.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_contmark_single_mark ed839d34f480cba15917f3d8c4804e68 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.sec8_contmark_single_mark--claude-auditor--2026-10-19T08_05_02Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_contmark_single_mark ed839d34f480cba15917f3d8c4804e68 by=claude-auditor -->

## §8.1.2, the exact discrete reference of the full-tuple-law variant: `Dissertation.PaperSpec.B.sec8_fulllaw_reference`

Manuscript (`paper/body.tex:1292–1310`): "The benchmark remains linear, and the exact discrete
solution has the affine form `Y_i = A_i X_i + C_i`. Here `A_i` solves the scalar Riccati
recursion of Section 8.1, `Z_i, U_i` are the corresponding deterministic feedbacks, and
`x̄_i := E X_i` and `C_i` solve [`𝔪_i = λ_X x̄_i + λ_Y(A_i x̄_i + C_i) + λ_Z Z_i + λ_U ν(E) U_i`,
`x̄_{i+1} = x̄_i + τ(𝔪_i − β₁(A_i x̄_i + C_i))`, `(1 + β₁τA_{i+1}) C_i = C_{i+1} + τA_{i+1}𝔪_i`]
from `x̄_0 = E X_0` and `C_N = 0`."

Proposition: for `β₁, β₂ ≥ 0`, the scalar Riccati recursion `A_N = 1`,
`Aᵢ = (A_{i+1} + τβ₂) / (1 + τβ₁A_{i+1})` on the grid `τ = T / N`, and every exact discrete
solution `Θ` of `correctedFullTupleCoeffs` over the grid drivers of the enlarged filtration: the
denominators `1 + τβ₁A_{i+1}`, `1 + β₁A_{i+1}` are at least `1`, and there is `C` with `C_N = 0`
such that, almost surely, `Yₖ = AₖXₖ + Cₖ`, `Zᵢ = κ_{i+1} σ₀`, `Uᵢ(e) = κ_{i+1} h₀(e)` for
`ν`-a.e. mark (`κ = A / (1 + β₁A)`), `M ≡ 0`, and with `x̄ₖ = 𝔼Xₖ` and the printed `𝔪ᵢ` the mean
and offset recursions hold.

Correspondence:

* "The scalar Riccati recursion of Section 8.1" is the linear benchmark's recursion at `G = 1`,
  `P_N = 1`, `Pᵢ = (1 + β₁τP_{i+1})⁻¹(P_{i+1} + β₂τ)`, taken as a hypothesis on `A` (as the
  inventory reference takes its recursions). "The corresponding deterministic feedbacks" are the
  benchmark's feedbacks at `G = 1`, `Zᵢ = (1 + β₁A_{i+1})⁻¹A_{i+1}σ₀` and likewise `Uᵢ`; the
  proposition proves both are the exact integrands, deterministic.
* `λ_U ν(E) U_i` is the single-mark form of `λ_U ∫_E Uᵢ dν`; for a general finite `ν` the
  proposition writes `λ_U κ_{i+1} ∫_E h₀ dν`, which is `λ_U ν(E) U_i` for `ν = ν(E) δ`.
* The four law couplings stay: `𝔪ᵢ` is the statistic of the solution's own law at the node, and
  the proposition shows it equals the printed expression in the means and the feedbacks.
* `x̄₀ = 𝔼X₀` is the definition of `x̄`. The proposition does not claim that the displayed system
  determines `(x̄, C)` uniquely, nor anything about the Picard iteration used to compute it.
* The spec quantifies over every grid with `β₁, β₂ ≥ 0`; existence of an exact solution is not
  part of the printed claim (it holds on fine grids by the well-posedness theory, which the
  witness uses).

Witness: `Dissertation.Acceptance.B.sec8_fulllaw_reference_hypotheses`: at the Table 6 values on
the single-mark space `ν = δ_∗` with `σ₀ = h₀ = 0.5`, `T = 1`, `𝒢₀ = ⊥`, an exact discrete solution
started at `X₀ = 0` exists on a fine grid, and the Riccati recursion is positive at every node, so
`Zᵢ = κ_{i+1} σ₀ ≠ 0`.

Verdict: faithful, stated for a general finite mark space.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_fulllaw_reference ed839d34f480cba12af80ed4d93583b9 by=claude-author source=B:ssec:fulllaw-setup@546d9e5d96a5510387900e18b6355aa167bbbae683636e7f6820920651e4800b -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_fulllaw_reference--claude-auditor--2026-10-19T04_10_55Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_fulllaw_reference ed839d34f480cba12af80ed4d93583b9 by=claude-auditor source=B:ssec:fulllaw-setup@546d9e5d96a5510387900e18b6355aa167bbbae683636e7f6820920651e4800b -->

## §8.2, the plug-in estimator of a forward-propagated candidate: `Dissertation.PaperSpec.B.sec8_split_forward`

Manuscript (body.tex:1539–1543): "Because the same frozen law is used to propagate `X̂` and to
evaluate the forward coefficients, `C_i^X ≡ 0` analytically in every study and appears
numerically only at round-off level. The imposed initial condition also gives `r_0^X = 0`. Hence
`Eπ^plug = max_{i<N} E|C_i^Y|² + E|r_T^Y|²`, comprising the cumulative backward defect and terminal
residual."

Proposition: on the grid drivers of the enlarged filtration, for any coefficients `C`, law flow
`ϱ`, terminal law `ρ`, initial datum `ξ₀` and candidate `Θ` with `X₀ = ξ₀` almost surely and
`X_{i+1} = X_i + τ b(tᵢ, Θᵢ, ϱᵢ) + Iᵢ (σ, h)(tᵢ, Θᵢ, ϱᵢ)` almost surely at every step: `Cˣᵢ(ϱ) = 0`
almost surely at every step, and `Eπ^plug(ϱ, ρ) = E|Y_N − g(X_N, ρ)|² + maxᵢ E|Cʸᵢ(ϱ)|²`.

Correspondence:

* "The same frozen law is used to propagate and to evaluate": the forward recursion hypothesis
  and the estimator are both read at `ϱ`. The law flow is arbitrary (the frozen pilot law in the
  paper; Proposition C.2's `ϱ`).
* "`r_0^X = 0`": the initial residual `E|X₀ − ξ₀|²` vanishes because `X₀ = ξ₀` almost surely.
* "`E|r_T^Y|²`" is `E|Y_N − g(X_N, ρ)|²`, the terminal residual at the frozen terminal law.
* "Analytically": the identity is exact; the round-off remark is about the implementation and is
  outside the proposition.
* The candidate is any element of the class `𝒮π` (`HVecCand`): adapted, square integrable,
  orthogonal `M` with `M₀ = 0`. That the solver's tuple is such a candidate is the second clause
  of the claim, open.

Witness: `Dissertation.Acceptance.B.sec8_split_forward_hypotheses`: the candidate of an exact
discrete solution of the linear benchmark (`ν = δ₀`, `σ₀ = 1`, `T = 1`) satisfies the forward
recursion at its own law flow; `X₀ = ξ₀` holds with `ξ₀ := X₀`. This exercises the hypothesis at
the candidate's own laws, not at a separately frozen pilot law; the proposition's proof does not
use the relation between `ϱ` and the candidate's laws.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_split_forward ed839d34f480cba19fb9bed4b1d0da3d by=claude-author source=B:sec:deepsolver@33fa57c6a989e6bd2127bd05c9248bb3ba26e1935c6ab04cb0994842325bffad -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_split_forward--claude-auditor--2026-10-19T04_09_17Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_split_forward ed839d34f480cba19fb9bed4b1d0da3d by=claude-auditor source=B:sec:deepsolver@33fa57c6a989e6bd2127bd05c9248bb3ba26e1935c6ab04cb0994842325bffad -->

## §8.2, the solver tuple is a candidate: `Dissertation.PaperSpec.B.sec8_split_rollout`

Manuscript (body.tex:1543–1546): "These solvers learn only `(Ŷ, Ẑ, Û)`; `X̂` is generated by the
forward recursion, and scoring sets `M̂ ≡ 0` as in Definition 3.9. The resulting five-component
tuple is adapted and square-integrable, so the population estimates apply."

Proposition: on the grid drivers of the enlarged filtration, for coefficients `C` with (2.3) of the
well-posedness paper (`JointBorel`) whose values at a law flow `ϱ` have linear growth in the state
with constant `K` (`b`, `σ`, `h` at the nodes), continuous learned fields `yₖ`, `(zᵢ, uᵢ)` of linear
growth with the same `K`, and `ξ₀` square integrable and `ℱ₀`-measurable (the completed time-0
σ-algebra): there is an `HVecCand` with `X₀ = ξ₀`,
`X_{i+1} = Xᵢ + τ b(tᵢ, Θᵢ, ϱᵢ) + Iᵢ (σ, h)(tᵢ, Θᵢ, ϱᵢ)`, `Yₖ = yₖ(Xₖ)`, `(Zᵢ, Uᵢ) = (zᵢ, uᵢ)(Xᵢ)`
and `M ≡ 0`.

Correspondence:

* "Adapted and square-integrable": `HVecCand` carries exactly these (and an orthogonal martingale
  `M` with `M₀ = 0`, here `M ≡ 0`): the class `𝒮π` of Definition 3.9. The construction is
  `Rollout.cand` (`Aposteriori/SolverRollout.lean`), by induction over the nodes.
* "`X̂` is generated by the forward recursion" with the frozen law: the recursion read at `ϱ`, as
  in `sec8_split_forward`, which then gives `Cˣ ≡ 0` for this candidate.
* The learned fields: the paper's tanh networks with frozen weights and the affine regression
  fields with frozen coefficients are continuous with linear growth (bounded activations and an
  affine output layer; affine maps). The proposition takes continuity in place of Borel
  measurability, which covers these solvers; Borel fields with linear growth are not covered.
  The proposition is conditional on the frozen parameters: random weights without moments are
  outside it (with `A = 1/V`, `V ~ U(0, 1)`, unconditional `L²` fails).
* Linear growth of the coefficients at `ϱ` is assumed directly. It does **not** follow from
  Assumption 2.3 alone, which bounds coefficient differences only along own-law inputs: the
  drift `−y + 1_{μ = δ₀} 1_{x ≠ 0} e^{x²}` agrees with a monotone linear
  model along every diagonal input and has no linear growth at the frozen law `δ₀`. Under the
  hypotheses the paper's plug-in scoring runs with, the interior bound of Assumption 2.3 at the
  nodes and Assumption C.1, the growth holds and the candidate exists: `sec8_split_rollout_c1`.
* The time-0 measurability is for the completed σ-algebra of the paper's filtration.

Witness: `Dissertation.Acceptance.B.sec8_split_rollout_hypotheses`: the linear benchmark at
`n = m = d = 1`, `ν = δ₀`, `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = 1`, `h₀ = 0`, `T = 1`, the
frozen law `δ₀`, the field `y(x) = x` and `(z, u) = 0`: (2.3) of the well-posedness paper,
continuity and linear growth hold with `K = 4 benchLip + ‖σ₀‖ + 1` (`bench_growth_dirac`, from the
benchmark's Lipschitz bound and its origin values), and the initial datum `1` is square integrable
and measurable.

Verdict: broader (any coefficients with the joint measurability and linear growth at the frozen
law flow, without Assumptions 2.2–2.5, any law flow and any continuous learned fields of linear
growth), the printed claim being its instance at the paper's solvers and benchmarks, where the
growth hypothesis holds (`sec8_split_rollout_c1`); with representation choices (continuous
fields).

<!-- spec-review: Dissertation.PaperSpec.B.sec8_split_rollout ed839d34f480cba14c25a9e5910ab322 by=claude-author source=B:sec:deepsolver@33fa57c6a989e6bd2127bd05c9248bb3ba26e1935c6ab04cb0994842325bffad -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_split_rollout--claude-auditor--2026-10-19T04_09_21Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_split_rollout ed839d34f480cba14c25a9e5910ab322 by=claude-auditor source=B:sec:deepsolver@33fa57c6a989e6bd2127bd05c9248bb3ba26e1935c6ab04cb0994842325bffad -->

## §8.2, conditional independence across scoring paths: `Dissertation.PaperSpec.B.sec8_split_condindep`

Manuscript (body.tex:1529–1532): "A fresh scoring batch `B` is generated with independent driving
noise and initial samples. Every scoring trajectory is propagated with the frozen pilot
statistics, which are also used in its residual evaluation. Conditional on the trained parameters
and `ϱ^A`, the scoring trajectories are independent."

Proposition: on any probability space, for `θ : Ω → Θs`, paths `S_r : Ω → Ξ` (`r < B`) and a
measurable `Φ : Θs × Ξ → V`, with `θ`, `S_r` measurable, the paths independent (`iIndepFun`) and
`θ` independent of the vector of paths: for every finite set `s` of paths and measurable `A_r`,
`P[1_{⋂_{r∈s} {Φ(θ, S_r) ∈ A_r}} | σ(θ)] = ∏_{r∈s} P[1_{Φ(θ, S_r) ∈ A_r} | σ(θ)]` almost surely.

Correspondence:

* "Conditional on the trained parameters and `ϱ^A`": conditioning on `σ(θ)` for the instance
  `θ = (trained parameters, ϱ^A)`, a random element of the product of the parameter space and the
  space of pilot statistics. The proposition holds for every measurable `θ` with values in any
  measurable space, so it holds at that `θ`, and `σ(θ)` is then exactly the printed conditioning.
  (Conditional independence given a finer σ-algebra, such as that of all the training and pilot
  randomness, would not by itself give it given the coarser `σ(parameters, ϱ^A)`; the printed claim
  comes from the instantiation, not from such a comparison.) Its hypotheses hold there: the pair is
  a measurable function of the training and pilot data, independent of the fresh scoring batch, and
  each scoring trajectory depends on the training only through the pair (it is propagated with the
  trained network and the frozen pilot statistics). The fixed-value reading (each value of the pair
  separately) and the unconditional reading are not the proposition's.
* "The scoring trajectories are independent": conditional independence in the textbook form, the
  conditional probability of every finite intersection is the product. This is the
  characterisation of `iCondIndepFun` (`iCondIndepFun_iff`), stated directly so that no standard
  Borel hypothesis on `Ω` is needed.
* **Representation choice, not in the Lean statement**: the scoring trajectory of the path `r`
  (and its residual vector, a function of it) is modelled as `Φ(θ, S_r)`, a measurable function of
  the training and pilot randomness and of the path's own noise (its Brownian and Poisson
  increments and initial datum); `Φ` is arbitrary, so trajectories and residual vectors are both
  instances. That the trajectory has this form is the construction of the protocol: the rollout of
  `sec8_split_rollout` is a measurable function of the path's driver and of the frozen fields and
  law. The Lean model of the drivers carries one path per probability space, so the batch of `B`
  paths is modelled abstractly by `S`, and the identification is by inspection.
* The independence of the paths and of `θ` are hypotheses: they are the protocol's design (fresh
  scoring batch, disjoint from training and pilot), not consequences.

Witness: `Dissertation.Acceptance.B.sec8_split_condindep_hypotheses`: on `ℝ × ℝ²` with
`N(0, 1) ⊗ N(0, 1)^{⊗2}`, `θ = ω₁` (random, Gaussian), `S_r = ω₂(r)`, `Φ(t, y) = t + y`: the
measurability and both independence hypotheses hold.

Verdict: broader (every measurable `θ` and `Φ`), the printed claim being the instance
`θ = (trained parameters, ϱ^A)`, `Φ` the scoring rollout and its residual vector; with a
representation choice (the residual vector as `Φ(θ, S_r)`).

<!-- spec-review: Dissertation.PaperSpec.B.sec8_split_condindep ed839d34f480cba1b6c7aee9aca040e3 by=claude-author -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_split_condindep--claude-auditor--2026-10-19T03_58_04Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_split_condindep ed839d34f480cba1b6c7aee9aca040e3 by=claude-auditor -->

## Theorem 4.1, efficiency: `Dissertation.PaperSpec.B.thm_eff`

Manuscript (body.tex:607–617): "Let Assumption 2.3 hold. Whenever the system (3.1)–(3.2) admits a
solution `Θπ`, with `Dπ` measured against it, `Eπ ≤ C_eff Dπ` on *any* grid, with
`C_eff ≲ (1+T)²(1+L)²` depending only on the Lipschitz constant and the horizon."

Proposition: there are a function `C_eff` of `(L, T)` and a real `K` with
`C_eff(L, T) ≤ K (1 + T)² (1 + L)²` for `L, T ≥ 0`, both chosen before the model, such that on the
enlarged basis (`enlJoint 𝒢₀ D h𝒢₀`, any Lévy driver, any `𝒢₀` independent of it, any `n, m, d`),
for every `N ≥ 1` with `T / N > 0`, coefficients with (2.3) of the well-posedness paper
(`JointBorel`) and Assumption 2.3 (`Assumption23`) whose interior bound holds at the nodes `tᵢ`,
`i < N`, every exact discrete solution `Θπ` (`IsScheme`, `Follows C T`, `X₀ = ξ₀` a.s.) and every
candidate `Θ` (`HVecCand`): `Eπ(Θ) ≤ C_eff(L, T) Dπ(Θ; Θπ)`.

Correspondence:

* "Let Assumption 2.3 hold": `Assumption23` (with `L ≥ 0`, the interior bound `dt`-a.e. and the
  terminal bound), together with the standing joint Borel measurability of §2.3 (`JointBorel`).
  By Convention 3.1 the discrete results impose the interior bound at the nodes: here
  `LipInteriorAt` at `gridPt T N i`, `i < N`, the `lipschitz` field of `Convention31`. The
  monotone field of Convention 3.1 is not assumed, as the theorem does not assume Assumption 2.5.
* "Whenever the system admits a solution `Θπ`, with `Dπ` measured against it": every exact discrete
  solution with initial value `ξ₀`, quantified universally; existence is not asserted (it is
  Theorem 3.8). `ξ₀` is an arbitrary map `Ω → ℝⁿ`: Assumption 2.2 is not a hypothesis of the
  theorem; `ξ₀` enters `Eπ` through `r₀ˣ = X₀ − ξ₀`.
* "On any grid": every `N ≥ 1` with `τ = T / N > 0`, no mesh restriction and no monotonicity.
* "`C_eff ≲ (1+T)²(1+L)²` depending only on the Lipschitz constant and the horizon": `≲` is read as
  "at most an absolute constant times"; `C_eff` is a function of `(L, T)` and `K` a real, both
  quantified before the model, so neither depends on the dimensions, the mark space or the basis.
* `Eπ` and `Dπ` are Definitions 3.9 and 3.10 (`HVecCand.Epi`, `HVecCand.Dpi`, with `Θπ.cand` the
  solution read as a candidate), and the candidate class is `𝒮_π` (`HVecCand`), all reviewed in
  `definitions.md`.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses`: the linear benchmark of §8.1.1 at the
reported parameters (Tables `B:tab:setup`, `B:tab:certcard`): `n = m = d = 1`, one mark with
`ν(E) = 1` (`ν = δ₀`), `G = 1`, `ā = c̄ = Ḡ = 1/5` (so the coefficients depend on the law through
`E X`), `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2`, `T = 1`, with the initial datum `X₀ = ξ ~ 𝒩(0, 1)`,
`ℱ₀`-measurable for `𝒢₀ = σ(ξ)` independent of the driver. (2.3) of the well-posedness paper and
Assumptions 2.2–2.5 hold, Assumption 2.3 with `L = max(benchLip, benchLipT)`, and there is `N₀` such
that for every `N ≥ N₀` Convention 3.1 holds (so its `lipschitz` field, the node bound) and an exact
discrete solution with `X₀ = ξ` exists. So the hypotheses hold together on every grid with `N ≥ N₀`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.thm_eff ed839d34f480cba13dfd6b69be8cbd47 by=claude-author source=B:abstract@84c064a0521320eb59ee75f798dd959f8415bdecf1af84b0b44104103392cea5 source=B:discussion@281ab49077a4273e6d5d0b2fd7a21c778d2d466b3dddf09afad6d8beb330cb59 source=B:intro:equiv@78d4684c1a737e919a725a0a441541ad1c2868e76351d1e0e8e57540caba6185 source=B:sec4:eff-any-solution@cc71d18d80467e4f17cba53959fb799797dd86d973d674417cdd4a2051e136dc source=B:thm:eff@94d2d76b29d6eccfcb026de53f537382af4a0d255b2e20a58c4309dd1125b776 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.thm_eff--claude-auditor--2026-10-19T04_07_14Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.thm_eff ed839d34f480cba13dfd6b69be8cbd47 by=claude-auditor source=B:abstract@84c064a0521320eb59ee75f798dd959f8415bdecf1af84b0b44104103392cea5 source=B:discussion@281ab49077a4273e6d5d0b2fd7a21c778d2d466b3dddf09afad6d8beb330cb59 source=B:intro:equiv@78d4684c1a737e919a725a0a441541ad1c2868e76351d1e0e8e57540caba6185 source=B:sec4:eff-any-solution@cc71d18d80467e4f17cba53959fb799797dd86d973d674417cdd4a2051e136dc source=B:thm:eff@94d2d76b29d6eccfcb026de53f537382af4a0d255b2e20a58c4309dd1125b776 -->

## Theorem 4.2, reliability: `Dissertation.PaperSpec.B.thm_rel`

Manuscript (body.tex:619–627): "Let Assumptions 2.2–2.5 hold. There are `τ₀ > 0` and `C < ∞`,
depending only on `L, T, ‖G‖, c_G, α, β₁, β₂` and the rank case, such that `Dπ ≤ C Eπ` for every
`0 < τ < τ₀`."

Proposition: there are functions `τ₀` and `C` of `(L, T, ‖G‖, c_G, α, β₁, β₂)` and of the rank
case `compare m n`, chosen before the model, such that on the enlarged basis, for `n, m ≥ 1`,
`T > 0`, coefficients with initial datum `ξ₀` satisfying (2.3) of the well-posedness paper and
Assumptions 2.2–2.5 with constants `L, α, β₁, β₂` and coupling matrix `G`: `τ₀ > 0` at these data,
and for every `N ≥ 1` with `0 < T / N < τ₀` at which Convention 3.1 holds, every exact discrete
solution `Θπ` with initial value `ξ₀` and every candidate `Θ`: `Dπ(Θ; Θπ) ≤ C Eπ(Θ)`.

Correspondence:

* "Assumptions 2.2–2.5": `Assumption22` (`ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)` and the origin values),
  `Assumption23`, `G.rank = min m n` (Assumption 2.4, full rank), `Assumption25` (the terminal and
  interior inequalities and the admissible constants), with the standing measurability (2.3) of the
  well-posedness paper; by Convention 3.1, `Convention31` at the nodes of the grid in question (the
  interior conditions of Assumptions 2.3 and 2.5 at `tᵢ`, `i < N`).
* Convention 3.1 is read with the constants of Assumptions 2.3 and 2.5 at the nodes; the reasons,
  and what a reading with separate node constants would change, are in the review of
  `Convention31` in `definitions.md`. This is a disagreement about the manuscript's meaning
  resolved for the printed reading.
* "Depending only on `L, T, ‖G‖, c_G, α, β₁, β₂` and the rank case": `τ₀` and `C` are functions of
  these, quantified before everything else; `‖G‖` is the operator norm (`‖GX G‖`) and
  `c_G = s_min(G)⁻²` (`(sMin G ^ 2)⁻¹`), as in Assumption 2.4. The rank case is read as the three
  cases of the stability proof (Appendix A, "Rank closure": `n > m`, `m > n`, `n = m`), the values
  of `compare m n`; a coarser dependence is a special case.
* "There are `τ₀ > 0`": the positivity is asserted at the data of every model satisfying the
  hypotheses; the functions are not required to be positive at data that occur in no model.
* "For every `0 < τ < τ₀`": every `N ≥ 1` with `0 < T / N < τ₀`, strict as printed.
* "`Dπ ≤ C Eπ`": `Dπ` is defined against "the exact discrete solution", which exists and is unique
  on fine grids by Theorem 3.8; the proposition quantifies over every exact discrete solution with
  initial value `ξ₀` and does not assert existence (the witness exhibits one).
* **Reading, not printed in the theorem**: `n, m ≥ 1` and `T > 0`. The horizon of the standing
  setting is positive, and Assumption 2.4 (`s_min(G) > 0`, `c_G = s_min(G)⁻²`) presupposes a
  nonempty `G`.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses` (see Theorem 4.1): the benchmark satisfies
(2.3) of the well-posedness paper and Assumptions 2.2–2.5 with `G = 1` (`rank 1 = min 1 1`), and on
every grid with `N ≥ N₀` Convention 3.1 and an exact discrete solution with `X₀ = x₀`; as `τ₀ > 0`,
some such grid has `1 / N < τ₀`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.thm_rel ed839d34f480cba1ba8e926dcb072fe4 by=claude-author source=B:thm:rel@44006ad674db4a5478ac327e23b99c1b48bcdb1840ec0989459d23179c5a9aaa -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.thm_rel--claude-auditor--2026-10-19T04_09_21Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.thm_rel ed839d34f480cba1ba8e926dcb072fe4 by=claude-auditor source=B:thm:rel@44006ad674db4a5478ac327e23b99c1b48bcdb1840ec0989459d23179c5a9aaa -->

## Theorem 4.3, the discrete two-sided estimate: `Dissertation.PaperSpec.B.thm_discrete`

Manuscript (body.tex:629–638): "Under Assumptions 2.2–2.5 and Convention 3.1, for `τ < τ₀`,
`c Eπ ≤ Dπ ≤ C Eπ`, `c := C_eff⁻¹`, with `C_eff` from Theorem 4.1 and `τ₀, C` from Theorem 4.2."
Remark 4.4 (body.tex:645–652): "The constants `c, C` of Theorem 4.3 depend only on the structural
quantities `L, T, ‖G‖, c_G, α, β₁, β₂` and the rank case; the proof introduces no *explicit*
factor depending on `n`, `m`, `d`, the total mass `ν(E)`, or a finite mark parametrisation. ..."

Proposition: there are a function `C_eff` of `(L, T)` and a real `K` with
`0 < C_eff(L, T) ≤ K (1 + T)² (1 + L)²` for `L, T ≥ 0`, and functions `τ₀`, `C` as in
`thm_rel`, all chosen before the model, such that under the hypotheses of `thm_rel`: `τ₀ > 0` at
the data, and for every `N ≥ 1` with `0 < T / N < τ₀` at which Convention 3.1 holds, every exact
discrete solution `Θπ` with initial value `ξ₀` and every candidate `Θ`:
`C_eff(L, T)⁻¹ Eπ ≤ Dπ ≤ C Eπ`.

Correspondence:

* The hypotheses, the grid, `Θπ` and the rank case are read as in `thm_rel`, including the
  reading `n, m ≥ 1`, `T > 0`.
* "`c := C_eff⁻¹` with `C_eff` from Theorem 4.1": a positive function `C_eff` of `(L, T)` with the
  growth bound of Theorem 4.1, and the lower bound with its inverse. The proposition states the
  properties of `C_eff` that Theorem 4.1 gives (dependence on `(L, T)` only, the growth bound)
  rather than referring to the witness of `thm_eff`, which a closed proposition cannot do; the
  positivity makes `c = C_eff⁻¹` a positive constant, which the printed inverse presupposes.
* "`τ₀, C` from Theorem 4.2": functions of the same data as in `thm_rel`.
* Remark 4.4: the constants `c, C` and `τ₀` are quantified before `n`, `m`, `d`, the mark space,
  `ν` and the basis, as functions of the structural quantities and the rank case only, so no
  factor of `n`, `m`, `d`, `ν(E)` or a mark parametrisation can enter them. This is the
  mathematical content of the remark, recorded by its scope `part-of B:thm:discrete`; the rest of
  the remark is about the proof ("introduces no explicit factor") and about the structural
  quantities possibly depending on the dimension, which is no further claim.
* At `7bff188a` Remark 4.4 is deleted, and the order rests on the theorems as printed there:
  Theorem 4.1 (`body.tex:610–620`) gives `C_eff ≲ (1 + T)²(1 + L)²` "depending only on the
  Lipschitz constant and the horizon", Theorem 4.2 (`body.tex:622–630`) gives `τ₀` and `C`
  "depending only on `L, T, ‖G‖, c_G, α, β₁, β₂` and the rank case", and Theorem 4.3
  (`body.tex:632–641`) takes `c := C_eff⁻¹` and `τ₀, C` from them. "Depending only on" these
  quantities is the quantification of `C_eff`, `τ₀` and `C` as functions of them, before `n`, `m`,
  `d`, the mark space, `ν`, the basis and the model, which is the order of the proposition.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses` (see Theorem 4.2).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.thm_discrete ed839d34f480cba14b3c39ccc83a92d1 by=claude-author source=B:abstract@84c064a0521320eb59ee75f798dd959f8415bdecf1af84b0b44104103392cea5 source=B:eq:intro-equiv@78d4684c1a737e919a725a0a441541ad1c2868e76351d1e0e8e57540caba6185 source=B:intro:equiv@78d4684c1a737e919a725a0a441541ad1c2868e76351d1e0e8e57540caba6185 source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:thm:discrete@9e77474ed78a6e48d7f91bb37632e894820592f3c5674b16f484b7e6c5d4e7db -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.thm_discrete--claude-auditor--2026-10-19T04_09_17Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.thm_discrete ed839d34f480cba14b3c39ccc83a92d1 by=claude-auditor source=B:abstract@84c064a0521320eb59ee75f798dd959f8415bdecf1af84b0b44104103392cea5 source=B:eq:intro-equiv@78d4684c1a737e919a725a0a441541ad1c2868e76351d1e0e8e57540caba6185 source=B:intro:equiv@78d4684c1a737e919a725a0a441541ad1c2868e76351d1e0e8e57540caba6185 source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:thm:discrete@9e77474ed78a6e48d7f91bb37632e894820592f3c5674b16f484b7e6c5d4e7db -->

## Corollary 3.6, initial-datum stability and uniqueness: `Dissertation.PaperSpec.B.cor_uniq`

Manuscript (body.tex:532–541): "Under Assumptions 2.2–2.5, let `Θπ` be the exact discrete solution
and `Θ'` another discrete solution of (3.1)–(3.2), with initial datum `X'₀` possibly different
from `X₀π`. Then, for all `τ < τ_stab`, `‖Θπ − Θ'‖²_{𝒮π} ≤ C_stab E|δX₀|²`. In particular, for a
fixed forward datum `ξ₀`, the discrete solution is unique."

Proposition: there are functions `τ_stab`, `C_stab` of `(L, T, ‖G‖, c_G, α, β₁, β₂)` and the rank
case `compare m n`, chosen before the model, such that under the hypotheses of `thm_rel`
(including the reading `n, m ≥ 1`, `T > 0`): `τ_stab > 0` at the data, and for every `N ≥ 1` with
`0 < T / N < τ_stab` at which Convention 3.1 holds, every exact discrete solution `Θπ` with
initial value `ξ₀` and every exact discrete solution `Θ'` (any initial value):
`Dπ(Θπ; Θ') ≤ C_stab ∑ₐ E|X₀,ₐπ − X'₀,ₐ|²`, and if `X'₀ = ξ₀` a.s., then `X`, `Y`, `Z` (the
Brownian and jump integrands together) and `M` of `Θ'` and `Θπ` agree a.s. at every node.

Correspondence:

* "`τ_stab`, `C_stab`" are those of Proposition 3.5, "depending only on `L, T, ‖G‖, c_G, α, β₁, β₂`
  and the rank case": functions of these, quantified first, as in `thm_rel`.
* "`‖Θπ − Θ'‖²_{𝒮π}`": the squared norm of §3.2,
  `max E|X|² + max E|Y|² + ∑ τ (E|Z|²_F + E‖U‖²) + max E|M|²`, which the paper notes equals
  the version with `E|M_N|²` for `M ∈ 𝓜π`; this is `HVecCand.Dpi` (Definition 3.10) of the
  candidate of `Θπ` against that of `Θ'`, reviewed in `definitions.md`.
* "Another discrete solution with initial datum `X'₀` possibly different": an exact discrete
  solution (`IsScheme`, `Follows C T`) with no condition on `X'₀`.
* "For a fixed forward datum `ξ₀`, the discrete solution is unique": a second solution with
  `X'₀ = ξ₀` a.s. agrees with `Θπ` a.s. in all components at every node; equality in `𝒮π`.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses` (the benchmark; `Θ'` may be taken to be the
exact discrete solution itself).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.cor_uniq ed839d34f480cba1d7a7ae680a41a45b by=claude-author source=B:cor:uniq@bdfe726d7094b7b6f3877a2f1d8618a0eb8646843739e71069d977ad15def471 -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.cor_uniq--claude-auditor--2026-10-19T04_09_22Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.cor_uniq ed839d34f480cba1d7a7ae680a41a45b by=claude-auditor source=B:cor:uniq@bdfe726d7094b7b6f3877a2f1d8618a0eb8646843739e71069d977ad15def471 -->

## Proposition 3.7, existence by continuation: `Dissertation.PaperSpec.B.prop_wp_exist`

Manuscript (body.tex:548–552): "Under Assumptions 2.2–2.5 there is `τ₀ > 0` such that for every
grid with `τ < τ₀` the discrete Euler scheme (3.1)–(3.2) admits at least one solution
`Θπ ∈ 𝒮π`."

Proposition: under the hypotheses of `thm_rel` (with the reading `n, m ≥ 1`, `T > 0`) there is
`τ₀ > 0` such that for every `N ≥ 1` with `0 < T / N < τ₀` at which Convention 3.1 holds there is
an exact discrete solution (`IsScheme`, `Follows C T`) with `X₀ = ξ₀` a.s.

Correspondence:

* "There is `τ₀ > 0`": no dependence is printed, so `τ₀` is chosen after the model, the weakest
  reading. (The proof gives `τ₀ = wpMesh`, a function of the structural data.)
* The scheme (3.1) includes `X₀ = ξ₀`; read almost surely.
* `Θπ ∈ 𝒮π`: an `HVecTuple` is adapted and square integrable with an admissible `M`.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.prop_wp_exist ed839d34f480cba14f8c2a46fb7c48bd by=claude-author source=B:app:wp@8d7e1e685da05af6f015ca304efdba0a941721d7a50d0ba88d1a5d6b02417c04 source=B:prop:wp-exist@df04d817ae6b45c588f859a130cc0394ff8524879521dafe40b38a111ab79f2a -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.prop_wp_exist--claude-auditor--2026-10-19T04_09_20Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.prop_wp_exist ed839d34f480cba14f8c2a46fb7c48bd by=claude-auditor source=B:app:wp@8d7e1e685da05af6f015ca304efdba0a941721d7a50d0ba88d1a5d6b02417c04 source=B:prop:wp-exist@df04d817ae6b45c588f859a130cc0394ff8524879521dafe40b38a111ab79f2a -->

## Theorem 3.8, discrete well-posedness: `Dissertation.PaperSpec.B.thm_wp`

Manuscript (body.tex:557–562): "Under Assumptions 2.2–2.5 and Convention 3.1, there is `τ₀ > 0`
such that for every `τ < τ₀` the discrete Euler scheme (3.1)–(3.2) admits a unique solution
`Θπ ∈ 𝒮π`."

Proposition: as `prop_wp_exist`, and every exact discrete solution with `X₀ = ξ₀` a.s. agrees
with the solution a.s. in `X`, `Y`, `Z` and `M` at every node.

Correspondence:

* Existence as in Proposition 3.7; `τ₀` chosen after the model.
* "Unique": uniqueness among exact discrete solutions with the same initial datum, up to almost
  sure agreement of all components (equality in `𝒮π`), as in Corollary 3.6.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.thm_wp ed839d34f480cba132fb50dc9bc70e42 by=claude-author source=B:thm:wp@3d73bb7b14fa260bc492fc13666774d59273f26f67dafcff5ae48b6aef7b8a6a -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.thm_wp--claude-auditor--2026-10-19T04_09_21Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.thm_wp ed839d34f480cba132fb50dc9bc70e42 by=claude-auditor source=B:thm:wp@3d73bb7b14fa260bc492fc13666774d59273f26f67dafcff5ae48b6aef7b8a6a -->

## Proposition 3.5, coefficient-perturbation stability: `Dissertation.PaperSpec.B.prop_pert`

Manuscript (body.tex:492–527): `Θ' ∈ 𝒮π` solves the perturbed scheme (3.3)–(3.4) with
`ℱ_{tᵢ}`-measurable square-integrable data `χᵢ, γᵢ, ηᵢ, φᵢ` and `ζ ∈ L²(Ω, ℱ_T; ℝᵐ)`, the
coefficients and laws evaluated along `Θ'`; `δ` compares `Θπ` and `Θ'`;
`𝒫 = ∑ᵢ τ E[|χᵢ|² + |γᵢ|²_F + ‖ηᵢ‖² + |φᵢ|²]`. "Under Assumptions 2.2–2.5, let `Θπ` be the exact
discrete solution and `Θ'` the perturbed tuple of (3.3)–(3.4). There are `τ_stab > 0` and
`C_stab < ∞`, depending only on `L, T, ‖G‖, c_G, α, β₁, β₂` and the rank case, such that for all
`τ < τ_stab`, (3.5)
`max E|δXᵢ|² + max E|δYᵢ|² + ∑ τ E|δZᵢ|²_F + ∑ τ E‖δUᵢ‖² + E|δM_N|²
  ≤ C_stab (E|δX₀|² + E|ζ|² + 𝒫)`."

Proposition: functions `τ_stab`, `C_stab` of `(L, T, ‖G‖, c_G, α, β₁, β₂)` and `compare m n`,
chosen first; under the hypotheses of `thm_rel` (with the reading `n, m ≥ 1`, `T > 0`):
`τ_stab > 0` at the data, and for every `N ≥ 1` with `0 < T / N < τ_stab` at which Convention 3.1
holds, every exact discrete solution `Θπ` with initial value `ξ₀`, all perturbation data `pert`
(`HVecPert`) and every `Θ'` (`HVecTuple`) with `Θ'.IsPerturbedScheme pert` and `Θ'.Follows C T`:
`Dπ(Θπ; Θ') ≤ C_stab (∑ₐ E|δX₀,ₐ|² + ∑_c E|ζ_c|² + ∑ᵢ (T/N) (∑ₐ E|χ_{a,i}|² + ∑ₐ E‖γ_{a,i}‖²
+ ∑_c E|φ_{c,i}|²))`.

Correspondence:

* The left side of (3.5) is `HVecCand.Dpi` of the candidates (Definition 3.10), with the
  separate maxima of `δX` and `δY`, `∑ τ E(|δZ|²_F + ‖δU‖²)` and `E|δM_N|²`, as in Corollary 3.6.
* The perturbed scheme and the data: `HVecPert` and `HVecTuple.IsPerturbedScheme`, reviewed in
  `definitions.md` (Paper B: the perturbed scheme). `∑ₐ E‖γ_{a,i}‖²` is
  `E|γᵢ|²_F + E‖ηᵢ‖²_{L²(ν)}` (the integrand space is `ℝᵈ ⊕₂ L²(ν)`), so the right side is
  `C_stab (E|δX₀|² + E|ζ|² + 𝒫)` written out.
* "The coefficients and law `μ'ᵢ` are evaluated along `Θ'`": `Θ'.Follows C T`.
* "`Θ' ∈ 𝒮π`": `Θ'` is an `HVecTuple` (adapted, square integrable, admissible `M`). The initial
  value `X'₀` is not constrained; `E|δX₀|²` measures it.
* Constants, the grid, Convention 3.1 and the rank case: as in `thm_rel` (Convention 3.1 with the
  constants of the assumptions, see `Convention31` in `definitions.md`).

Witness: `Dissertation.Acceptance.B.sec4_hypotheses` (see Theorem 4.1): on every grid with
`N ≥ N₀` the benchmark's exact discrete solution also solves the scheme perturbed by zero data
(`IsScheme.isPerturbedScheme_zero`), so `Θ' = Θπ`, `pert = 0` meets the hypotheses. The witness
does not exhibit nonzero data; tuples perturbed by nonzero data are the scheme-following tuples of
candidates (`HVecTuple.aux_isPerturbedScheme`), used in the proof of Theorem 4.2.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.prop_pert ed839d34f480cba18eb33eeb03382caa by=claude-author source=B:prop:pert@83da049bf74b949694e862f35fc2f0d7c543ba836eb7173324720d1fbcb96fce -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.prop_pert--claude-auditor--2026-10-19T04_09_22Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.prop_pert ed839d34f480cba18eb33eeb03382caa by=claude-auditor source=B:prop:pert@83da049bf74b949694e862f35fc2f0d7c543ba836eb7173324720d1fbcb96fce -->

## Lemma 2.6, law coupling: `Dissertation.PaperSpec.B.lem_law`

Manuscript (body.tex:310–318): "For `(Θ, μ), (Θ', μ') ∈ 𝒟_t`,
`W₂(μ, μ')² ≤ E[|δX|² + |δY|² + |δZ|²_F + ‖δU‖²]`, and likewise `W₂(ρ, ρ')² ≤ E|δX_T|²` for the
induced terminal laws."

Proposition: `PaperSpec.A.eq_coupling ∧ PaperSpec.A.eq_couplingT`, the coupling bounds (2.8) and
(2.9) of the well-posedness paper.

Correspondence: an element `(Θ, μ)` of `𝒟_t` has `μ = Law(Θ)` (Definition 2.1), so the tuple
bound is (2.8) of the well-posedness paper for the square-integrable tuples `Θ, Θ'` (the Hilbert
norm of `H` is the sum of the four channel norms squared), and the terminal bound is (2.9) of the
well-posedness paper for `X_T, X'_T`. Both propositions are reviewed in `A.md`; the Paper B lemma
restates them. They are stated for square-integrable tuples on every probability space and mark
space, without the `ℱ_t`-measurability of `𝒟_t`; the lemma is their instance at
`Θ, Θ' ∈ L²(Ω, ℱ_t; H)` on the standing basis.

Witness: none needed: the only hypotheses are square integrability and measurability, met by any
constant tuple.

Verdict: broader (square-integrable tuples, not only those of `𝒟_t`), the printed lemma being its
instance at the pairs of `𝒟_t`.

<!-- spec-review: Dissertation.PaperSpec.B.lem_law ed839d34f480cba1d352ea3823cc7998 by=claude-author source=B:lem:law@3cb9ae615d4b9a97799a8416fbbd39ef60af6f6d85e5c666c75510eaea9cc871 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.lem_law--claude-auditor--2026-10-19T04_00_01Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.lem_law ed839d34f480cba1d352ea3823cc7998 by=claude-auditor source=B:lem:law@3cb9ae615d4b9a97799a8416fbbd39ef60af6f6d85e5c666c75510eaea9cc871 -->

## §2.1, the enlarged basis: `Dissertation.PaperSpec.B.sec2_prp_enlargement`

Manuscript (body.tex:133–144): the mark space is "σ-finite, countably generated ..., so that
`L²(ν; ℝᵐ)` is separable"; "The filtration generated by `W` and `N` has the Brownian–Poisson
predictable representation property ...; independence of `ℱ₀` preserves this property under the
initial enlargement."

Proposition: `PaperSpec.A.sec2_separable ∧ PaperSpec.A.sec2_prp`, the separability of `L²(ν)`
for a σ-finite countably generated `ν` and the predictable representation on the initially
enlarged filtration, as stated and reviewed for the well-posedness paper (`A.md`), whose §2 the
passage restates.

Correspondence: `sec2_prp` has two clauses: for `d ≥ 1`, `T > 0`, every real martingale `M` of
`enlJoint 𝒢₀ D h𝒢₀` with `M_t ∈ L²` for every `t` is represented on `[0, T]` by a predictable pair
`(Z, U)` of finite energy (`RepresentsMart`), and any two representing pairs agree up to null sets
(their differences have zero energy). The passage names the property without listing its parts;
the uniqueness clause, which the isometries of the two integrals give, is read as part of it, and
"independence of `ℱ₀` preserves this property" is read for both clauses. Read as existence alone,
the property is implied by the proposition, which then states more under the same hypotheses. A
vector martingale is represented coordinatewise.

Verdict: faithful (the representation property with its uniqueness clause).

<!-- spec-review: Dissertation.PaperSpec.B.sec2_prp_enlargement ed839d34f480cba1b6422aaa82b20e0a by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec2_prp_enlargement--claude-auditor--2026-10-19T03_55_10Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec2_prp_enlargement ed839d34f480cba1b6422aaa82b20e0a by=claude-auditor -->

## §2, the additive-jump branch: `Dissertation.PaperSpec.B.sec2_additive_branch`

Manuscript (body.tex:305–308): "On the `β₁ > 0` branch, `h` must be `U`-dissipative. When
`ν ≠ 0`, models with additive jump coefficients `h = h(t, x, e)` therefore use the `G`-injective
branch `m ≥ n`, `α, β₂ > 0` [CWPpaper, Remark 2.10]."

Proposition: `PaperSpec.A.rem_beta1_dich`: for `ν ≠ 0`, `G` of full rank and Assumption 2.5,
the jump pairing is `U`-dissipative with constant `β₁` on inputs that differ in `U` only; a jump
coefficient depending on `t` and `x` only forces `β₁ = 0`, `n ≤ m`, `α, β₂ > 0`; and `m < n`
forces `β₁ > 0` and excludes such coefficients.

Correspondence: the sentence cites Remark 2.10 of the well-posedness paper, which states the
dichotomy for `ν ≠ 0` and records separately that at `ν = 0` an additive jump coefficient allows
`β₁ > 0` (`A.rem_beta1_zero`). The sentence carries the restriction `ν ≠ 0`, the hypothesis of the
proposition. At `ef0fbc02` it did not, and the proposition followed the cited remark; the
corrected sentence states that reading.

Witness: `Dissertation.Acceptance.A.rem_affine_hypotheses` (the hypotheses of the Paper A
statement, reviewed in `A.md`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec2_additive_branch ed839d34f480cba1581c31ede68987d9 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec2_additive_branch--claude-auditor--2026-10-19T04_00_03Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec2_additive_branch ed839d34f480cba1581c31ede68987d9 by=claude-auditor -->

## §2, the reduction without jumps: `Dissertation.PaperSpec.B.sec2_nojump_pairing`

Manuscript (body.tex:305–306): "When the jump component is absent, Assumption 2.5 reduces to the
monotonicity hypothesis of [RSZ] (H.1(1))."

Proposition: for `ν = 0`, every `G`, coefficients, time, pair of points and laws, the integrand
`pairing27` of (2.7) of the well-posedness paper equals `⟨δb, GᵀδY⟩ + ⟨δσ, GᵀδZ⟩_F + ⟨−δf, GδX⟩`.

Correspondence: with no jump component the jump term `∫_E ⟨δh(e), GᵀδU(e)⟩ ν(de)` vanishes, and
the remaining pairing is the Brownian monotonicity functional of RSZ (H.1(1)); the right-hand
side of (2.7) of the well-posedness paper keeps `‖GᵀδU‖²_{L²(ν)} = 0`. The identification with RSZ's
hypothesis is by inspection of the cited source (not formalised); the formal content is the
vanishing of the jump term.

Witness: none needed (no hypotheses).

Verdict: faithful (the citation's form is read by inspection).

<!-- spec-review: Dissertation.PaperSpec.B.sec2_nojump_pairing ed839d34f480cba1e11793c0ba46bcd6 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec2_nojump_pairing--claude-auditor--2026-10-19T03_54_42Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec2_nojump_pairing ed839d34f480cba1e11793c0ba46bcd6 by=claude-auditor -->

## Lemma A.1, square-case admissibility: `Dissertation.PaperSpec.B.lem_rankdich`

Manuscript (appendices.tex:200–207): "For nonnegative coercivity constants with `α + β₁ > 0` and
`β₁ + β₂ > 0`, either `β₁ > 0` (the `Gᵀ`-branch) or else `β₁ = 0` and then `α > 0` and `β₂ > 0`
(the `G`-branch). A strictly positive coercivity floor is therefore available in each branch:
`β₁` in Case A, `min(α, β₂)` in Case B."

Proposition: for `α, β₁, β₂ ≥ 0` with `α + β₁ > 0`, `β₁ + β₂ > 0`: `β₁ > 0`, or `β₁ = 0` with
`α, β₂ > 0` and `min(α, β₂) > 0`; and `max(β₁, min(α, β₂)) > 0`, the floor `μ⋆` of the square case.

Witness: `Dissertation.Acceptance.B.lem_rankdich_hypotheses` (`α = β₁ = β₂ = 1`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.lem_rankdich ed839d34f480cba1d454fa7ae9fcb024 by=claude-author source=B:lem:rankdich@35313bff8f72e0046dc1db55f3301a4223124312d53ac44763a5740b5c051c5c -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.lem_rankdich--claude-auditor--2026-10-19T04_00_02Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.lem_rankdich ed839d34f480cba1d454fa7ae9fcb024 by=claude-auditor source=B:lem:rankdich@35313bff8f72e0046dc1db55f3301a4223124312d53ac44763a5740b5c051c5c -->

## Appendix A.1, the coercivity floor `μ⋆`: `Dissertation.PaperSpec.B.app_rank_floor`

Manuscript (`paper/appendices.tex:196–199`, the rank closure): "By Assumption 2.4, `G*` is
injective when `n>m` and `G` is injective when `m>n`, and Assumption 2.5 then supplies `β₁>0` in
the first case (Case A) and `α,β₂>0` in the second (Case B). At `m=n` both are injective and either
branch is admissible." (`paper/appendices.tex:208–218`, after Lemma A.1): "At `n=m` the estimate is
run through the branch with the larger available coercivity floor, and we set
`μ⋆ := β₁` (`n>m`, Case A), `min{α,β₂}` (`m>n`, Case B), `max{β₁, min{α,β₂}}` (`n=m`). In
particular, Case B is invoked only with `α>0`, so its factor `c_G α⁻¹` is well defined."

Reading of the passages: `μ⋆` is defined by the rank regime of `G ∈ ℝ^{m×n}`, as the display
prints it; its positivity is what the proof uses (`C_abs` and `C_stab` depend on `μ⋆⁻¹`, lines 255
and 266) and what the rank closure and Lemma A.1 supply ("a strictly positive coercivity floor is
therefore available in each branch"). "Case B is invoked" is read as "the floor `min{α, β₂}` is the
one in use": when `m > n`, and when `n = m` and the `G`-branch floor `min{α, β₂}` is at least the
`G*`-branch floor `β₁` ("the branch with the larger available coercivity floor"; at a tie either
branch may run, and `α > 0` holds then too). The names Case A and Case B carry three meanings in
Appendix A.1 (the rank regimes here, the branches `β₁ > 0` and `β₁ = 0` in Lemma A.1, and
"`n ≥ m`, `β₁ > 0`" and "`m ≥ n`, `α, β₂ > 0`" at lines 220 and 232; see the note of
`B:app:rank-closure` and the manuscript issue drafted with this batch). The proposition uses the
rank regimes of the `μ⋆` display, and its conclusions hold under every reading: for `n > m` and
`m > n` they are the rank fields of Assumption 2.5, and for `n = m` the floor of Lemma A.1.

Proposition: for `n, m ∈ ℕ` and reals `α, β₁, β₂` with `α, β₁, β₂ ≥ 0`, `α + β₁ > 0`,
`β₁ + β₂ > 0`, `β₁ > 0` if `m < n` and `α, β₂ > 0` if `m > n`:
`0 < (if m < n then β₁ else if n < m then min α β₂ else max β₁ (min α β₂))`, `n < m → 0 < α`, and
`n = m → β₁ ≤ min α β₂ → 0 < α`.

Correspondence:

* The hypotheses are the constant pattern of Assumption 2.5 (`body.tex` lines 298–302: "`α, β₁, β₂ ≥ 0`,
  `α + β₁ > 0`, `β₁ + β₂ > 0`, with `β₁ > 0` if `m < n` and `α, β₂ > 0` if `m > n`"), stated on
  the constants alone (the monotonicity inequalities do not enter the floor).
* The `if` is the display of `μ⋆`: `β₁` for `n > m`, `min{α, β₂}` for `m > n`, the `max` for
  `n = m`; its positivity is "a strictly positive coercivity floor is available" in each case.
* "Case B is invoked only with `α > 0`" is the last two conjuncts: for `m > n`, and for `n = m`
  when the floor in use is `min{α, β₂}`.
* `c_G α⁻¹` "well defined" is `α ≠ 0`, implied by `α > 0`; the stability constants themselves are
  not part of this proposition (they are those of `prop_pert`).

Witness: `Dissertation.Acceptance.B.app_rank_floor_hypotheses`: the hypotheses hold at
`α = β₁ = β₂ = 1` (Table 10's rank row) in the rank regimes `(n, m) = (2, 1), (2, 2), (1, 2)` of
§9.1.2, and at the square-case constants `α = 0.7`, `β₁ = 0`, `β₂ = 0.8` of the inventory benchmark
(Appendix D, `n = m = 1`), where `β₁ ≤ min{α, β₂}`, so the floor `min{α, β₂}` is the one in use.

Verdict: faithful, with the recorded reading of "Case B is invoked" and of the case names.

<!-- spec-review: Dissertation.PaperSpec.B.app_rank_floor ed839d34f480cba1dbe292bc88ca3149 by=claude-author source=B:app:rank-closure@71c1b2a9e946ed308b62ee1c469298c6a7e3e9d6635e2effab5b051fcf4ed736 source=B:app:rank-floor@beb5cf947bc9e78723967922824b245708f96914a2065bf2d50284401cbd0518 -->

## Appendix A.1, the rank cases: `Dissertation.PaperSpec.B.app_rank_cases`

Manuscript (`paper/appendices.tex:196–200` at `7bff188a`, the rank closure): "By Assumption 2.4,
`G*` is injective when `n>m` and `G` is injective when `m>n`, and Assumption 2.5 then supplies
`β₁>0` when `n>m` and `α,β₂>0` when `m>n`. We write Case A for `n≥m` with `β₁>0` (`G*` injective)
and Case B for `m≥n` with `α,β₂>0` (`G` injective); at `n=m` Lemma A.1 shows that at least one of
them applies."

Reading of the passage: it defines the two cases of the stability proof and asserts that they
cover every rank regime: for `n > m` Case A holds (Assumption 2.4 gives `G*` injective, Assumption
2.5 gives `β₁ > 0`), for `m > n` Case B holds, and for `n = m` the dichotomy of Lemma A.1 (`β₁ > 0`,
or `β₁ = 0` with `α, β₂ > 0`) gives one of them, `G` and `G*` both being injective. The parentheses
"(`G*` injective)" and "(`G` injective)" are read as part of the cases: for `G` of full rank they
hold whenever `n ≥ m`, respectively `m ≥ n` (Assumption 2.4), and the two estimates use them
("Then `|v|² ≤ c_G|G*v|²`", "Then `|x|² ≤ c_G|Gx|²`", lines 221 and 233). "At least one" is a
disjunction: at `n = m` with `β₁ > 0` and `α, β₂ > 0` both cases hold, and the proof then runs the
one with the larger floor (`B:app:rank-floor`).

Proposition: for `m, n ≥ 1`, `G ∈ ℝ^{m×n}` with `rank G = min(m, n)` and reals `α, β₁, β₂` with
`α, β₁, β₂ ≥ 0`, `α + β₁ > 0`, `β₁ + β₂ > 0`, `β₁ > 0` if `m < n` and `α, β₂ > 0` if `n < m`: the
adjoint `G*` of `x ↦ Gx` (`GX G`, on Euclidean space) is injective if `m < n`; `x ↦ Gx` is injective
if `n < m`; and either `m ≤ n`, `β₁ > 0` and `G*` injective, or `n ≤ m`, `α > 0`, `β₂ > 0` and `G`
injective.

Correspondence:

* "By Assumption 2.4, `G*` is injective when `n>m` and `G` is injective when `m>n`": the first two
  conjuncts, from the full rank of `G` (`G.rank = min m n`, the assumption of Assumption 2.4);
  `G*` is `ContinuousLinearMap.adjoint (GX G)`, the map `y ↦ Gᵀy`, as in `ass_G`.
* "Assumption 2.5 then supplies `β₁>0` when `n>m` and `α,β₂>0` when `m>n`": the hypotheses, the
  constant pattern of Assumption 2.5 (`body.tex` lines 301–305), stated on the constants alone as
  in `app_rank_floor`; the monotonicity inequalities do not enter the cases.
* Case A and Case B: the two disjuncts, each with its rank condition (`m ≤ n` is `n ≥ m`), its
  signs and the injectivity of its parenthesis.
* "at `n=m` Lemma A.1 shows that at least one of them applies": the disjunction at `m = n`. The
  proposition states it in every rank regime; for `n ≠ m` it is the first sentence of the passage.

Witness: `Dissertation.Acceptance.B.app_rank_cases_hypotheses`: the hypotheses hold for the
rank-case matrices of Table 10's rank row, `G = (1 1/2)` (`m = 1 < n = 2`),
`G = ((1, 0.3), (0.2, 1))` (`m = n = 2`) and `G = (1, 1/2)ᵀ` (`m = 2 > n = 1`), each of full rank
(`tab_certcard_rank_geometry`), at `α = β₁ = β₂ = 1`, and at `G = 1` (`m = n = 1`) with the
constants `α = 0.7`, `β₁ = 0`, `β₂ = 0.8` of the inventory benchmark of Appendix D, where only
Case B holds. The rank-case matrices are not printed in the manuscript (see the note of
`B:ssec:rank`); they serve here as instances, the proposition holding for every full-rank `G`.

Verdict: faithful, with the recorded reading of the parentheses and of "at least one".

<!-- spec-review: Dissertation.PaperSpec.B.app_rank_cases ed839d34f480cba1d1377e9d4fd88263 by=claude-author source=B:app:rank-closure@9e06f0b3d8e2cdbd22471d9f18412dcf7471b3e72f215bb46b0e936c11227071 -->

## Appendix A.3(iii), iterating Lemma A.2: `Dissertation.PaperSpec.B.app_wp_finite_continuation`

Manuscript (`paper/appendices.tex:678–680`): "Iterating Lemma A.2 from `E₀` in steps of `c⋆`
reaches `E₁` in `⌈1/c⋆⌉` steps, proving Proposition 3.7 with `τ₀ = τ_wp`."

Proposition: for every `c > 0` and every property `WP` of the parameter `λ` with `WP 0` and the
step `WP λ → WP (λ + c')` for every `λ ∈ [0, 1]` and `c' ∈ (0, min(c, 1 − λ)]`: `WP 1`;
`WP (λᵢ)` at `λᵢ = min(1, ic)` for every `i ≤ K = ⌈1/c⌉`; the steps `λ_{i+1} − λᵢ`, `i < K`,
lie in `(0, c]`; and `λ_K = 1`.

Correspondence:

* `WP λ` stands for "`E_λ` is well posed in `𝒮_π` for every square-integrable adapted source",
  the property Lemma A.2 transports; `WP 0` is step (ii); the step hypothesis is Lemma A.2 with
  `c = c⋆` (for every `c ∈ (0, min(c⋆, 1 − λ₀)]`). The proposition holds for every such `WP`: it
  is the iteration itself, and the printed claim is its instance at the homotopy, which the
  witness exhibits.
* "In `⌈1/c⋆⌉` steps" is `K = ⌈1/c⌉` with the levels `λᵢ`, each step admissible for Lemma A.2,
  and `λ_K = 1`; "reaches `E₁`" is `WP 1`. Proposition 3.7 with `τ₀ = τ_wp` is `app_wp_tau_wp`.

Witness: `Dissertation.Acceptance.B.app_wp_finite_continuation_hypotheses`: on the instance of
`sec4_hypotheses` (the linear benchmark, `T = 1`), on a grid of `N` steps, with `WP λ` the
well-posedness `GridWP` of the level `C_λ = (1 − λ) C_lin + λ C`: `GridWP` holds at `λ = 0`, and
for some `c⋆ > 0` the continuation step holds at every `λ ∈ [0, 1]`.

Verdict: broader (every step size and property), the printed iteration being its instance at the
well-posedness of the homotopy levels.

<!-- spec-review: Dissertation.PaperSpec.B.app_wp_finite_continuation ed839d34f480cba1eb70df0815c207ec by=claude-author -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.app_wp_finite_continuation--claude-auditor--2026-10-19T08_05_52Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_wp_finite_continuation ed839d34f480cba1eb70df0815c207ec by=claude-auditor -->

## Appendix A.3, the threshold `τ_wp` of Proposition 3.7: `Dissertation.PaperSpec.B.app_wp_tau_wp`

Manuscript (`paper/appendices.tex:405–428, 587–591, 678–680`): step (i), "Proposition 3.5 holds
for every `E_λ`, uniformly in `λ`, with `L` replaced by `L'` and `α` by `α_*`; write `τ*_stab`
for the resulting threshold", with `L' = max{L, β₁‖G‖, β₂‖G‖, ‖G‖}` and `α_* = min{1, α}`;
"Collecting the three restrictions met so far, take `τ < τ_wp := min{τ*_stab,
1/(‖G‖√(β₁β₂)), 1}`, the middle entry read as `+∞` when `β₁β₂ = 0`"; and "... proving
Proposition 3.7 with `τ₀ = τ_wp`".

The proof of Lemma A.2 (`appendices.tex:637–641`) applies Proposition 3.5 "to the solutions driven
by `s¹` and `s²`. Its proof uses only their difference equations, so neither tuple need solve the
unperturbed scheme; the perturbation data are `s¹ − s²`", and calls `K*_stab` "the source-to-`𝒮_π`
norm Lipschitz constant from Proposition 3.5".

Proposition: (i) there are functions `τ_stab`, `C_stab` of `(L, T, ‖G‖, c_G, α, β₁, β₂)` and the
rank case with `TwoSourceStability` (reviewed in `definitions.md`: the stability bound of
Proposition 3.5 between two tuples of the perturbed scheme, the data entering as their difference);
and (ii) for every such pair: under the hypotheses of Proposition 3.7 (as in `prop_wp_exist`), with
`L'` as printed, `τ*_stab = τ_stab(L', T, ‖G‖, c_G, min(1, α), β₁, β₂)` at the rank case of `G`,
and `τ_wp` as printed, `τ_wp > 0`, and for every `N ≥ 1` with `0 < T / N < τ_wp` at which
Convention 3.1 holds the scheme has an exact discrete solution with initial value `ξ₀`.

Correspondence:

* "The resulting threshold" is read as a threshold of the stability argument of Proposition 3.5 in
  the form in which Lemma A.2 uses it: between two solutions with sources, with the source
  difference as data. That is `TwoSourceStability`. Proposition 3.5 gives `τ_stab` only through
  its proof (`min{1/(4C_abs), 1/(2C_θ)}` with `C_abs` unspecified), so the threshold is not a
  printed formula; (ii) holds for every threshold with the two-source property, the paper's among
  them, and (i) says that one exists. The printed one-source form would not do: it bounds only an
  exact solution against one perturbation and holds trivially where the scheme has no solution, so
  a threshold valid for it carries no information about solvability.
* `τ_wp` is the printed minimum, the `+∞` reading at `β₁β₂ = 0` being `min{τ*_stab, 1}`;
  `τ_wp > 0` uses `‖G‖ > 0` (`G` of full rank, `n, m ≥ 1`).
* The homotopy systems `E_λ` satisfy the standing assumptions with `L'`, `α_*`, `β₁`, `β₂`, `G`
  ("step (i)"), so the two-source property applies to them at these constants; the iteration of
  Lemma A.2 that proves (ii) is `app_wp_finite_continuation`.
* "Proving Proposition 3.7 with `τ₀ = τ_wp`" is (ii), with Convention 3.1 on the grid as in
  `prop_wp_exist`.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses`: the linear benchmark at the reported
parameters (`T = 1`, one mark, `X₀ ∼ N(0, 1)`) satisfies (2.3) of the well-posedness paper and
Assumptions 2.2–2.5, and Convention 3.1 on every grid of `N ≥ N₀` steps; (i) supplies the pair
`τ_stab`, `C_stab` of the hypothesis of (ii).

Verdict: faithful with representation choices (the threshold of Proposition 3.5 read in its
two-source form, as Lemma A.2 uses it; every such threshold).

<!-- spec-review: Dissertation.PaperSpec.B.app_wp_tau_wp ed839d34f480cba14684f4eeae589cd8 by=claude-author source=B:app:wp@8d7e1e685da05af6f015ca304efdba0a941721d7a50d0ba88d1a5d6b02417c04 -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.app_wp_tau_wp--claude-auditor--2026-10-19T09_30_30Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_wp_tau_wp ed839d34f480cba14684f4eeae589cd8 by=claude-auditor source=B:app:wp@8d7e1e685da05af6f015ca304efdba0a941721d7a50d0ba88d1a5d6b02417c04 -->

## §8.1.6, the NIG profile: `Dissertation.PaperSpec.B.sec8_nig_profile`

Manuscript (body.tex:1493–1496): "`(a₁, a₂, a₃, a₄) = (1, 0.7, 0.4, 0)/√1.65` ... The fourth type
has zero driving coefficient and provides the off-profile perturbation direction."

Proposition: with `aⱼ` these coefficients, `∑ aⱼ² = 1` and `a₄ = 0` (index `3` from `0`).

Correspondence: the profile is normalised in `L²(ν)` since the `qⱼ` are orthonormal
(`sec8_nig_types`), and the fourth coefficient vanishes. The normalisation is implicit in the
printed `√1.65`.

Witness: none needed (no hypotheses).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_profile ed839d34f480cba1781c836086231d35 by=claude-author source=B:ssec:nigmark@43fcf2bb1427c3444e556ae982fb7d87ee7b8bdf5b421c04c8a4b99baf5d6572 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_nig_profile--claude-auditor--2026-10-19T03_41_26Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_profile ed839d34f480cba1781c836086231d35 by=claude-auditor source=B:ssec:nigmark@43fcf2bb1427c3444e556ae982fb7d87ee7b8bdf5b421c04c8a4b99baf5d6572 -->

## Appendix D.2, the reported inventory constants: `Dissertation.PaperSpec.B.app_inventory_reported_constants`

Manuscript (appendices.tex:1097–1106): "the reliability estimate uses the `G`-injective branch of
Lemma A.1, whose coercivity floor `min(α, β₂)` is independent of `β₁`. ... The canonical
parameters give `β₂ = min{1.0, 0.8} = 0.8` and `α = min{0.9, 0.7} = 0.7`."

Proposition: `min(1, 4/5) = 4/5`, `min(9/10, 7/10) = 7/10`, the floor `min(α, β₂) = min(7/10, 4/5)
= 7/10`, and `G = 1` acts injectively.

Correspondence: the two printed minima, the coercivity floor of the `G`-injective branch at these
values, and the injectivity of `G = 1` that the branch requires. The proposition is closed
arithmetic on the canonical parameters `(Q, Q̄, Q_T, Q̄_T) = (1.0, 0.8, 0.9, 0.7)`; it does not
mention the model. The link to the inventory benchmark is `app_inventory_admissible`, which for
positive costs gives Assumption 2.5 with `G = 1`, `α = min(Q_T, Q̄_T)`, `β₁ = 0` and
`β₂ = min(Q, Q̄)`, so that at the canonical parameters its constants are the numbers computed
here; the use of the floor `min(α, β₂)` in the `G`-injective branch is Lemma A.1
(`lem_rankdich`).

Verdict: faithful (the arithmetic; the model is in `app_inventory_admissible`).

<!-- spec-review: Dissertation.PaperSpec.B.app_inventory_reported_constants ed839d34f480cba1dee16c1e3a413685 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.app_inventory_reported_constants--claude-auditor--2026-10-19T03_44_57Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_inventory_reported_constants ed839d34f480cba1dee16c1e3a413685 by=claude-auditor -->

## §8.2.4, the optimal feedback: `Dissertation.PaperSpec.B.sec8_inventory_hamiltonian`

Manuscript (body.tex:1680–1682): "The mean-field Pontryagin principle gives the optimal feedback
`u⋆ = −R⁻¹Yₜ`. With the adjoint normalised as `pₜ = 2Yₜ`, the corresponding Hamiltonian system
is ..."

Proposition: for `R > 0`, `R u² + 2y u − (R(−y/R)² + 2y(−y/R)) = R(u + y/R)²`, and
`R u² + 2y u` attains its minimum exactly at `u = −y/R`.

Correspondence: the control part of the Hamiltonian of `J` (no factor `1/2`, as printed) is
`R u² + p u` with `p = 2y`; its unique minimiser is the printed `u⋆ = −R⁻¹ y`. The optimality of
`u⋆` for `J` itself is `sec8_inventory_optimality`.

Witness: `Dissertation.Acceptance.B.sec8_inventory_hamiltonian_hypotheses` (`R = 1`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_hamiltonian ed839d34f480cba144a73b67f846b44f by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_inventory_hamiltonian--claude-auditor--2026-10-19T04_00_00Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_hamiltonian ed839d34f480cba144a73b67f846b44f by=claude-auditor -->

## §2, one exceptional set of times: `Dissertation.PaperSpec.B.sec2_single_null_set`

Manuscript (body.tex:226–227): "For each interior condition stated `dt`-a.e., there is a single
null set of times outside which the condition holds for every admissible pair in `𝒟_t`."

Proposition: under Assumptions 2.3 (constant `L`) and 2.5 (`G, α, β₁, β₂`), there is a measurable
Lebesgue-null set `S` such that for every `t ∈ [0, T]` outside `S` both interior conditions,
`LipInteriorAt` and `Mono27At`, hold at `t` for all pairs of diagonal inputs.

Correspondence: the interior halves of Assumptions 2.3 and 2.5 are stated with the order
`a.e. t, ∀ (Θ, μ), (Θ', μ') ∈ 𝒟_t`, so each already has one exceptional set for all inputs; the
proposition records that one measurable null set serves both conditions at once. The opposite
order, a null set depending on the pair, is not what the assumptions say and is not used.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses` (both assumptions at the Gaussian benchmark).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec2_single_null_set ed839d34f480cba14cdad4bfa5d19c6d by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec2_single_null_set--claude-auditor--2026-10-19T04_06_47Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec2_single_null_set ed839d34f480cba14cdad4bfa5d19c6d by=claude-auditor -->

## §8.1.1, the exact martingale of the affine benchmark: `Dissertation.PaperSpec.B.sec8_affine_M_zero`

Manuscript (body.tex:1217–1219): "Since `Ŷ_{i+1} = P_{i+1} X̂_{i+1} + p_{i+1}` with deterministic
`P_{i+1}, p_{i+1}`, the centred one-step increment of `Ŷ` is a linear combination of `ΔWᵢ` and
`ΔÑᵢ`, so the Kunita–Watanabe remainder vanishes and `M̂ ≡ 0`."

Proposition: on the enlarged basis, for `n, m ≥ 1`, `T > 0`, every grid, every coefficient choice
of the linear benchmark with `β₁, β₂ ≥ 0`, and every exact discrete solution `Θπ` following the
benchmark coefficients, `M_{c,k} = 0` almost surely for every backward coordinate `c` and node `k`.

Correspondence: the affine form `Ŷ = P X̂ + p` is derived inside the proof (the matrix Riccati
recursion of §8.1.1), not assumed. The proposition covers every exact solution, so it holds
whichever solution the scheme selects.

Witness: `Dissertation.Acceptance.B.sec8_Mmode_hypotheses` (an exact solution of the benchmark at
`β₁ = β₂ = 1`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_affine_M_zero ed839d34f480cba19b8931e000e72074 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_affine_M_zero--claude-auditor--2026-10-19T04_10_55Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_affine_M_zero ed839d34f480cba19b8931e000e72074 by=claude-auditor -->

## §8.1.1, the M-mode: `Dissertation.PaperSpec.B.sec8_Mmode`

Manuscript (body.tex:1219–1220): "Perturbing only that channel therefore gives
`Dπ = Eπ = E|M̃_N|²`. Hence the `M`-mode has effectivity `1` for every benchmark with an affine
exact solution".

Proposition: for any coefficients `C`, every exact discrete solution `Θπ` following `C` whose
martingale vanishes almost surely, and every candidate `Θ` with the states and integrands of
`Θπ`, `Dπ(Θ) = Eπ(Θ) = ∑_c E|M_{c,N}|²`, with the estimator's initial datum the exact solution's
initial value.

Correspondence: "perturbing only that channel" is a candidate equal to `Θπ` in `X, Y, Z` (the
integrand `Z` carries both the Brownian and the jump channel); `M̃_N` is then the candidate's own
terminal martingale, since the exact one vanishes. The proposition is broader than the printed
claim: it needs only `M̂ ≡ 0`, not the benchmark coefficients; with `sec8_affine_M_zero` it gives
the printed claim for the benchmark.

Witness: `Dissertation.Acceptance.B.sec8_Mmode_hypotheses` (a candidate with positive terminal
martingale energy, so both sides are positive).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_Mmode ed839d34f480cba1026340017fe80a3e by=claude-author source=B:sec8:Mmode@e42baaa205ae91eb95c1edcd66b92e11356bd4d61f43f602eed7fcd62bdafcda -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_Mmode--claude-auditor--2026-10-19T04_10_31Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_Mmode ed839d34f480cba1026340017fe80a3e by=claude-auditor source=B:sec8:Mmode@e42baaa205ae91eb95c1edcd66b92e11356bd4d61f43f602eed7fcd62bdafcda -->

## §8.1.1, no reliability constant below one: `Dissertation.PaperSpec.B.sec8_reliability_ge_one`

Manuscript (body.tex:1218–1222): "Hence the `M`-mode has effectivity `1` for every benchmark with
an affine exact solution, and no reliability constant `C` in [the estimate of Theorem 4.3] can be
smaller than `1`." (The Discussion at `9d76681b` has no sentence on calibrated reliability
constants; the claim is this one.)

Proposition: on the enlarged basis, for `n, m, d ≥ 1`, `T > 0`, every grid, any coefficients `C`
and every exact discrete solution `Θπ` following `C`, every `K` with `Dπ(Θ) ≤ K Eπ(Θ)` for all
candidates `Θ` satisfies `K ≥ 1`.

Correspondence: the reliability constant of Theorem 4.3 is a `K` valid for every candidate; the
proposition shows each such `K` is at least `1`. It is broader than the printed claim: it holds
for any coefficients and every exact discrete solution, not only for the benchmarks with an affine
exact solution, because the perturbing martingale `δM_k = ∑_{i<k} ((ΔWᵢ¹)² − τ)` has positive
energy on every grid; the printed claim is its instance at those benchmarks. The hypothesis
`d ≥ 1` supplies the Brownian component; the paper's benchmarks have `d = 1`.

Witness: `Dissertation.Acceptance.B.sec8_Mmode_hypotheses` (at the benchmark of Theorems 4.1–4.3,
the constant of Theorem 4.2 bounds `Dπ` by `K Eπ` for every candidate).

Verdict: broader (any coefficients and exact discrete solution), the printed claim being its
instance at the benchmarks with an affine exact solution.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_reliability_ge_one ed839d34f480cba1559ef862438cd5de by=claude-author source=B:sec8:Mmode@e42baaa205ae91eb95c1edcd66b92e11356bd4d61f43f602eed7fcd62bdafcda -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_reliability_ge_one--claude-auditor--2026-10-19T04_10_16Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_reliability_ge_one ed839d34f480cba1559ef862438cd5de by=claude-auditor source=B:sec8:Mmode@e42baaa205ae91eb95c1edcd66b92e11356bd4d61f43f602eed7fcd62bdafcda -->

## Remark D.3 and §8.1.2, the 4×4 certificate gives Assumption 2.5: `Dissertation.PaperSpec.B.fulllaw_certificate_assumption25`

Manuscript (appendices.tex:1142–1144): "The direct construction of Remark D.2 extends to the
full-tuple benchmark of Section 8.1.2"; (body.tex:1311–1313): "Assumption 2.5 again holds
directly: the resulting `4 × 4` dissipation matrix is given explicitly in Remark D.3".

Proposition: for any finite mark measure with `ν(E) > 0`, `β₁, β₂ > 0` and any couplings
`λ_X, λ_Y, λ_Z, λ_U`, if the printed `4 × 4` matrix at `c_G = 1` is positive definite, then there
are `b₁, b₂ > 0` such that the full-tuple-law coefficients satisfy Assumption 2.5 with `G = 1`,
`α = 1` and constants `b₁, b₂`, for every filtration, probability and horizon.

Correspondence: Assumption 2.5 is the actual structure (terminal inequality, interior inequality
(2.7) of the well-posedness paper for almost every `t` and all diagonal inputs, admissible
constants), for the coefficients of §8.1.2 as `correctedFullTupleCoeffs`; the matrix is
`fulllawDissipation` as printed. The manuscript does not name the constants; the proposition asserts
that positive ones exist, which is what "Assumption 2.5 holds" requires. The numerical floor at the
Table 6 values is `rem_fulllaw_dissipation_min_corr`.

Witness: `Dissertation.Acceptance.B.fulllaw_certificate_assumption25_hypotheses` (the matrix is
positive definite at the Table 6 values on the single-mark space).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.fulllaw_certificate_assumption25 ed839d34f480cba160a20413c59c1448 by=claude-author source=B:rem:fulllaw-dissipation@1f0a1502721e19a55ffa094d1de0a8c8480fe8c4ffc6c947ca029484bb5318ca source=B:ssec:fulllaw-setup@546d9e5d96a5510387900e18b6355aa167bbbae683636e7f6820920651e4800b -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.fulllaw_certificate_assumption25--claude-auditor--2026-10-19T04_06_37Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.fulllaw_certificate_assumption25 ed839d34f480cba160a20413c59c1448 by=claude-auditor source=B:rem:fulllaw-dissipation@1f0a1502721e19a55ffa094d1de0a8c8480fe8c4ffc6c947ca029484bb5318ca source=B:ssec:fulllaw-setup@546d9e5d96a5510387900e18b6355aa167bbbae683636e7f6820920651e4800b -->

## Appendix A.3, the scalar Riccati map: `Dissertation.PaperSpec.B.app_wp_scalar_map`

Manuscript (appendices.tex:467–472): "The scalar iteration `x ↦ (x + β₂τσ_k)/(1 + β₁τσ_k x)` is
increasing on `[0, ∞)` precisely when `β₁β₂τ²σ_k² ≤ 1`. Under that condition it also leaves
`[0, K_P]` invariant, the map lying below the identity above its fixed point `√(β₂/β₁) ≤ K_P`".

Proposition: for `β₁, β₂, σ ≥ 0` and `τ > 0`, the map is monotone on `[0, ∞)` if and only if
`β₁β₂τ²σ² ≤ 1`; and for every `K ≥ 0` with `β₂ ≤ β₁K²`, under the same condition the map sends
`[0, K]` into itself.

Correspondence: "increasing" is read as monotone (non-decreasing); at `β₁β₂τ²σ² = 1` the map is
constant, so strict increase holds only below the threshold, and the printed "precisely when"
holds for the monotone reading. The invariance is stated for every `K` with `β₂ ≤ β₁K²`, which
is the printed `K ≥ √(β₂/β₁)` for `β₁ > 0`; it covers the `β₁ > 0` branch of `K_P`. For `β₁ = 0`
and `β₂ > 0` the map `x ↦ x + β₂τσ` leaves no bounded interval invariant, so the printed
invariance of `[0, K_P]` cannot be meant there; that branch of the `K_P` bound is
`app_wp_scalar_riccati`, by summation.

Witness: `Dissertation.Acceptance.B.app_wp_scalar_map_hypotheses` (`β₁ = β₂ = σ = 1`,
`τ = 1/10`).

Verdict: faithful, with the reading of the invariance recorded above.

<!-- spec-review: Dissertation.PaperSpec.B.app_wp_scalar_map ed839d34f480cba1a02f4417108ce698 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.app_wp_scalar_map--claude-auditor--2026-10-19T04_00_02Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_wp_scalar_map ed839d34f480cba1a02f4417108ce698 by=claude-auditor -->

## Appendix A.3, the scalar Riccati recursion: `Dissertation.PaperSpec.B.app_wp_scalar_riccati`

Manuscript (appendices.tex:444–472): the recursion `d_i = (d_{i+1} + β₂τσ_k)/(1 + β₁τσ_k d_{i+1})`,
`d_N = σ_k`; "along a zero singular value ... `d ≡ 0`"; "Backward induction preserves `d_i ≥ 0`
... the denominator at least `1`"; under `τ‖G‖√(β₁β₂) ≤ 1`, `sup d_i ≤ K_P`, with
`K_P = max{‖G‖, √(β₂/β₁)}` for `β₁ > 0` and `(1 + β₂T)‖G‖` for `β₁ = 0`.

Proposition: for `β₁, β₂, σ ≥ 0`, `T > 0`, every `N ≥ 1` and every `r` solving the recursion with
`τ = T/N` from `r_N = σ`: `r ≥ 0`; every denominator is at least `1`; `σ = 0` gives `r ≡ 0`; and
under `τσ√(β₁β₂) ≤ 1`, `r_k ≤ max{σ, √(β₂/β₁)}` for `β₁ > 0` and `r_k ≤ (1 + β₂T)σ` otherwise.

Correspondence: the proposition is the statement in one singular direction `σ = σ_k`, with `σ`
in place of `‖G‖`; since `σ_k ≤ ‖G‖`, its mesh condition is implied by the printed one and its
bound gives the printed `K_P`. The matrix statement is `app_wp_matrix_riccati`.

Witness: `Dissertation.Acceptance.B.app_wp_scalar_riccati_hypotheses` (`β₁ = β₂ = σ = T = 1`,
the recursion on every grid).

Verdict: broader (one singular direction `σ ≥ 0` with the weaker mesh condition `τσ√(β₁β₂) ≤ 1`
and a bound by `σ` in place of `‖G‖`), the printed recursion being its instance at each singular
value `σ = σ_k ≤ ‖G‖` of `G`, where it gives the printed `K_P`.

<!-- spec-review: Dissertation.PaperSpec.B.app_wp_scalar_riccati ed839d34f480cba10a4f4896ece68b28 by=claude-author -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.app_wp_scalar_riccati--claude-auditor--2026-10-19T04_00_03Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_wp_scalar_riccati ed839d34f480cba10a4f4896ece68b28 by=claude-auditor -->

## Appendix A.3, the matrix Riccati recursion: `Dissertation.PaperSpec.B.app_wp_matrix_riccati`

Manuscript (appendices.tex:432–466): `P_N = G`, `P_i = (I + β₁τP_{i+1}Gᵀ)⁻¹(P_{i+1} + β₂τG)`;
"`I + β₁τP_{i+1}Gᵀ` ... has eigenvalues `1 + β₁τσ_k d_{i+1} ≥ 1`, and the inverted block exists
unconditionally"; under `τ‖G‖√(β₁β₂) ≤ 1`, `sup_i ‖P_i‖ ≤ K_P`, independent of `τ` and `N`.

Proposition: for any `G ∈ ℝ^{m×n}`, `β₁, β₂ ≥ 0`, `T > 0` and `N ≥ 1` (`τ = T/N`) there is a
sequence `P` with `P_N = G` satisfying the printed recursion, with `P_{i+1}Gᵀ` positive
semidefinite, `I + β₁τP_{i+1}Gᵀ` positive definite with every real eigenvalue at least `1`, and,
under `τ‖G‖√(β₁β₂) ≤ 1`, `‖P_k‖ ≤ K_P` in the operator norm at every node.

Correspondence: the recursion is stated with the matrix inverse of Lean, which is the true inverse
because the block is positive definite; the proposition asserts existence of the recursion's
solution with these properties, which is the printed "exists unconditionally" and the bound. All
rank cases are covered (`m, n` arbitrary).

Witness: `Dissertation.Acceptance.B.app_wp_matrix_riccati_hypotheses` (`β₁ = β₂ = T = 1`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.app_wp_matrix_riccati ed839d34f480cba196fb0dc9c9c36e1a by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.app_wp_matrix_riccati--claude-auditor--2026-10-19T03_53_41Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_wp_matrix_riccati ed839d34f480cba196fb0dc9c9c36e1a by=claude-auditor -->

## §8.1.1, the projector `G⁺G`: `Dissertation.PaperSpec.B.sec8_benchmark_projector`

Manuscript (body.tex:1180–1181): "Here `G⁺` is the Moore–Penrose pseudoinverse, so `G⁺G` is the
orthogonal projector onto `(ker G)^⊥`, and every mean-field coupling factors through `G`."

Proposition: for every `G ∈ ℝ^{m×n}`, `kerPerpProj G` (the orthogonal projection onto
`(ker G)^⊥`, which is `G⁺G`) is idempotent and self-adjoint, has norm at most one with
`G(G⁺G x) = Gx`, and `Gx = Gy` implies `G⁺Gx = G⁺Gy`.

Correspondence: idempotent and self-adjoint is "orthogonal projector"; the last two clauses are
"factors through `G`": `G⁺G x` depends on `x` only through `Gx`. The identification of
`kerPerpProj G` with `G⁺G` is its definition (`definitions.md`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_benchmark_projector ed839d34f480cba1d332c7c401689026 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_benchmark_projector--claude-auditor--2026-10-19T04_00_02Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_benchmark_projector ed839d34f480cba1d332c7c401689026 by=claude-auditor -->

## §8.1.1, the state-law specialisation: `Dissertation.PaperSpec.B.sec8_benchmark_state_law`

Manuscript (`paper/body.tex:1183–1185`): "The mean field enters only through the state mean
`EX ∈ ℝⁿ`, so this benchmark is the *state-law* specialisation of §2.3." The benchmark is the
display of lines 1172–1177 (`b = ā G⁺G EX − β₁ G*Y`, `σ = σ₀ − β₁ G*Z`, `h(e) = h₀ − β₁ G*U(e)`,
`f = β₂ GX + c̄ G EX`, `g = GX + Ḡ G EX`), and the state-law case of §2.3 is "recovered by
restricting the interior law argument to `Law(X_s)`" (lines 189–190).

Proposition: for every mark space with a σ-finite measure `ν`, dimensions `n, m, d`, coupling
`G ∈ ℝ^{m×n}`, scalars `ā, c̄, Ḡ, β₁, β₂`, diffusion floor `σ₀` and jump floor `h₀ ∈ L²(ν; ℝⁿ)`,
`benchCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀ = ofStateLaw b σ h f g` with the state-law coefficients
`b(t, θ, ρ) = ā G⁺G 𝔟(ρ) − β₁ Gᵀ y`, `σ(t, θ, ρ) = σ₀ − β₁ G_Zᵀ z`, `h(t, θ, ρ) = h₀ − β₁ G_Uᵀ u`,
`f(t, θ, ρ) = β₂ G x + c̄ G 𝔟(ρ)`, `g(x, ρ) = G x + Ḡ G 𝔟(ρ)`, `𝔟(ρ)` the barycentre of the state
law `ρ ∈ P₂(ℝⁿ)` and `G⁺G` the projection `kerPerpProj G`.

Correspondence:

* "This benchmark is the state-law specialisation of §2.3" is the equation
  `benchCoeffs = ofStateLaw (…)`: `ofStateLaw` is the restriction of §2.3, whose interior
  coefficients read a law `μ` on the tuple space at its `X`-marginal `μ^X` (`margX`), and whose
  terminal datum is the state-law one; `sec2_state_law_eval` and `sec2_state_law_marginal` say
  that along a square-integrable tuple `Θ` this is the law of its state.
* "The mean field enters only through the state mean `EX ∈ ℝⁿ`" is the form of the state-law
  coefficients: each reads `ρ` only through `𝔟(ρ)`, which along a state `X` is `EX`
  (`barycentre_lawP2`); the identity behind the equation is `m_X(μ) = 𝔟(μ^X)`, the state mean of a
  tuple law being the barycentre of its `X`-marginal.
* The coefficients are those of `benchCoeffs` (read at lines 1171–1178 in
  `B:sec8:benchmark-coefficients`), with `h₀ ∈ L²(ν; ℝⁿ)`, which covers the constant floor of a
  single mark. The proposition holds for every value of the parameters, so the printed benchmark
  is its instance; it has no hypothesis beyond the standing type-class instances (σ-finiteness and
  a countably generated mark space, as in §2.1).

Witness: none needed (no hypotheses).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_benchmark_state_law ed839d34f480cba16b30aa5739e675ae by=claude-author source=B:sec8:linear-benchmark@76fef5c1b5d8b46d18700f67b9c14aaac995133bd10f40fdc2aa9a675b68b3d2 -->

## Appendix D.2, the inventory pairing: `Dissertation.PaperSpec.B.app_inventory_pairing`

Manuscript (appendices.tex:1075–1094): with `δb = −κδX − ā x̄ − δY/R` and
`−δf = κδY + ā ȳ − Q(δX − x̄) − Q̄ x̄`, "both the `κ`-terms and the `ā`-terms cancel" and
`E[⟨δb, δY⟩ + ⟨−δf, δX⟩] = −Q E|δX − x̄|² − R⁻¹ E|δY − ȳ|² − Q̄ x̄² − R⁻¹ ȳ²`.

Proposition: for square-integrable real `x, y` on a probability space with means `m_x, m_y` and
any reals `κ, ā, R, Q, Q̄`, the expectation of the printed pairing equals the printed right-hand
side.

Correspondence: the scalar case `n = 1` of the printed computation, with `x = δX`, `y = δY` and
the law-consistent means; the identity holds for every `R`, the printed sign conclusions needing
`R, Q, Q̄ > 0` (Appendix D.2's cost positivity, used in `app_inventory_admissible`).

Witness: `Dissertation.Acceptance.B.app_inventory_pairing_hypotheses` (a standard Gaussian is
square integrable).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.app_inventory_pairing ed839d34f480cba153320cf01165ca13 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.app_inventory_pairing--claude-auditor--2026-10-19T04_00_03Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_inventory_pairing ed839d34f480cba153320cf01165ca13 by=claude-auditor -->

## Appendix D.2, additive noise forces `β₁ = 0`: `Dissertation.PaperSpec.B.app_inventory_beta1_forced`

Manuscript (appendices.tex:1096): "The additive noise leaves no `δZ, δU` on the left, so
`β₁ = 0` is forced"; (body.tex:1698–1700): "the model lies in the `β₁ = 0`, `G`-injective branch
of Assumption 2.5".

Proposition: for `n, d ≥ 1` and `T > 0`, if the inventory coefficients satisfy Assumption 2.5
with `G = 1` and some `α, β₁, β₂`, then `β₁ = 0`.

Correspondence: "forced" is read as: no `β₁ > 0` is possible; the proposition proves it at every
filtration, horizon and mark measure (including `ν = 0`), testing (2.7) of the well-posedness paper
at two deterministic inputs differing only in `Z`. The hypothesis `d ≥ 1` is needed: with no
Brownian component the `Z` channel is empty.

Witness: `Dissertation.Acceptance.B.app_inventory_beta1_forced_hypotheses` (Assumption 2.5 holds
with `β₁ = 0` at the reported costs).

Verdict: broader (every `n, d ≥ 1`, filtration, horizon, mark measure and cost parameters), the
printed claim being its instance at the scalar benchmark `n = m = d = 1` on the enlarged basis.

<!-- spec-review: Dissertation.PaperSpec.B.app_inventory_beta1_forced ed839d34f480cba101e70609778e5312 by=claude-author -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.app_inventory_beta1_forced--claude-auditor--2026-10-19T04_08_15Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_inventory_beta1_forced ed839d34f480cba101e70609778e5312 by=claude-auditor -->

## Table 10, the rank row: `Dissertation.PaperSpec.B.tab_certcard_rank_geometry`

Manuscript (appendices.tex:1045–1061, Table 10): the row "rank `m < n, m = n, m > n`" with
`β₁ = β₂ = 1`, `α = 1`, `ā = c̄ = Ḡ = 0.15`, Assumption 2.5 "yes"; (appendices.tex:1125–1131,
Remark D.2): the determinant condition `(β₂ + c̄)β₁ > ā²c_G/4`, "each benchmark setting is checked
against it with its own `c_G`"; (appendices.tex:1133–1134): "the vector rank-deficient cases
(`c_G = s_min(G)⁻²`) follow from the same determinant condition".

Proposition: for `G_wide = [1, 1/2]`, `G_square = [[1, 3/10], [1/5, 1]]` and
`G_tall = [1; 1/2]`, the ranks are `1, 2, 1` (full) and each satisfies
`(3/20)² s_min(G)⁻² / 4 < (1 + 3/20) · 1`.

The three matrices are not in the manuscript. It prints neither them nor their `s_min(G)` or
`c_G`; they come from the paper's benchmark code, `make_case` in `mvfbsdej/benchmarks/vector.py`
(lines 21–29) of the manuscript's repository at `9d76681b`, and a manuscript issue asks for them
to be printed. The proposition is therefore a statement about matrices a reader of the paper
cannot check against the text.

Correspondence: the determinant condition at the row's `β₁ = β₂ = 1` and `ā = c̄ = 0.15` is
`(3/20)² c_G / 4 < (1 + 3/20) · 1`; the couplings enter it through `ā²` and `c̄`, and `Ḡ` enters
only the terminal inequality, which holds with `α = 1` for `Ḡ ≥ 0` (Remark D.2). The manuscript
does not print the matrices; they are the matrices of the experiments,
`mvfbsdej/benchmarks/vector.py:21–29` at the pinned commit, recorded here as the reading of the
row. `c_G = s_min(G)⁻²` as in Assumption 2.4. The remaining assumptions for these matrices are
`rem_joint_admiss`.

The printed couplings now agree with the experiments' code, which runs the rank cases with the
coupling scale `mv = 0.15` (`BASE`, line 6); at `ef0fbc02` the row printed `0.2`. The condition
holds with a wide margin for these matrices (`c_G = 0.8, 1.77…, 0.8` against `c_G < 204` at
`0.15`).

Witness: none needed; the proposition has no hypotheses.

Verdict: faithful to the printed row, with the matrices taken from the experiments' code.

<!-- spec-review: Dissertation.PaperSpec.B.tab_certcard_rank_geometry ed839d34f480cba171fd5d659394b304 by=claude-author source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 source=B:subsec:benchmark-protocol@d02c8cfa2fc33556e8d1ddb7a5c100701f4bd4c4a770b1f33b7fd6e3cc20206f source=B:tab:certcard@b25b53f535c7e40635e9500717b093d547e8d1fafff0293a1f0ad35e28720197 -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.tab_certcard_rank_geometry--claude-auditor--2026-10-19T23_45_05Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.tab_certcard_rank_geometry ed839d34f480cba171fd5d659394b304 by=claude-auditor source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 source=B:subsec:benchmark-protocol@d02c8cfa2fc33556e8d1ddb7a5c100701f4bd4c4a770b1f33b7fd6e3cc20206f source=B:tab:certcard@b25b53f535c7e40635e9500717b093d547e8d1fafff0293a1f0ad35e28720197 -->

## §9.1.6, the second moments of the increments: `Dissertation.PaperSpec.B.sec9_second_moments`

Manuscript (body.tex:1949–1953): "The `L²(ν)` isometry of Definition 3.3 makes the direct jump
contributions to `Eπ` and `Dπ` depend only on the driver's second moments over the feature span."

Proposition: for grid drivers `D, D'` with the same step and node σ-algebras and integrands
`U, U'` equal in `L²`: `⟨IᵢUᵢ, IᵢVᵢ⟩ = τ⟨Uᵢ, Vᵢ⟩`; for every set of steps,
`‖∑ IᵢUᵢ‖² = τ ∑ ‖Uᵢ‖²`; and that energy is the same for `D'`.

Correspondence:

* The direct jump contributions to `Eπ` are energies of sums of increments `‖∑ᵢ Iᵢ Uᵢ‖²` (the
  integrand terms of the cumulative residuals); the proposition shows that they are
  `τ ∑ᵢ ‖Uᵢ‖²`, determined by the step and the integrands, so two drivers with the same step and
  node σ-algebras give the same values, which is the printed dependence "only on the driver's
  second moments". The jump term of `Dπ`, `∑ᵢ τ E‖δUᵢ‖²_{L²(ν)}`, contains no increment: it does not
  depend on the driver at all, so for it the printed sentence holds trivially and the proposition
  has nothing to add.
* The drivers `D, D'` are any `HGridDrivers` on a common integrand space (broader); the printed
  claim concerns the Lévy, covariance-completed and NIG increments, instances whose second moments
  are `sec9_nig_second_moments` and the infinite-mark statements.

Witness: `Dissertation.Acceptance.B.sec9_second_moments_hypotheses` (grid drivers of a Lévy
driver, with `D' = D`, `U' = U`).

Verdict: broader (any two grid drivers with the same step and node σ-algebras), the printed claim
being its instance at the Lévy, covariance-completed and NIG increments; the `Dπ` half of the
sentence holds without the proposition.

<!-- spec-review: Dissertation.PaperSpec.B.sec9_second_moments ed839d34f480cba1bc8998ef7522cd77 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.sec9_second_moments--claude-auditor--2026-10-19T03_57_35Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec9_second_moments ed839d34f480cba1bc8998ef7522cd77 by=claude-auditor -->

## §9.1.7, quadratic scaling at matched error: `Dissertation.PaperSpec.B.sec9_matched_scaling`

Manuscript (`paper/body.tex:1974–1993`, §9.1.7 "Channel sensitivity at matched discrete error"):
each perturbation direction is scaled by `ε = (d / D̂π(1))^{1/2}` to a target `d`; "The three
targets share paths and perturbation directions. Effectivity is unchanged across targets to
round-off, as both `D̂π` and `Êπ` scale quadratically with `ε`."

Proposition: for every Lévy driver, σ-finite `ν`, grid `τ = T / N > 0`, coupling
`G ∈ ℝ^{m×n}` and benchmark constants, if `Θπ` is an exact discrete solution of
`benchCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀` with initial datum `ξ₀`, and the candidates `Θ¹, Θᵉ` satisfy
`Θᵉ = Θπ + ε (Θ¹ − Θπ)` almost surely in every channel (`X`, `Y`, the integrand pair
`(Z, U) ∈ ℝᵈ ⊕₂ L²(ν)`, `M`), then `Dπ(Θᵉ) = ε² Dπ(Θ¹)`, `Eπ(Θᵉ) = ε² Eπ(Θ¹)`, and for `ε ≠ 0`
the two effectivities are equal.

Correspondence:

* "A perturbation direction scaled by `ε`" is `Θπ + ε (Θ¹ − Θπ)` with `Θ¹ − Θπ` the direction;
  the three targets are three values of `ε` along one direction, and "effectivity unchanged" is
  the third conjunct.
* The printed sentence is about the Monte Carlo quantities `D̂π, Êπ` with the control-variate
  convention for the mean-field inputs. The proposition is the population version, with the
  candidate's own laws (Definitions 3.9 and 3.10): the reason the sentence gives ("both scale
  quadratically") is the population identity, since the benchmark coefficients are affine in the
  state and its mean and the exact solution has zero residuals. The sampled version is not
  formalised.
* The proposition holds for the whole linear family `benchCoeffs` (any `G`, any jump profile
  `h₀ ∈ L²(ν)`), which contains the continuous-mark benchmark of the experiment (`n = m = d = 1`,
  `G = 1`, `h₀ = h̄₀ χ`). Broader.

Witness: `Dissertation.Acceptance.B.sec9_matched_scaling_hypotheses` (the base benchmark with
`ā = c̄ = Ḡ = 1/5`, `σ₀ = h₀ = 1/2`, the candidates shifting its Brownian integrand by `ζ` and by
`ζ/2`, `ε = 1/2`, `Dπ(Θ¹) = 1`).

Verdict: broader (the whole linear family `benchCoeffs`, any driver, mark measure, grid and
direction), the printed claim being its instance at the continuous-mark benchmark of §8.1.4
(`n = m = d = 1`, `G = 1`, `h₀ = h̄₀ χ`, `T = 1`) on the reported grids; in the population
reading.

<!-- spec-review: Dissertation.PaperSpec.B.sec9_matched_scaling ed839d34f480cba171bee3731744823a by=claude-author source=B:ssec:matched@e703a45e29c7ea5dc7d32a658fe3a309bec50e472ea0462f60e990be5e385bd5 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec9_matched_scaling--claude-auditor--2026-10-19T04_09_21Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec9_matched_scaling ed839d34f480cba171bee3731744823a by=claude-auditor source=B:ssec:matched@e703a45e29c7ea5dc7d32a658fe3a309bec50e472ea0462f60e990be5e385bd5 -->

## §9.1.7, the residual shares of integrand perturbations: `Dissertation.PaperSpec.B.sec9_matched_shares`

Manuscript (`paper/body.tex:1995–2015`): "For `Z, U_∥, U_⊥`, the forward and backward shares are
each `1/2`. ... This behaviour is explained by Remark 8.1, whose population identity is
independent of the predictable integrand direction. ... The residual shares are `β₁² : 1`, as
follows from the pathwise residual representation in Appendix D.1."

Proposition: under the hypotheses of `rem_exact_effectivity` (the scalar state-law benchmark
with `G = 1`, an exact discrete solution `Θπ`, a candidate with the states and the martingale of
`Θπ` and any square-integrable node-adapted integrands), the four terms of `Eπ` are
`E|X̂₀ − ξ₀|² = 0`, `E|Ŷ_N − g(X̂_N, Law X̂_N)|² = 0`, `maxᵢ E|Cˣᵢ|² = β₁² A` and
`maxᵢ E|Cʸᵢ|² = A`, with `A` the integrand energy of Remark 8.1.

Correspondence:

* "Residual shares" are the fractions of `Eπ` carried by its four terms (the last four columns of
  Table 8); the proposition gives the terms themselves, so for `A > 0` the shares are
  `0, 0, β₁²/(1 + β₁²), 1/(1 + β₁²)`: forward to backward `β₁² : 1`, each `1/2` at `β₁ = 1`.
* "Independent of the predictable integrand direction": the integrands are arbitrary, so `Z`,
  `U_∥ = χ` and `U_⊥ = φ₂` (and any mix) are instances; the orthogonality of `φ₂` to `χ` is the
  separate clause `sec8_contmark_basis`.
* The measured shares (`0.50`) and the measured ranges are empirical.

Witness: `Dissertation.Acceptance.B.sec9_matched_shares_hypotheses` (the base benchmark, the
Brownian integrand shifted by `1`, `A = 1`).

Verdict: broader (as `rem_exact_effectivity`: every horizon, mark measure, profile, real
parameters and grid), the printed shares being its instance at the continuous-mark benchmark of
§8.1.4 with `β₂ = 1`, `β₁ ∈ {0.3, 1, 2}` on the reported grids; the measured shares themselves are
empirical.

<!-- spec-review: Dissertation.PaperSpec.B.sec9_matched_shares ed839d34f480cba1716fc54dd86113d5 by=claude-author source=B:ssec:matched@e703a45e29c7ea5dc7d32a658fe3a309bec50e472ea0462f60e990be5e385bd5 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec9_matched_shares--claude-auditor--2026-10-19T04_09_20Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec9_matched_shares ed839d34f480cba1716fc54dd86113d5 by=claude-auditor source=B:ssec:matched@e703a45e29c7ea5dc7d32a658fe3a309bec50e472ea0462f60e990be5e385bd5 -->

## §9.1.7, the martingale channel: `Dissertation.PaperSpec.B.sec9_matched_M_only`

Manuscript (`paper/body.tex:1995–1998`): "The `X` perturbation contributes to all four terms,
while `M` contributes only to the backward cumulative residual."

Proposition: under the hypotheses of `sec8_Mmode` (an exact discrete solution `Θπ` of
coefficients `C` with vanishing martingale, and a candidate with the states and the integrands of
`Θπ`), with the initial datum of `Θπ`, the initial residual, terminal residual and forward
cumulative terms of `Eπ` vanish and the backward cumulative term is `∑_c E|M̂_{c,N}|²`.

Correspondence:

* "`M` contributes only to the backward cumulative residual" is the vanishing of the other three
  terms for an `M`-only perturbation (the `M` row of Table 8: `0, 0, 0, 1.00`); the value of the
  remaining term is the `M`-mode identity of §8.1.1.
* The proposition holds for any coefficients whose exact solution has `M = 0`; the
  continuous-mark benchmark of the experiment is one (`sec8_affine_M_zero`). Broader.
* "The `X` perturbation contributes to all four terms" is a measurement (the `X` row of Table 8)
  and is not part of the proposition.

Witness: `Dissertation.Acceptance.B.sec9_matched_M_only_hypotheses` (the base benchmark with a
nonzero admissible martingale perturbation).

Verdict: faithful (broader in the coefficients).

<!-- spec-review: Dissertation.PaperSpec.B.sec9_matched_M_only ed839d34f480cba1b969f1c9fd565f24 by=claude-author source=B:ssec:matched@e703a45e29c7ea5dc7d32a658fe3a309bec50e472ea0462f60e990be5e385bd5 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec9_matched_M_only--claude-auditor--2026-10-19T04_10_39Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec9_matched_M_only ed839d34f480cba1b969f1c9fd565f24 by=claude-auditor source=B:ssec:matched@e703a45e29c7ea5dc7d32a658fe3a309bec50e472ea0462f60e990be5e385bd5 -->

## §9.1.7, the predicted effectivities: `Dissertation.PaperSpec.B.sec9_matched_predictions`

Manuscript (`paper/body.tex:2005–2009`): "we additionally run `β₁ = 0.3` and `2` ... The predicted
effectivities are `1/1.09 ≃ 0.9174` and `1/5 = 0.2`."

Proposition: `1 / (1 + 0.3²) = 1 / 1.09`, `|1 / 1.09 − 0.9174| < 0.00005`,
`1 / (1 + 2²) = 1 / 5` and `1 / 5 = 0.2`.

Correspondence: the prediction is the effectivity `(1 + β₁²)⁻¹` of Remark 8.1
(`rem_exact_effectivity_ratio_corr`) at the two values of `β₁`; "≃ 0.9174" is read as the value
to the four printed decimals. No hypothesis.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec9_matched_predictions ed839d34f480cba12ce3b633c61987d5 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec9_matched_predictions--claude-auditor--2026-10-19T03_41_37Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec9_matched_predictions ed839d34f480cba12ce3b633c61987d5 by=claude-auditor -->

## Remark C.3, sample splitting: `Dissertation.PaperSpec.B.rem_lawplugin_sample_split`

Manuscript (appendices.tex:913–915): "Under sample splitting, the law flow `ϱ^A` is estimated on
one batch and the residuals are scored on an independent batch. The empirical means then estimate
`Eπ^plug(ϱ^A)`."

Proposition: for independent samples `θ ~ Q` (the estimation batch) and `x ~ P` (the scoring
batch) and an integrable jointly measurable `F`, `E[F(θ, x) | θ] = ∫ F(θ, x) P(dx)` almost
surely.

Correspondence: the scoring mean of a residual functional `F(ϱ^A, ·)` is conditionally unbiased
for its value at the estimated law, which is the printed "estimate". The proposition covers each
residual second moment; the maximum over nodes in `Eπ` is not linear, and its plug-in estimate is
not claimed unbiased (recorded in the docstring). The proposition is about one scoring sample
`x ~ P` independent of the estimation sample `θ ~ Q`; that the batch's empirical mean
`(1/B) ∑_b F(ϱ^A, x_b)` estimates the same value follows by linearity when every scoring sample
has the law `P` of a scoring path (an identically distributed batch, independent of the estimation
batch), a step the proposition does not state. "Estimate" is read as conditional unbiasedness;
consistency as the batch grows is not claimed.

Witness: `Dissertation.Acceptance.B.rem_lawplugin_sample_split_hypotheses` (`F(θ, x) = θx` with
Gaussian samples): a generic instance, not a residual of the scheme, which shows that the
hypotheses can be met but not the remark's instance.

Verdict: broader (any independent samples and integrable `F`), the printed claim being its
instance at `θ = ϱ^A`, `x` a scoring path and `F` a residual second moment; the passage from one
scoring sample to the batch mean (an identically distributed batch, by linearity) is not stated.

<!-- spec-review: Dissertation.PaperSpec.B.rem_lawplugin_sample_split ed839d34f480cba183f486fee2ee9818 by=claude-author source=B:rem:lawplugin@03ce0ca48d5cb9b39c7c61f3ddf2744f893542111cb7bb1a444708d9323c848f -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.rem_lawplugin_sample_split--claude-auditor--2026-10-19T04_00_03Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_lawplugin_sample_split ed839d34f480cba183f486fee2ee9818 by=claude-auditor source=B:rem:lawplugin@03ce0ca48d5cb9b39c7c61f3ddf2744f893542111cb7bb1a444708d9323c848f -->

## Remark C.3, no dimension-free rate: `Dissertation.PaperSpec.B.rem_lawplugin_no_dimension_free_rate`

Manuscript (appendices.tex:925–928): "The proposition supplies no rate for `𝒲`, and for general
`W₂`-law dependence, with only the Lipschitz control assumed above, no dimension-free algebraic
rate follows."

Proposition: for every `N ≥ 1` there are a dimension `d` and a law `μ` on `ℝ^d` with
`E|X|² ≤ 1` such that every `N`-point empirical law is at `W₂`-distance at least `1/2` from `μ`.

Correspondence: a dimension-free algebraic rate would be a bound `W₂(μ, μ_N) ≤ c N^{−r}`, `r > 0`,
with `c` depending only on the second-moment bound; for `N > (2c)^{1/r}` the proposition gives a
law and a dimension at which even the best `N`-point empirical law misses this bound, so no such
rate holds. The proposition is the negative statement read as this counterexample; the uniform
law on the `2N` coordinate vectors of `ℝ^{2N}` realises it.

Verdict: faithful, with the reading recorded above.

<!-- spec-review: Dissertation.PaperSpec.B.rem_lawplugin_no_dimension_free_rate ed839d34f480cba1d5634de910551833 by=claude-author source=B:rem:lawplugin@03ce0ca48d5cb9b39c7c61f3ddf2744f893542111cb7bb1a444708d9323c848f -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.rem_lawplugin_no_dimension_free_rate--claude-auditor--2026-10-19T04_00_02Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_lawplugin_no_dimension_free_rate ed839d34f480cba1d5634de910551833 by=claude-auditor source=B:rem:lawplugin@03ce0ca48d5cb9b39c7c61f3ddf2744f893542111cb7bb1a444708d9323c848f -->

## Appendix A.3(ii), the completeness of `𝒮_π`: `Dissertation.PaperSpec.B.app_wp_complete`

Manuscript (`paper/appendices.tex:582–585`): "The admissibility constraints on `M` — conditional
mean zero and the two conditional orthogonalities — are kernels of continuous linear maps on the
finite product of `L²` spaces, hence closed, so `𝒮_π` is complete and the fixed-point argument
of the continuation step below applies."

Proposition: for every probability space, complete integrand space `H` and grid drivers `D` of
`N` steps: (i) if the `Mʲ` are admissible on every backward coordinate (`M_0 = 0` a.s.,
`E[ΔMᵢ | ℱᵢ] = 0`, and `⟪Iᵢ U, ΔMᵢ⟫_{L²} = 0` for every `U ∈ L²(Ω, ℱᵢ; H)`) and `Mʲ_k → M_k` in
`L²` at every node and coordinate, `M` square integrable, then `M` is admissible; (ii) every
sequence of candidates (`HVecCand D n m`) that is Cauchy for `Dπ` converges in `Dπ` to a
candidate.

Correspondence:

* (i) is "hence closed", stated as closedness under `L²` limits node by node and coordinate by
  coordinate, the topology of the finite product of `L²` spaces; "kernels of continuous linear
  maps" is how it is proved.
* At the paper's drivers (`levyL2GridDriversEnl`, `H = ℝᵈ ⊕₂ L²(ν)`,
  `Iᵢ(Z, U) = Z ΔWᵢ + ∫ U ΔÑᵢ`) the orthogonality to every `Iᵢ U` is the two conditional
  orthogonalities of Definition 3.3, by the locality of the step (integrands `1_B (z, 0)` and
  `1_B (0, a)`, `B ∈ ℱᵢ`; `HVecCand` in `definitions.md`). Over arbitrary grid drivers the
  proposition is broader.
* (ii) is "`𝒮_π` is complete": `HVecCand` is the class `𝒮_π` and `Dπ` the squared `𝒮_π`
  distance, so Cauchy and convergent in `Dπ` are Cauchy and convergent in the norm; limits are
  classes modulo almost sure equality. (ii) is also `app_wp_full_tuple_complete`.

Witness: `Dissertation.Acceptance.B.app_wp_complete_hypotheses`: a probability space carrying grid
drivers on `ℝ ⊕₂ L²(δ₀)`, those of a scalar Lévy driver with one mark; the proposition has no
further hypothesis.

Verdict: broader (every complete integrand space and grid drivers), the printed claim being its
instance at the paper's drivers.

<!-- spec-review: Dissertation.PaperSpec.B.app_wp_complete ed839d34f480cba15f93db9ca2d0be2a by=claude-author source=B:app:wp@8d7e1e685da05af6f015ca304efdba0a941721d7a50d0ba88d1a5d6b02417c04 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.app_wp_complete--claude-auditor--2026-10-19T08_05_43Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_wp_complete ed839d34f480cba15f93db9ca2d0be2a by=claude-auditor source=B:app:wp@8d7e1e685da05af6f015ca304efdba0a941721d7a50d0ba88d1a5d6b02417c04 -->

## §8.1.3, monotonicity of the sine-terminal benchmark: `Dissertation.PaperSpec.B.sec8_sine_monotonicity`

Manuscript (body.tex:1328–1334): "`g'(x) = a + εk cos(kx) ≥ a − εk > 0`, the terminal monotonicity
condition holds with `α = a − εk`. We take `β₁ = 0` and `β₂`, so the benchmark lies in the
square-case `β₁ = 0` branch of Assumption 2.5."

Proposition: for `ε, k ≥ 0`, `a − εk > 0` and `β₂ > 0`, `a − εk ≤ a + εk cos(kx)` for every `x`,
and the sine-terminal coefficients satisfy Assumption 2.5 with `G = 1`, `α = a − εk`, `β₁ = 0` and
`β₂`, on every filtered probability space and horizon.

Correspondence: the printed lower bound of `g'` holds for `εk ≥ 0`; the proposition takes
`ε, k ≥ 0`, which covers the experiments' values `ε = 3/10`, `k = 2`.

Witness: `Dissertation.Acceptance.B.sec8_sine_monotonicity_hypotheses` (`a = 1`, `ε = 3/10`,
`k = 2`, `β₂ = 1/2`).

Verdict: broader (every filtered probability space, σ-finite mark space, horizon, `σ₀, h₀`, and
every `a, ε, k ≥ 0` with `a − εk > 0` and `β₂ > 0`), the printed claim being its instance at the
benchmark's values (`a = 1`, `ε = 3/10`, `k = 2`, the printed `β₂`) on the standing basis with the
protocol's `T = 1`, single mark and `σ₀ = h₀ = 0.5`.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_sine_monotonicity ed839d34f480cba1a81987ea5ae4ff32 by=claude-author source=B:ssec:sine@50d589d1138b49382185c0c0d651ff4f2b288287d3e58a5ed82fcf495a811e4a -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_sine_monotonicity--claude-auditor--2026-10-19T03_53_45Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_sine_monotonicity ed839d34f480cba1a81987ea5ae4ff32 by=claude-auditor source=B:ssec:sine@50d589d1138b49382185c0c0d651ff4f2b288287d3e58a5ed82fcf495a811e4a -->

## §8.1.3, the reference has a nonzero martingale: `Dissertation.PaperSpec.B.sec8_sine_nonzero_M`

Manuscript (body.tex:1321–1322): "Here the terminal datum is nonlinear, so that the exact discrete
solution itself has `M̂ ≠ 0`."

Proposition: on the enlarged basis, for every grid, `ε ≠ 0`, `k ≠ 0` and noise that is not
degenerate for the frequency `k` (`σ₀ ≠ 0`, or `sin(k h₀)` not `ν`-almost everywhere zero), every
exact discrete solution following the sine-terminal coefficients has `E|M_N|² > 0`.

Correspondence: "`M̂ ≠ 0`" is read as positive terminal energy, which is equivalent for a square-
integrable martingale started at `0`; the proposition holds on every grid, including a single
step. It assumes the nondegeneracy condition above, which the experiments meet (`σ₀ = 0.5`).

Witness: `Dissertation.Acceptance.B.sec8_sine_nonzero_M_hypotheses` (an exact solution at
`β₂ = 1/2`, `a = 1`, `ε = 3/10`, `k = 2`, `σ₀ = 1/2`, `h₀ = 0`, `ν = δ₀`): the nondegeneracy is met
through `σ₀`; the witness is degenerate in the jump channel (`h₀ = 0`, no jumps), not the
protocol's `h₀ = 0.5`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_sine_nonzero_M ed839d34f480cba168d22bc7632d6d25 by=claude-author source=B:ssec:sine@50d589d1138b49382185c0c0d651ff4f2b288287d3e58a5ed82fcf495a811e4a -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.sec8_sine_nonzero_M--claude-auditor--2026-10-19T04_09_24Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_sine_nonzero_M ed839d34f480cba168d22bc7632d6d25 by=claude-auditor source=B:ssec:sine@50d589d1138b49382185c0c0d651ff4f2b288287d3e58a5ed82fcf495a811e4a -->

## Figure 4, the conditional energy of the orthogonal martingale: `Dissertation.PaperSpec.B.fig_mmart_conditional_energy`

Manuscript (`paper/body.tex:1919–1924`, the caption of Figure 4): "Where the orthogonal martingale
of the sine-terminal benchmark comes from. Left: `vᵢ(x) = E[|ΔM^π_i|² | X^π_i = x]` on 40 steps,
in closed form from the one-step characteristic function of `σ₀ΔWᵢ + h₀ΔÑᵢ`. The nonlinear
terminal datum produces an orthogonal component whose conditional energy varies periodically with
the state. Right: …". The benchmark is that of §8.1.3: `X_{i+1} = Xᵢ + σ₀ΔWᵢ + h₀ΔÑᵢ`,
`f(x) = β₂x`, `g(x) = ax + ε sin(kx)`.

Reading of the passage: what varies is `vᵢ`, the conditional energy of the martingale increment
`ΔM^π_i` given the state, and it varies in the state `x`. Checked against the exact solution: the
increment is `ΔMᵢ = ε ℑ(Ψᵢ₊₁ e^{ikXᵢ} Rᵢ)` with `Ψᵢ₊₁ = φ(k)^{N−i−1}`, `φ(k)` the one-step
characteristic factor and `Rᵢ` the one-step remainder, independent of `Xᵢ`
(`dM_ae_eq_sineDMbar_of_sineCoeffs`); so
`vᵢ(x) = (ε²/2)(|Ψᵢ₊₁|² E|Rᵢ|² − ℜ(e^{2ikx} Ψᵢ₊₁² E[Rᵢ²]))`, a constant minus a cosine of `2kx`:
periodic with period `π/k`, with amplitude `(ε²/2)|Ψᵢ₊₁|² |E[Rᵢ²]|`. "Varies" is true exactly when
`ε ≠ 0` and `E[Rᵢ²] ≠ 0` (`Ψᵢ₊₁ ≠ 0` always). `E[Rᵢ²] = φ(k)² E₂(τS)`, `E₂(z) = e^z − 1 − z`,
`S = −k²σ₀² + ∫(e^{ikh₀} − 1)² dν`, vanishes for some data (a single mark with `k h₀ = π` and
`k²σ₀² = 4ν(E)`), so the caption's "varies" is a property of the plotted instance, not of every
choice of the parameters; the manuscript does not print the plotted `a, ε, k, σ₀, h₀` (§8.1.3 prints
`α = a − εk = 0.4` and `β₂ = 0.5`). The proposition therefore states the period and the closed
form for every instance and characterises when `vᵢ` varies; "in closed form from the one-step
characteristic function" is the closed-form conjunct, `E|Rᵢ|²` and `E[Rᵢ²]` being the moments of
the one-step remainder (`integral_norm_sineCellRem_sq`, `integral_sineCellRem_sq`). The
conditional expectation given `X^π_i = x` is read as a version: `E[|ΔMᵢ|² | σ(Xᵢ)] = vᵢ(Xᵢ)` almost
surely, with `vᵢ(x)` the energy of the increment with the state frozen at `x`.

Proposition: in the setting of `sec8_sine_reference` (every Lévy driver with `d = 1`, enlarged
basis, `T > 0`, parameters `β₂, a, ε, k`, `σ₀`, `h₀`, grid `τ = T/N`), for `k ≠ 0` and every exact
discrete solution `Θ` of `sineCoeffs` and every step `i`, with
`vᵢ(x) = E[(sineDMbar … (state frozen at x) i)²]` and `Ψ = φ(k)^{N−i−1}`:
`E[(Mᵢ₊₁ − Mᵢ)² | σ(Xᵢ)] = vᵢ(Xᵢ)` almost surely;
`vᵢ(x) = (ε²/2)(|Ψ|² E|Rᵢ|² − ℜ(e^{2ikx} Ψ² E[Rᵢ²]))` for every `x`;
`vᵢ(x + π/k) = vᵢ(x)` for every `x`; and `(∃ x y, vᵢ(x) ≠ vᵢ(y)) ↔ (ε ≠ 0 ∧ E[Rᵢ²] ≠ 0)`.

Correspondence:

* "`vᵢ(x) = E[|ΔM^π_i|² | X^π_i = x]`" is the first conjunct, the conditional expectation given
  the σ-algebra of `Xᵢ` with the version `vᵢ ∘ Xᵢ`; `vᵢ` is the energy of `sineDMbar`, the closed
  form of the martingale increment along a forward path, with the path replaced by the constant
  `x`.
* "in closed form from the one-step characteristic function" is the second conjunct.
* "varies periodically with the state" is the third and fourth: period `π/k` in `x`, and `vᵢ`
  non-constant exactly when `ε E[Rᵢ²] ≠ 0`.
* "The nonlinear terminal datum produces an orthogonal component" is `sec8_sine_nonzero_M`, the
  other clause of `B:fig:mmart`; "on 40 steps" (`\mEnergyGridVal`) is the plotted grid, an
  instance (`N = 40`). The right panel is an estimated density, a numerical output.
* `k ≠ 0` is assumed: at `k = 0` the terminal datum is linear and the period undefined.

Witness: `Dissertation.Acceptance.B.fig_mmart_conditional_energy_hypotheses`: an exact discrete
solution of the benchmark at `β₂ = 1/2`, `a = 1`, `ε = 3/10`, `k = 2` (`α = 0.4`, the value of
§8.1.3), `σ₀ = 1/2`, `h₀ = 0`, `ν = δ₀`, `T = 1` on a fine grid, with `k ≠ 0`, `ε ≠ 0` and
`E[Rᵢ²] = φ² E₂(−τ) ≠ 0` at every step, so `vᵢ` varies there. The jump channel is degenerate in
the witness (`h₀ = 0`), as in the witness of `sec8_sine_nonzero_M`.

Verdict: faithful, with the recorded reading of "varies" (true exactly when `ε E[Rᵢ²] ≠ 0`).

<!-- spec-review: Dissertation.PaperSpec.B.fig_mmart_conditional_energy ed839d34f480cba1d7d91e49f1583860 by=claude-author source=B:fig:mmart@09fe6e287e9559f3cbed523813cbb513ed927bc801bc7a02db9428de71dea6f5 -->

## Appendix D.2, the adjoint term is needed: `Dissertation.PaperSpec.B.app_inventory_without_adjoint`

Manuscript (appendices.tex:1102–1104): "The mean-field adjoint term cancels the cross-term
generated by the forward crowding coefficient; without it, an additional restriction on `ā` would
be required."

Proposition: for `T, R, Q̄ > 0` and `ā² ≥ 4Q̄/R`, the inventory coefficients without the term
`−ā m_Y(μ)` in the driver satisfy Assumption 2.5 with `G = 1` for no constants `α, β₁, β₂`.

Correspondence: "a restriction on `ā` would be required" is read as: without the term, Assumption
2.5 fails for some `ā`, so it cannot hold under cost positivity alone; the proposition gives the
failure for every `ā` with `ā² ≥ 4Q̄/R`.

Witness: `Dissertation.Acceptance.B.app_inventory_without_adjoint_hypotheses` (`R = 1`,
`Q̄ = 4/5`, `ā = 2`; the reported `ā = 3/10` is below the threshold).

Verdict: broader (the failure for every `ā` with `ā² ≥ 4Q̄/R`, on every filtration, horizon and
mark measure), the printed claim, that some `ā` needs a restriction, being its instance at any one
such `ā`, as at the witness's `ā = 2`.

<!-- spec-review: Dissertation.PaperSpec.B.app_inventory_without_adjoint ed839d34f480cba1c7aa3582fd7a9c5e by=claude-author source=B:app:inv-admiss@c994af1ed337d133a78f2371c724ff1fa1ea6c203585588d8baea1b022022b39 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.app_inventory_without_adjoint--claude-auditor--2026-10-19T04_07_00Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_inventory_without_adjoint ed839d34f480cba1c7aa3582fd7a9c5e by=claude-auditor source=B:app:inv-admiss@c994af1ed337d133a78f2371c724ff1fa1ea6c203585588d8baea1b022022b39 -->

## Remark 3.2, the linear representatives with `L̂`: `Dissertation.PaperSpec.B.rem_nodewise_linear_Lhat`

Manuscript (`paper/body.tex:384–402` at `7bff188a`): "Without Assumption 6.4, fix the coefficient
representatives on the exceptional Lebesgue-null set by setting
`(b, σ, h, f) := (−β₁G*y, −β₁G*z, −β₁G*u, β₂Gx)`, `θ = (x, y, z, u) ∈ H`. These maps are linear and
law-independent, satisfy the interior monotonicity inequality of Assumption 2.5 with equality, and
are Lipschitz with constant at most `L̂ := max{L, β₁‖G‖, β₂‖G‖}`."

Proposition: for `β₁, β₂ ≥ 0` and every real `L`, at every time `t`, for all `θ, θ' ∈ H` and laws
`μ, μ'`, the differences of the four maps of `linearGenerator G β₁ β₂` sum to at most
`max(L, β₁‖G‖, β₂‖G‖)` times `|δx| + |δy| + |δz| + ‖δu‖`, and the integrand of the interior
inequality of Assumption 2.5 (`pairing27`) equals
`−β₁(|Gᵀδy|² + |Gᵀδz|² + ‖Gᵀδu‖²) − β₂|Gδx|²`.

Correspondence:

* "linear and law-independent": the definition `linearGenerator` (reviewed); the bound, whose
  right side has no law term, also gives law independence (`θ = θ'`).
* "Lipschitz with constant at most `L̂`": the bound with `L̂`, in the channel-sum norm of
  Assumption 2.3, whose `W₂` term law-independent maps do not need. "At most `L̂`" is read as: `L̂`
  is a Lipschitz constant of the maps. `L` is the constant of Assumption 2.3 in the remark; the
  proposition takes every real `L`, the printed claim being its instance at that constant.
  `‖G‖` is the operator norm `‖GX G‖`.
* "satisfy the interior monotonicity inequality of Assumption 2.5 with equality": the pointwise
  identity of the integrand, which gives the inequality with equality after expectations.
* At `9d76681b` the remark printed the constant `max{β₁‖G‖, β₂‖G‖}`; `7bff188a` prints `L̂`, which
  the proposition states.

Witness: `Dissertation.Acceptance.B.rem_nodewise_linear_Lhat_hypotheses` (`β₁ = β₂ = 1`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.rem_nodewise_linear_Lhat ed839d34f480cba1d7d1b5be9bfb127a by=claude-author source=B:rem:nodewise@119dd0b96c0b445359a20c874850e3798eb634f52070c022c9f55330ca12bef1 -->

## §2.3, the state marginal: `Dissertation.PaperSpec.B.sec2_state_law_marginal`

Manuscript (body.tex:189–191): "The state-law case is recovered by restricting the interior law
argument to `Law(X_s)`; every result below then holds with the Wasserstein terms defined on
`𝒫₂(ℝⁿ)`."

Proposition: the `X`-marginal `margX` of laws on the tuple space satisfies
`W₂(μ^X, μ'^X) ≤ W₂(μ, μ')`; for square-integrable `Θ`, `(Law Θ)^X = Law X`; and
`(δ₀)^X = δ₀`.

Correspondence: restricting the law argument to `Law(X_s)` is composing the coefficients with
`margX`; the second clause shows the restricted argument is `Law(X_s)` along a tuple, the first that
a `W₂`-Lipschitz constant on `𝒫₂(ℝⁿ)` is one on `𝒫₂(H)`, the third that the origin values are
preserved. That the assumptions themselves transfer is `sec2_state_law_transfer`.

Verdict: faithful, as the three properties of the marginal the recovery uses.

<!-- spec-review: Dissertation.PaperSpec.B.sec2_state_law_marginal ed839d34f480cba179d129a6f9548279 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec2_state_law_marginal--claude-auditor--2026-10-19T03_55_35Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec2_state_law_marginal ed839d34f480cba179d129a6f9548279 by=claude-auditor -->

## Remark D.2, the direct monotonicity check: `Dissertation.PaperSpec.B.rem_direct_benchmark_mono`

Manuscript (`paper/appendices.tex:1113–1131`): "the backward contribution is `−c̄|G 𝔼δX|² ≤ 0`,
while the terminal contribution is `+Ḡ|G 𝔼δX|² ≥ 0`. Hence the terminal inequality holds with
`α = 1`. The only indefinite term is the forward cross-term ... controlled by the positive
definiteness of the `2 × 2` dissipation matrix `[[β₂ + c̄, −ā√c_G/2], [−ā√c_G/2, β₁]]`, together
with the `β₁`-coercive `Z`- and `U`-terms. Both diagonal entries being positive, positive
definiteness is exactly the *determinant condition* `(β₂ + c̄)β₁ > ā² c_G/4`. ... All reported
settings, including the weak-monotonicity case, satisfy this condition and hence Assumption 2.5."

Proposition: (i) for every `G` (`c_G = s_min(G)⁻²`) and all real `ā, c̄, β₁, β₂` with `β₁ > 0`
and `β₂ + c̄ > 0`, the dissipation matrix is positive definite exactly when
`ā² c_G / 4 < (β₂ + c̄)β₁`; (ii) over every filtered probability space and σ-finite mark space,
for `n, m ≥ 1`, `T > 0`, `G` of full rank, `β₁ > 0`, `β₂ ≥ 0` (`β₂ > 0` when `m > n`),
`c̄, Ḡ ≥ 0`, the determinant condition and any `σ₀`, `h₀`: the smallest eigenvalue `λ_min` of the
matrix is positive and the benchmark (`benchCoeffs`) satisfies Assumption 2.5 with `G`, `α = 1`,
`min(β₁, λ_min)` and `min(β₂, λ_min)`.

Correspondence:

* "Both diagonal entries being positive" is the hypothesis `β₁ > 0`, `β₂ + c̄ > 0` of (i),
  "exactly" the equivalence, positive definiteness `Matrix.PosDef`; `√c_G` is the real square
  root. (i) holds at every `G`.
* "Hence the terminal inequality holds with `α = 1`" and "hence Assumption 2.5" are (ii). The
  remark names no interior constants; (ii) gives those of Remark D.4, `min(β, λ_min)`.
* The hypotheses of (ii) besides the determinant condition: `c̄, Ḡ ≥ 0` are the printed signs of
  the two mean-field contributions; `β₁ > 0` is the `β₁ > 0` branch of §8.1.1 and the
  `β₁`-coercive `Z`- and `U`-terms; `β₂ > 0` when `m > n` is the admissibility of the constants of
  Assumption 2.5 in that rank case. Every reported setting (`β₁ = β₂ ∈ {1, 2, 0.3}` with
  couplings `0.2`, the rank cases at `β = 1` with couplings `0.15`) meets them; the settings
  themselves are checked in `tab_certcard_scalar` and `tab_certcard_rank_geometry`, the floors
  and the tightening in `rem_direct_benchmark_mono_floors` and
  `rem_direct_benchmark_mono_tightens`.

Witness: `Dissertation.Acceptance.B.rem_direct_benchmark_mono_hypotheses`: `G = 1` (full rank,
`c_G = 1`), `ā = c̄ = 1/5`, `β₁ = β₂ = 1`, with `β₂ + c̄ = 6/5 > 0` and `(1/5)²/4 < 6/5`; the sign
hypotheses of (ii) hold at these values. Not degenerate.

Verdict: broader (every coupling matrix, dimensions, mark space, horizon and admissible data),
the printed remark being its instance at the reported settings.

<!-- spec-review: Dissertation.PaperSpec.B.rem_direct_benchmark_mono ed839d34f480cba1e75efbd3a7d95373 by=claude-author source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.rem_direct_benchmark_mono--claude-auditor--2026-10-19T08_06_13Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_direct_benchmark_mono ed839d34f480cba1e75efbd3a7d95373 by=claude-auditor source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 -->

## Remark D.2, the computed floors: `Dissertation.PaperSpec.B.rem_direct_benchmark_mono_floors`

Manuscript (`paper/appendices.tex:1132–1134`): "For the scalar settings `β₁ = β₂ = 1, 2, 0.3`
(at `c_G = ν(E) = 1`) the computed floors are `0.95, 1.95, 0.25`" (`\monoBaseVal`,
`\monoStrongVal`, `\monoWeakVal` of `paper/figs/aposteriori_mono.tex`). The same remark calls
`0.84` "the computed floor" of the `4 × 4` matrix, which Remark D.3 and the caption of Figure
`B:fig:admiss` call the "two-decimal lower bound" of `λ_min(M) ≈ 0.8469`.

Proposition: with `λ(β)` the smallest eigenvalue (`benchLambdaMin`) of the dissipation matrix at
`G = 1`, `ā = c̄ = 1/5` and `β₁ = β₂ = β`: `0.95 ≤ λ(1) < 0.96`, `1.95 ≤ λ(2) < 1.96` and
`0.25 ≤ λ(0.3) < 0.26`.

Correspondence:

* A computed floor is read as the smallest eigenvalue truncated to two decimals: `p ≤ λ < p + 0.01`
  with `p` of two decimals. This is the paper's usage for the same family of values
  (`0.84 ≤ (38 − √17)/40 < 0.85`, `rem_fulllaw_dissipation_spectrum`). The exact values are
  `β + (1 − √2)/10 ≈ 0.9586, 1.9586, 0.2586`, so the printed values are their truncations, not
  their roundings. The upper bound makes the reading stronger than a lower bound alone.
* `ā = c̄ = 0.2` are the couplings of Table 10; `c_G = 1` is `G = 1`; `ν(E)` does not enter the
  `2 × 2` matrix.

Witness: none needed; the proposition has no hypotheses.

Verdict: faithful with representation choices (a computed floor read as the two-decimal
truncation of `λ_min`).

<!-- spec-review: Dissertation.PaperSpec.B.rem_direct_benchmark_mono_floors ed839d34f480cba1af32e58905b14e0a by=claude-author source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.rem_direct_benchmark_mono_floors--claude-auditor--2026-10-19T08_06_23Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_direct_benchmark_mono_floors ed839d34f480cba1af32e58905b14e0a by=claude-auditor source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 -->

## Remark D.2, the determinant condition tightens: `Dissertation.PaperSpec.B.rem_direct_benchmark_mono_tightens`

Manuscript (`paper/appendices.tex:1128–1129`): "That condition *tightens* as `c_G` grows, so each
benchmark setting is checked against it with its own `c_G`."

Proposition: for all reals `β₁, β₂, ā, c̄, c_G, c_G'`: if `c_G ≤ c_G'` and
`ā² c_G'/4 < (β₂ + c̄)β₁`, then `ā² c_G/4 < (β₂ + c̄)β₁`; and if `ā ≠ 0` and `c_G < c_G'`, the
margin `(β₂ + c̄)β₁ − ā² c_G/4` is strictly smaller at `c_G'` than at `c_G`.

Correspondence: "tightens" is read as: the parameters meeting the condition at a larger `c_G` meet
it at a smaller one, so the admissible set can only shrink as `c_G` grows (the first clause), and
the margin decreases strictly when the cross coupling `ā` is nonzero (at `ā = 0` the condition
does not involve `c_G`). The second half of the sentence describes the paper's procedure, carried
out in `tab_certcard_scalar` and `tab_certcard_rank_geometry`. No sign hypothesis is needed.

Witness: `Dissertation.Acceptance.B.rem_direct_benchmark_mono_tightens_hypotheses`: the base
setting `β₁ = β₂ = 1`, `ā = c̄ = 0.2`, with `c_G = 1 < c_G' = 2`, the condition holding at `c_G'`
and `ā ≠ 0`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.rem_direct_benchmark_mono_tightens ed839d34f480cba1576dfb195133fd16 by=claude-author source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.rem_direct_benchmark_mono_tightens--claude-auditor--2026-10-19T08_06_31Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_direct_benchmark_mono_tightens ed839d34f480cba1576dfb195133fd16 by=claude-auditor source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 -->

## Table 10 and Remark D.2, the scalar rows: `Dissertation.PaperSpec.B.tab_certcard_scalar`

Manuscript (appendices.tex:1045–1057, Table 10): the rows `β₁ = β₂ ∈ {1, 2, 0.3}`, `α = 1`,
`ā = c̄ = Ḡ = 0.2`, Assumption 2.5 "yes"; (appendices.tex:1132–1133): "the computed floors are
`\monoBaseVal, \monoStrongVal, \monoWeakVal`", which `paper/figs/aposteriori_mono.tex` sets to
`0.95, 1.95, 0.25`.

Proposition: for `β ∈ {1, 2, 3/10}`, `λ = β + (1 − √2)/10` is positive, equals the least
eigenvalue of the dissipation matrix at `G = 1`, `ā = c̄ = 1/5`, and the benchmark coefficients
satisfy Assumption 2.5 with `G = 1`, `α = 1` and `β₁ = β₂ = λ`.

Correspondence: the exact floors are `0.9586…`, `1.9586…`, `0.2586…`; the printed values are these
rounded down to two decimals (the script's `fnum_lo`), so they lie below the exact floors. The
proposition states the exact floor.

Witness: `Dissertation.Acceptance.B.tab_certcard_scalar_hypotheses` (`T = 1`, `β = 1`).

Verdict: broader (every filtered probability space, σ-finite mark space, horizon and `σ₀, h₀`),
the printed rows being its instance at the standing basis, a single mark of mass `1`, `T = 1` and
`σ₀ = h₀ = 0.5`.

<!-- spec-review: Dissertation.PaperSpec.B.tab_certcard_scalar ed839d34f480cba1649f651d86af1cc2 by=claude-author source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 source=B:subsec:benchmark-protocol@d02c8cfa2fc33556e8d1ddb7a5c100701f4bd4c4a770b1f33b7fd6e3cc20206f source=B:tab:certcard@b25b53f535c7e40635e9500717b093d547e8d1fafff0293a1f0ad35e28720197 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.tab_certcard_scalar--claude-auditor--2026-10-19T03_52_54Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.tab_certcard_scalar ed839d34f480cba1649f651d86af1cc2 by=claude-auditor source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 source=B:subsec:benchmark-protocol@d02c8cfa2fc33556e8d1ddb7a5c100701f4bd4c4a770b1f33b7fd6e3cc20206f source=B:tab:certcard@b25b53f535c7e40635e9500717b093d547e8d1fafff0293a1f0ad35e28720197 -->

## Definition 6.2, the conditional cell average: `Dissertation.PaperSpec.B.def_reg_projection`

Manuscript (body.tex:841–850): `Z̃ᵢ := τ⁻¹ Eᵢ[∫_{tᵢ}^{tᵢ₊₁} Z_s ds]`, likewise `Ũᵢ`; "The latter
two are the `L²`-optimal `ℱ_{tᵢ}`-measurable approximations of `Z` and `U` on `[tᵢ, tᵢ₊₁]`."

Proposition: for a jointly strongly measurable `H`-valued process `V` of finite energy on a cell
`[a, b]`, `a < b`, the conditional cell average `V̌ = (b − a)⁻¹ E[∫_a^b V_s ds | ℱ_a]` is
`ℱ_a`-measurable and square integrable, and for every square-integrable `ℱ_a`-measurable `A`:
`E∫_a^b ‖A − V_t‖² dt = (b − a) E‖A − V̌‖² + E∫_a^b ‖V̌ − V_t‖² dt`, so `V̌` minimises the cell
energy, and it is the only minimiser up to a null set.

Correspondence: "`L²`-optimal `ℱ_{tᵢ}`-measurable approximation" is read as the unique minimiser
of `E∫‖A − V_t‖² dt` over square-integrable `ℱ_{tᵢ}`-measurable `A`; the Pythagorean identity gives
both minimality and uniqueness. `H` is any Hilbert space, which covers `ℝ^{m×d}` and `L²(ν; ℝᵐ)`.

Witness: `Dissertation.Acceptance.B.def_reg_projection_hypotheses` (the zero process on `[0, 1]`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.def_reg_projection ed839d34f480cba12828f5d4aab2c690 by=claude-author source=B:def:Reg@8c3ac9a91b03dbea7b21faec6bb5c289b1cad4f0072799a1db765a936a7b8497 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.def_reg_projection--claude-auditor--2026-10-19T03_57_02Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.def_reg_projection ed839d34f480cba12828f5d4aab2c690 by=claude-auditor source=B:def:Reg@8c3ac9a91b03dbea7b21faec6bb5c289b1cad4f0072799a1db765a936a7b8497 -->

## Remark 3.2, choices on the null set, the continuous model: `Dissertation.PaperSpec.B.rem_nodewise_choices_model`

Manuscript (`paper/body.tex:406–409` at `7bff188a`): "Different choices on the exceptional null set
define the same continuous-time model but may define different discrete schemes; throughout, the
discrete results use the representatives fixed in Convention 3.1." Convention 3.1
(`body.tex:368–369`): "The discrete scheme evaluates fixed pointwise Borel representatives of
`b, σ, h, f` at the grid nodes `tᵢ`."

Reading of the passage: the first half is a universal: any two choices of pointwise Borel
representative of the coefficients that agree off the exceptional null set of times give the same
continuous-time model. "The same continuous-time model" is read, as for the representative of
`rem_nodewise_redefine_exceptional`, as: (1.1) has the same solutions in the class `𝒮` of §2.3. The
choices concern the interior coefficients, which carry the time argument; the terminal function is
the same.

Proposition: on the enlarged basis of a Lévy driver with an independent `𝒢₀`, for `T > 0`,
coefficients `C, C'` and `S ⊆ ℝ` with `volume S = 0` and `AgreeOff S C C'` (`b, σ, h, f` of `C`
and `C'` equal at every time outside `S`, at every tuple and law, and the terminal functions
equal), both jointly Borel, `C` with the origin values of Assumption 2.2 (`OriginValues`) and
Assumption 2.3 with some `L`: for every initial datum `ξ₀` and every `(X, Y, Z, U)`,
`ContinuousSolution` for `C` from `ξ₀` holds exactly when it holds for `C'`.

Correspondence:

* "Different choices on the exceptional null set": every `C'` agreeing with `C` off a null set,
  the exceptional set of the paper being one such `S`; both jointly Borel, the "pointwise Borel
  representatives" of Convention 3.1.
* The hypotheses on `C` are the standing assumptions the argument needs (the origin values and
  Assumption 2.3); Assumption 2.5, the rank condition and the initial datum's integrability are not
  needed, and of `C'` only the joint Borel measurability is asked. The setting of the remark, `C`
  under all standing assumptions and `S` its exceptional set, is an instance.
* "define the same continuous-time model": the equivalence of the solution sets in `𝒮`
  (`ContinuousSolution`, reviewed), for every initial datum.
* "but may define different discrete schemes" is the separate clause
  `rem_nodewise_choices_scheme`; "throughout, the discrete results use the representatives fixed in
  Convention 3.1" is the convention `Convention31`, assumed by the discrete statements.

Witness: `Dissertation.Acceptance.B.rem_nodewise_choices_model_hypotheses`: on the paper's basis
(a Lévy driver with `d = 1`, `ν = δ₀`, an independent `𝒢₀`) with `T = 1`, the linear benchmark `C`
at the reported parameters (`G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2`) and `C'`,
the same coefficients with `y|y|` added to the drift at `1/2`, agree off the null set `{1/2}`, are
both jointly Borel, `C` satisfies the origin values and Assumption 2.3, and `C'` differs from `C`
at `1/2`. Not degenerate.

Verdict: broader (fewer hypotheses, every null set, every initial datum), the printed claim being
its instance at coefficients under the standing assumptions and their exceptional set.

<!-- spec-review: Dissertation.PaperSpec.B.rem_nodewise_choices_model ed839d34f480cba1c04751df9dffe733 by=claude-author source=B:rem:nodewise@119dd0b96c0b445359a20c874850e3798eb634f52070c022c9f55330ca12bef1 -->

## Remark 3.2, choices on the null set, the discrete schemes: `Dissertation.PaperSpec.B.rem_nodewise_choices_scheme`

Manuscript: as above, "but may define different discrete schemes" (`paper/body.tex:407`); the
scheme (3.1)–(3.2) and the display of its coefficient evaluations (`body.tex:329–359`).

Reading of the passage: an existential: there are two choices on the exceptional null set whose
discrete schemes differ. The scheme is formed by evaluating `b, σ, h, f` at the node `tᵢ`, the node
state and its law; two schemes differ when these evaluations differ at a node for an admissible
node state, which changes the equations of that step. The sentence does not say that the discrete
solutions differ, and the proposition does not state it. Both choices are representatives of
coefficients of the paper's setting, so both are taken under the standing assumptions. The sentence
prints no dimension; as for `conv_nodewise_not_implied`, the existential ranges over the dimensions
`n, m` of the coefficients.

Proposition: over every filtered probability space and σ-finite measure `ν` on a countably
generated mark space, for every `d` and `T > 0`, there are coefficients `C, C'` with `n = m = 1`, a
measurable Lebesgue-null set `S`, a `1 × 1` matrix `G`, reals `L, α, β₁, β₂` and `i < N` such that:
`AgreeOff S C C'`; `C` satisfies the joint Borel measurability of §2.3, Assumption 2.2 for every
`ℱ₀`-measurable square-integrable `ξ₀`, Assumption 2.3 with `L`, the rank condition and Assumption
2.5 with `G, α, β₁, β₂`, and `C'` the same; and for some input `(Θ, μ)` of `𝒟_{tᵢ}`,
`tᵢ = gridPt T N i`, the four evaluations `ψ(tᵢ, Θ(ω), μ)`, `ψ ∈ {b, σ, h, f}`, are not all almost
surely equal for `C` and `C'`.

Correspondence:

* "Different choices on the exceptional null set": `C, C'` agreeing off the measurable null set
  `S`, both under the standing assumptions.
* "may define different discrete schemes": the evaluations that define the scheme at the node
  `tᵢ` differ along an admissible input on a set of positive probability (the negation of the
  conjunction of the four almost-sure equalities).
* The quantification over every setting before the existential: the printed claim on the paper's
  basis is its instance.

Witness: `Dissertation.Acceptance.B.conv_nodewise_not_implied_hypotheses` (the paper's basis and
`T = 1`). The proof's choices are the linear benchmark (`G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`)
and the same coefficients with `y|y|` added to the drift at `T/2`, whose drifts differ at the node
`T/2` of the grid of two steps along the deterministic input `(0, 1, 0, 0)`; the manuscript does
not print them.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.rem_nodewise_choices_scheme ed839d34f480cba1cb547fb5a0120a57 by=claude-author source=B:rem:nodewise@119dd0b96c0b445359a20c874850e3798eb634f52070c022c9f55330ca12bef1 -->

## Convention 3.1, the `dt`-a.e. conditions do not reach the nodes: `Dissertation.PaperSpec.B.conv_nodewise_not_implied`

Manuscript (`paper/body.tex:368–373` at `7bff188a`): "The discrete scheme evaluates fixed pointwise
Borel representatives of `b, σ, h, f` at the grid nodes `tᵢ`. Since the grid is Lebesgue-null, the
`dt`-a.e. conditions of Assumptions 2.3 and 2.5 do not by themselves imply the corresponding
conditions at those nodes. The discrete stability, well-posedness and a posteriori results below
therefore use representatives satisfying the relevant inequalities at every grid node, with
constants uniform in the grid."

Reading of the passage: the second sentence is a non-implication about the coefficients of the
paper's setting. It negates "every coefficient system of the setting that satisfies Assumptions
2.3 and 2.5 satisfies the corresponding conditions at the nodes of the grid", so it is an
existential: some coefficients of the setting satisfy the `dt`-a.e. conditions and fail the
conditions at a node of a grid. The setting is that of §2: jointly Borel coefficients under
Assumptions 2.2–2.5; only the conditions at the nodes are in question, so the coefficients are
taken under all standing assumptions. "The corresponding conditions at those nodes" are the
interior conditions of Assumptions 2.3 and 2.5 at the nodes with the same constants, `Convention31`
on a grid (at the nodes `tᵢ`, `i < N`, as its definition reads them). "Since the grid is
Lebesgue-null" gives the reason. The sentence prints no dimension; the manuscript's own example for
it at `9d76681b` took `m = n = d = 1`, so the existential ranges over the dimensions `n, m` of the
coefficients.

Proposition: over every filtered probability space `(Ω, ℱ, P)` and σ-finite measure `ν` on a
countably generated mark space, for every `d` and `T > 0`, there are coefficients `C` with
`n = m = 1`, a `1 × 1` matrix `G`, reals `L, α, β₁, β₂` and `N` such that `C` satisfies the joint
Borel measurability of §2.3, Assumption 2.2 for every `ℱ₀`-measurable square-integrable `ξ₀`,
Assumption 2.3 with `L`, the rank condition and Assumption 2.5 with `G, α, β₁, β₂`, and
`Convention31` fails on the grid of `N` steps with `G, L, β₁, β₂`.

Correspondence:

* "the `dt`-a.e. conditions of Assumptions 2.3 and 2.5": `Assumption23` and `Assumption25`
  (interior conditions for almost every `t`, terminal conditions), with the remaining standing
  assumptions.
* "do not by themselves imply the corresponding conditions at those nodes": `¬ Convention31` with
  the same `G, L, β₁, β₂`, the literal negation of the implication. The proof gives failure for
  every choice of constants, which the proposition does not state.
* The quantification over every setting before the existential: the printed claim on the paper's
  basis is its instance.

Disagreement considered: whether the existential should hold for every `n, m`. The sentence prints
no dimension, and the manuscript supported it at `9d76681b` by a scalar example; the proposition
fixes `n = m = 1` and takes every `d`. Reading the sentence for each fixed `n, m` asks more than is
printed.

Witness: `Dissertation.Acceptance.B.conv_nodewise_not_implied_hypotheses`: the paper's basis (a
probability space carrying a Lévy driver with `d = 1` and `ν = δ₀` and an independent `𝒢₀`) and
`T = 1` meet the hypotheses. The proof's coefficients are the linear benchmark at `G = 1`,
`ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1` with `y|y|` added to the drift at `T/2`, which fails
`Convention31` on the grid of two steps (at the node `T/2`); the manuscript does not print them.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.conv_nodewise_not_implied ed839d34f480cba14dbe0616afb834ca by=claude-author source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

## Lemma 3.4, the one-step Kunita–Watanabe projection: `Dissertation.PaperSpec.B.lem_kw`

Manuscript (body.tex:463–478): "Let `R ∈ L²(Ω, ℱ_{t_{i+1}}; ℝᵐ)` with `Eᵢ[R] = 0`. Under
Definition 3.3, `R` decomposes uniquely as `R = Z ΔWᵢ + ∫_E U(e) ΔÑᵢ(de) + ΔM`, where
`Z ∈ L²(Ω, ℱ_{tᵢ}; ℝ^{m×d})`, `U ∈ L²(Ω, ℱ_{tᵢ}; L²(ν; ℝᵐ))`, `ΔM ∈ L²(Ω, ℱ_{t_{i+1}}; ℝᵐ)`
admissible. Here `Z` is explicit and `U` characterised weakly: `Z = τ⁻¹ Eᵢ[R ΔWᵢᵀ]`,
`Eᵢ[⟨R, ∫ a ΔÑᵢ⟩] = τ ∫ ⟨U(e), a(e)⟩ ν(de)` for every square-integrable `ℱ_{tᵢ}`-measurable
test integrand `a`."

Proposition: on the enlarged basis of a Lévy driver, for every step `τ > 0`, grid index `i` and
`R` with `m` coordinates, square integrable, measurable at `t_{i+1}` and conditionally centred at
`tᵢ`, there are `Z, U, ΔM` forming a decomposition (`IsKWDecomp`) in every coordinate; any other
decomposition agrees with it almost surely; `Zⱼ = τ⁻¹ Eᵢ[R ΔWᵢʲ]`; the weak jump formula holds
for every test integrand `a`; and any square-integrable `ℱ_{tᵢ}`-measurable `U'` satisfying the
weak jump formula equals `U` almost surely.

Correspondence: the vector statement is taken coordinatewise, which is how the printed `Z, U, ΔM`
act (the conditions of Definition 3.3 are coordinatewise). The last clause makes "characterised
weakly" precise: the weak formula determines `U`.

Witness: `Dissertation.Acceptance.B.lem_kw_hypotheses` (`R = (ΔW₀)² − τ` on a Lévy driver).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.lem_kw ed839d34f480cba1864015f1a58d3582 by=claude-author source=B:lem:kw@45c397856aa8d6c02072278f7c1734c3178fcec3f3879ab38d69651ea4bee2cf source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.lem_kw--claude-auditor--2026-10-19T04_08_29Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.lem_kw ed839d34f480cba1864015f1a58d3582 by=claude-auditor source=B:lem:kw@45c397856aa8d6c02072278f7c1734c3178fcec3f3879ab38d69651ea4bee2cf source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e -->

## §3, uniqueness of the backward decomposition: `Dissertation.PaperSpec.B.sec3_kw_unique`

Manuscript (body.tex:354–359): "The backward equation (3.4) rearranges to
`ΔŶᵢ + fᵢτ = Ẑᵢ ΔWᵢ + ∫ Ûᵢ ΔÑᵢ + ΔM̂ᵢ`, whose right-hand side is the Kunita–Watanabe
decomposition, unique by Lemma 3.4."

Proposition: two decompositions `(Z, U, ΔM)` and `(Z', U', ΔM')` of the same `R` agree almost
surely in all three slots, the jump slot included.

Correspondence: the uniqueness clause of Lemma 3.4 for one coordinate, stated for arbitrary `R`
(the backward residual being one instance).

Witness: `Dissertation.Acceptance.B.sec3_kw_unique_hypotheses` (a decomposition of
`(ΔW₀)² − τ`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec3_kw_unique ed839d34f480cba17588314fdf13461f by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec3_kw_unique--claude-auditor--2026-10-19T04_07_36Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec3_kw_unique ed839d34f480cba17588314fdf13461f by=claude-auditor -->

## §3, the orthogonal component need not vanish: `Dissertation.PaperSpec.B.sec3_orthogonal_witness`

Manuscript (body.tex:482–488): "For `d ≥ 1`, `ΔMᵢ = ((ΔWᵢ⁽¹⁾)² − τ)e₁` is centred and orthogonal
to both `ΔWᵢ` and the compensated-Poisson increments, hence a nonzero admissible increment in the
sense of Definition 3.3."

Proposition: on the enlarged basis, for every `τ > 0`, step `i` and Brownian coordinate `j`,
`(ΔWᵢʲ)² − τ` is an admissible increment, has energy `2τ²`, and is not almost surely zero.

Correspondence: the printed increment in the coordinate `j` (the printed `e₁` places it in the
first backward coordinate); "nonzero" is read as not almost surely zero, and the energy `2τ²`
quantifies it.

Witness: `Dissertation.Acceptance.B.sec3_orthogonal_witness_hypotheses`: a probability space
carrying a Lévy driver with `d = 1` and `ν = δ_∗`, independent of `𝒢₀ = ⊥` (`LevyDriver.exists`),
with `τ = 1 > 0` and, at `N = 1`, a step `i` and a coordinate `j`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec3_orthogonal_witness ed839d34f480cba1b323890640a3de8b by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.sec3_orthogonal_witness--claude-auditor--2026-10-19T04_06_15Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec3_orthogonal_witness ed839d34f480cba1b323890640a3de8b by=claude-auditor -->

## §2.2, independence of the representatives: `Dissertation.PaperSpec.B.sec2_reps_invariant`

Manuscript (body.tex:156–161): "Since `Z` and `U` are fixed predictable representatives of their
`L²(dt ⊗ dP)` and `L²(dt ⊗ dP ⊗ ν)` classes, all coefficient identities involving `Z, U` and the
law flows `s ↦ μ_s, s ↦ μ_s⁻` are understood `dt`-a.e.; those flows are Borel and the identities are
independent of the chosen representatives (Lemma A.1 of the well-posedness paper)."

Proposition: if `Z = Z'` `dP ⊗ dt`-a.e. and `U = U'` `dP ⊗ dt ⊗ ν`-a.e. on `[0, T]`,
coordinatewise, and `ρ, ρ'` are versions of the law flows of `(X, Y, Z, U)` and `(X, Y, Z', U')`
(their laws agree with the laws of the tuples for a.e. `s`), then `ρ_s = ρ'_s` for a.e. `s`, and for
every function `ψ` of time, tuple and law, `ψ(s, Θ_s(ω), ρ_s) = ψ(s, Θ'_s(ω), ρ'_s)` for
`dP ⊗ ds`-a.e. `(ω, s)`.

Correspondence: "coefficient identities" are evaluations `ψ` of a coefficient (or any function of
time, tuple and law) along the tuple and the flow; `ψ` is arbitrary, so every coefficient and every
identity built from them is covered. `X, Y` are arbitrary processes, so the left-limit flow
`s ↦ μ_s⁻` is covered by applying the proposition to `X_-, Y_-`. Borel measurability of the flows
is a separate statement (`sec2_reps_flows`).

Witness: `Dissertation.Acceptance.B.sec2_reps_invariant_hypotheses` (the law flow of an arbitrary
tuple on a one-point space, with `Z' = Z`, `U' = U`).

Verdict: broader (arbitrary processes, with no predictability, adaptedness or path property, any
function `ψ` of time, tuple and law, and any versions of the law flows), the printed independence
being its instance at the solution's state and value processes (or their left limits), two
predictable representatives of `Z, U`, the coefficients `b, σ, h, f` and the Borel law flows; for
the independence half of the sentence, the Borel property being `sec2_reps_flows`.

<!-- spec-review: Dissertation.PaperSpec.B.sec2_reps_invariant ed839d34f480cba184c9d1f8d6f2b814 by=claude-author -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec2_reps_invariant--claude-auditor--2026-10-19T04_07_07Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec2_reps_invariant ed839d34f480cba184c9d1f8d6f2b814 by=claude-auditor -->

## Remark 3.2(i), time regularity reaches the nodes: `Dissertation.PaperSpec.B.rem_nodewise_regular`

Manuscript (body.tex:373–379): "The nodewise conditions imposed in Convention 3.1 are automatic
under the coefficient time-regularity of Assumption 6.4 ... the `dt`-a.e. structural inequalities
extend to every `t < T`. ... Since the discrete coefficients are evaluated only at
`tᵢ ≤ t_{N−1} < T`, the endpoint `T` does not arise."

Proposition: on the enlarged basis, for `n, m ≥ 1`, `T > 0`, under (2.3) of the well-posedness
paper, Assumptions 2.2–2.5 and Assumption 6.4, the interior bound of Assumption 2.3 and (2.7) of the
well-posedness paper hold at every `t ∈ [0, T)` with the same constants, and Convention 3.1 holds on
every grid.

Correspondence: "automatic" is read as: Convention 3.1 follows on every grid with the constants of
Assumptions 2.3 and 2.5; the first conclusion is the printed extension to every `t < T`.

Witness: `Dissertation.Acceptance.B.rem_nodewise_regular_hypotheses` (the benchmark of
Theorems 4.1–4.3, time independent).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.rem_nodewise_regular ed839d34f480cba15f800267f38e4145 by=claude-author source=B:rem:nodewise@d4ed3302cab6695f54207033853ea627f3253d5138182be775c11cd25c6a6e72 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.rem_nodewise_regular--claude-auditor--2026-10-19T04_09_10Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_nodewise_regular ed839d34f480cba15f800267f38e4145 by=claude-auditor source=B:rem:nodewise@d4ed3302cab6695f54207033853ea627f3253d5138182be775c11cd25c6a6e72 -->

## Remark 6.5, Hölder coefficients: `Dissertation.PaperSpec.B.rem_omega_holder`

Manuscript (body.tex:889–898): "suppose that, for some `a > 0`, each `ψ ∈ {b, σ, h, f}` is
growth-weighted `a`-Hölder in time, `‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ ≤ C_ψ |t − s|^a (1 + |θ| +
W₂(μ, δ₀))` (`s, t ∈ [0, T]`) ... Then `ω(τ) ≤ C τ^a` with `C = max_ψ C_ψ`. Hence `a ≥ 1/2` gives
the `O(τ^{1/2})` rate required in [the continuous rate condition]." (and, before: Assumption 6.4 "is implied by Hölder
continuity in time")

Proposition: for `a > 0`, nonnegative constants and growth-weighted `a`-Hölder coefficients,
Assumption 6.4 holds, `ω(τ) ≤ max_ψ C_ψ τ^a` for every `τ ≥ 0`, and for `a ≥ 1/2`,
`ω(τ) ≤ max_ψ C_ψ τ^{1/2}` on `[0, 1]`.

Correspondence: the constants are taken nonnegative, as constants of an upper bound; the
`O(τ^{1/2})` rate is stated as the explicit bound on `[0, 1]`.

Witness: `Dissertation.Acceptance.B.rem_omega_holder_hypotheses` (the benchmark, time independent,
is growth-weighted `1`-Hölder with constant `0`; a degenerate instance).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.rem_omega_holder ed839d34f480cba14688fddf3ad3a537 by=claude-author source=B:rem:omega-verify@722898540c27188af1c1d17f5f08145d6b9ff785494fb85394697e859bc49326 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.rem_omega_holder--claude-auditor--2026-10-19T04_06_13Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_omega_holder ed839d34f480cba14688fddf3ad3a537 by=claude-auditor source=B:rem:omega-verify@722898540c27188af1c1d17f5f08145d6b9ff785494fb85394697e859bc49326 -->

## Remark 6.5, time-independent coefficients: `Dissertation.PaperSpec.B.rem_omega_independent`

Manuscript (body.tex:899): "If the coefficients are time-independent then `ω ≡ 0`".

Proposition: if `b, σ, h, f` do not depend on time on `[0, T]`, then `ω(τ) = 0` for every `τ`.

Witness: `Dissertation.Acceptance.B.rem_omega_independent_hypotheses` (the benchmark).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.rem_omega_independent ed839d34f480cba1ebdaaa645513bdc0 by=claude-author source=B:rem:omega-verify@722898540c27188af1c1d17f5f08145d6b9ff785494fb85394697e859bc49326 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.rem_omega_independent--claude-auditor--2026-10-19T03_54_54Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_omega_independent ed839d34f480cba1ebdaaa645513bdc0 by=claude-auditor source=B:rem:omega-verify@722898540c27188af1c1d17f5f08145d6b9ff785494fb85394697e859bc49326 -->

## Proposition C.2, the population/plug-in bridge: `Dissertation.PaperSpec.B.prop_lawbridge`

Manuscript (`paper/appendices.tex:863–887`): "Let Assumption C.1 hold, fix a candidate tuple
`Θ ∈ 𝒮_π`, and let `ϱ = (ϱᵢ)_{i<N} ⊂ 𝒫₂(ℋ)`, `ϱ_N ∈ 𝒫₂(ℝⁿ)` be any law flow. ... Then, with a
universal `C`, `|√Eπ^plug(ϱ) − √Eπ| ≤ C L_μ (1 + T) 𝒲(ϱ)`, and consequently
`Eπ ≤ 2 Eπ^plug(ϱ) + C L_μ² (1 + T)² 𝒲(ϱ)²`, `Eπ^plug(ϱ) ≤ 2 Eπ + C L_μ² (1 + T)² 𝒲(ϱ)²`."

Proposition: there is `K > 0`, chosen before the basis, the dimensions, the coefficients, the
candidate and the flow, such that over the paper's filtration (a Lévy driver and an independent
`𝒢₀`), for coefficients satisfying (2.3) of the well-posedness paper, the terminal Lipschitz bound
(2.6) of the well-posedness paper with some `L` and Assumption C.1 with `L_μ`, on every grid
`τ = T / N > 0` at whose nodes `tᵢ`, `i < N`, the interior bound of Assumption 2.3 holds with `L`,
for every candidate `Θ`, initial datum `ξ₀`, interior flow `ϱ` and terminal law `ρ`: the three
displays hold with `C = K` and `𝒲(ϱ) = lawGap Θ ϱ ρ`.

Correspondence:

* "Universal `C`": `K` is quantified first. One constant serves the three displays; the
  manuscript's `C` of the squared forms is another universal constant, which a single larger `K`
  covers.
* The flow `(ϱᵢ)_{i<N}`, `ϱ_N` is the pair `ϱ`, `ρ`; `Θ ∈ 𝒮_π` is `HVecCand`; `Eπ`, `Eπ^plug`
  and `𝒲(ϱ)` are `Epi`, `EpiPlug` and `lawGap` (`definitions.md`).
* The hypotheses: the manuscript states the proposition inside the standing framework,
  Assumptions 2.2–2.5 on the enlarged basis (§2.1) and Convention 3.1 for the discrete results.
  The proposition asks only (2.3) of the well-posedness paper, (2.6) of the well-posedness paper and
  the interior Lipschitz bound at the nodes, under which every residual of Definition 3.9 is square
  integrable, besides Assumption C.1: no monotonicity, no Assumption 2.2 and no interior bound at
  the other times. All of these are implied by the standing framework, so the printed proposition is
  an instance. `L_μ ≥ 0` is not assumed; Assumption C.1 forces it as soon as `P₂(H)` has two laws.
* `ξ₀` is any map; the paper's `ξ₀ ∈ L²(Ω, ℱ₀)` is an instance.

Witness: `Dissertation.Acceptance.B.prop_lawbridge_hypotheses`: on the instance of
`sec4_hypotheses` (`T = 1`, one mark), the linear benchmark at the reported parameters satisfies
(2.3) of the well-posedness paper, (2.6) of the well-posedness paper with `L`, Assumption C.1 with
`L_μ = max(|ā| + |c̄| ‖G‖, |Ḡ| ‖G‖)`, and the interior bound at the nodes of every grid of `N ≥ N₀`
steps. Not degenerate.

Verdict: broader (the interior Lipschitz bound only at the nodes, no monotonicity or
Assumption 2.2, any initial datum), the printed proposition being its instance under the
standing assumptions and Convention 3.1.

<!-- spec-review: Dissertation.PaperSpec.B.prop_lawbridge ed839d34f480cba1c2def165c6b41baf by=claude-author source=B:prop:lawbridge@b35808043487acad4552110d279f5e6cd426359189ab79fff9fc78665695e170 -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.prop_lawbridge--claude-auditor--2026-10-19T08_05_51Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.prop_lawbridge ed839d34f480cba1c2def165c6b41baf by=claude-auditor source=B:prop:lawbridge@b35808043487acad4552110d279f5e6cd426359189ab79fff9fc78665695e170 -->

## Remark C.3, the two-sided estimate with a frozen pilot law: `Dissertation.PaperSpec.B.rem_lawplugin`

Manuscript (appendices.tex:912–923): "Let `C_rel` denote the reliability constant in Theorem 4.2,
set `K_μ := C L_μ (1 + T)`, and write `𝒲 := 𝒲(ϱ^A)`. Combining Proposition C.2 with Theorem 4.2 on
grids satisfying the reliability restriction gives
`C_eff⁻¹ (√Eπ^plug − K_μ 𝒲)₊² ≤ Dπ ≤ C_rel (√Eπ^plug + K_μ 𝒲)²`."

Proposition: there are `K > 0`, functions `τ₀`, `C_rel` of `(L, T, ‖G‖, c_G, α, β₁, β₂)` and the
rank case `compare m n`, and a function `C_eff` of `(L, T)`, all chosen before the model, such
that under the hypotheses of `thm_rel`: `τ₀`, `C_rel` and `C_eff` are positive at the data, and
for every `L_μ ≥ 0` with Assumption C.1, every `N ≥ 1` with `0 < T / N < τ₀` at which
Convention 3.1 holds, every exact discrete solution `Θπ` with initial value `ξ₀`, every candidate
`Θ`, interior flow `ϱ` and terminal law `ρ`: the two displayed bounds hold with
`K_μ = K L_μ (1 + T)` and `𝒲 = lawGap Θ ϱ ρ`.

Correspondence:

* "`K_μ := C L_μ (1 + T)`" with `C` the universal constant of Proposition C.2: `K` is that
  constant, quantified first.
* "The reliability restriction": `τ₀` and `C_rel` are functions of the same data as in `thm_rel`;
  the hypotheses, the grid and `Θπ` are read as in `thm_rel`.
* `C_eff`: the proposition asks for a positive function of `(L, T)` and does not restate the
  growth bound of Theorem 4.1; the remark uses `C_eff` only as a positive constant.
* `(·)₊` is `max(·, 0)`. The pilot flow `ϱ^A` is any flow: the bound is deterministic in the flow,
  and the sample split only makes the flow independent of the scoring batch.

Witness: `Dissertation.Acceptance.B.rem_lawplugin_hypotheses`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.rem_lawplugin ed839d34f480cba1dd05b4e414bebb8c by=claude-author source=B:rem:lawplugin@03ce0ca48d5cb9b39c7c61f3ddf2744f893542111cb7bb1a444708d9323c848f -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.rem_lawplugin--claude-auditor--2026-10-19T04_10_23Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_lawplugin ed839d34f480cba1dd05b4e414bebb8c by=claude-auditor source=B:rem:lawplugin@03ce0ca48d5cb9b39c7c61f3ddf2744f893542111cb7bb1a444708d9323c848f -->

## Remark D.4, joint admissibility of the linear benchmark: `Dissertation.PaperSpec.B.rem_joint_admiss`

Manuscript (appendices.tex:1168–1215): "one set of data serves every hypothesis at once: the
coefficients, the matrix `G` and the constants `α = 1`, `β̂₁ := min{β₁, λ_min}`,
`β̂₂ := min{β₂, λ_min}`, `L := max{β₁‖G‖, β₂‖G‖, |ā| + |c̄| ‖G‖, ‖G‖ max{1, |Ḡ|}}`, with
`λ_min > 0` the smallest eigenvalue of the 2×2 dissipation matrix of Remark D.2, satisfy
Assumptions 2.3 and 2.5, Convention 3.1 for every `N`, and Assumption C.1 with `L_μ = L`";
"the coefficient modulus of Assumption 6.4 is `ω ≡ 0`".

Proposition: under the hypotheses of `rem_direct_benchmark_mono` and for `ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)`,
with `λ = benchLambdaMin` and `L` the printed maximum: `λ > 0`, the benchmark coefficients satisfy
(2.3) of the well-posedness paper, Assumption 2.2 with `ξ₀`, Assumption 2.3 with `L`, Assumption 2.5
with `G`, `α = 1` and `(min(β₁, λ), min(β₂, λ))`, Convention 3.1 with these constants for every `N`,
Assumption C.1 with `L_μ = L`, and `ω(τ) = 0` for every `τ`.

Correspondence: the hypotheses are those of Remark D.2, under which `λ_min > 0`. (2.3) of the
well-posedness paper and Assumption 2.2 are added to "every hypothesis"; they are the remaining
hypotheses of Theorem 4.3. `‖G‖` is the operator norm `‖GX G‖`.

Witness: `Dissertation.Acceptance.B.rem_joint_admiss_hypotheses` (`G = 1`, `ā = c̄ = 1/5`,
`β₁ = β₂ = 1`, as for Remark D.2; `ξ₀ = 0`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.rem_joint_admiss ed839d34f480cba18222393b19492a08 by=claude-author source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 source=B:rem:joint-admiss@a14e224bf5726c39e68e5e51fe621ff64f5b7252940aef85b05dce2f499403df -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.rem_joint_admiss--claude-auditor--2026-10-19T04_08_34Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_joint_admiss ed839d34f480cba18222393b19492a08 by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 source=B:rem:joint-admiss@a14e224bf5726c39e68e5e51fe621ff64f5b7252940aef85b05dce2f499403df -->

## Appendix D.2, admissibility of the inventory benchmark: `Dissertation.PaperSpec.B.app_inventory_admissible`

Manuscript (appendices.tex:1066–1106): "The benchmark satisfies Assumptions 2.2–2.5, so
Theorem 4.3 applies. Take `G = 1` ... One obtains `β₁ = 0`, `β₂ = min{Q, Q̄} > 0` and terminal
`α = min(Q_T, Q̄_T) > 0`, under cost-positivity `Q, Q̄, R, Q_T, Q̄_T > 0` alone."

Proposition: for `n ≥ 1`, `T > 0`, `R, Q, Q̄, Q_T, Q̄_T > 0`, any `κ, ā`, constant `σ₀, h₀` and
`ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)`, the inventory coefficients satisfy (2.3) of the well-posedness paper,
Assumption 2.2, Assumption 2.3 with `L = max(inventoryLip, inventoryLipT)`, Assumption 2.5 with
`G = 1`, `α = min(Q_T, Q̄_T)`, `β₁ = 0`, `β₂ = min(Q, Q̄)`, Convention 3.1 for every `N`, Assumption
C.1 with `L_μ = L`, and Assumption 6.4.

Correspondence: the manuscript treats the scalar case `n = m = d = 1`; the proposition holds for
every `n ≥ 1` with `G` the identity, which contains it. "Alone" is the absence of any hypothesis
on `κ` and `ā`. The manuscript prints no `L`; the proposition supplies one. Assumption 2.4 with
`G = 1` is immediate (`c_G = 1`). Convention 3.1, Assumption C.1 and Assumption 6.4 are added: the
coefficients do not depend on `t`.

Witness: `Dissertation.Acceptance.B.app_inventory_admissible_hypotheses` (the costs behind the
reported constants, `Q = 1`, `Q̄ = 4/5`, `Q_T = 9/10`, `Q̄_T = 7/10`, with `R = 1`, `T = 1`,
`n = 1`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.app_inventory_admissible ed839d34f480cba1b9e9d250aee689f5 by=claude-author source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.app_inventory_admissible--claude-auditor--2026-10-19T04_08_16Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_inventory_admissible ed839d34f480cba1b9e9d250aee689f5 by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 -->

## Proposition C.2, no quadratic absolute-difference bound: `Dissertation.PaperSpec.B.prop_lawbridge_no_quadratic`

Manuscript (appendices.tex:907–909): "The change in the *squared* functional is generically first
order in the law error through the residual cross-terms, so no absolute-difference `O(W₂²)` bound
holds without cancellation."

Proposition: on any probability space carrying a Lévy driver with `d = 1` and an initial
`σ`-algebra independent of it, for every `K ≥ 0` there are coefficients on `n = m = d = 1`
satisfying (2.3) of the well-posedness paper, Assumption 2.3 with `L = 1`, Assumption C.1 with
`L_μ = 1` and the interior bound of Assumption 2.3 at the node of the one-step grid of `[0, 1]`, a
candidate, an interior flow and a terminal law with `0 < 𝒲 ≤ 1` and `|Eπ^plug − Eπ| > K 𝒲²` (initial
datum `0`).

Correspondence: "no absolute-difference `O(W₂²)` bound holds": for no constant `K` does
`|Eπ^plug − Eπ| ≤ K 𝒲²` hold over the class of Proposition C.2, already with unit constants, one
step, `T = 1` and `𝒲 ≤ 1`, on every basis. "Generically first order ... through the residual
cross-terms" is the mechanism: a nonzero terminal residual against a terminal mean coefficient
gives `(1 − ε)² − 1 = −2ε + ε²`. The proposition states the impossibility, not the genericity.

Witness: `Dissertation.Acceptance.B.prop_lawbridge_no_quadratic_hypotheses` (a Lévy driver with
`d = 1`, `ν = δ₀` and `𝒢₀ = ⊥`).

Verdict: faithful, for the impossibility; "generically" is not formalised.

<!-- spec-review: Dissertation.PaperSpec.B.prop_lawbridge_no_quadratic ed839d34f480cba115ce28fabe0d3cc2 by=claude-author source=B:prop:lawbridge@b35808043487acad4552110d279f5e6cd426359189ab79fff9fc78665695e170 -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.prop_lawbridge_no_quadratic--claude-auditor--2026-10-19T04_09_02Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.prop_lawbridge_no_quadratic ed839d34f480cba115ce28fabe0d3cc2 by=claude-auditor source=B:prop:lawbridge@b35808043487acad4552110d279f5e6cd426359189ab79fff9fc78665695e170 -->

## Remark 3.2, the representatives fixed on the exceptional null set: `Dissertation.PaperSpec.B.rem_nodewise_redefine_exceptional`

Manuscript (`paper/body.tex:384–405` at `7bff188a`): "Without Assumption 6.4, fix the coefficient
representatives on the exceptional Lebesgue-null set by setting
`(b, σ, h, f) := (−β₁G*y, −β₁G*z, −β₁G*u, β₂Gx)`, `θ = (x, y, z, u) ∈ H`. These maps are linear
and law-independent, satisfy the interior monotonicity inequality of Assumption 2.5 with equality,
and are Lipschitz with constant at most `L̂ := max{L, β₁‖G‖, β₂‖G‖}`. The fixed representatives
therefore satisfy the nodewise conditions of Convention 3.1 with constants independent of the
grid. For this choice of representative, all discrete constants and mesh restrictions use `L̂` in
place of `L`." Convention 3.1 (`body.tex:368–373`): the scheme evaluates fixed pointwise Borel
representatives of `b, σ, h, f` at the nodes; the `dt`-a.e. conditions of Assumptions 2.3 and 2.5
do not by themselves give the conditions at the nodes; the discrete results use representatives
satisfying the relevant inequalities at every node, with constants uniform in the grid.

Reading of the passage: the coefficients are those of the paper under Assumptions 2.2–2.5 (with
`L`, `G`, `α`, `β₁`, `β₂`) without Assumption 6.4, so their interior conditions hold only for
almost every `t ∈ [0, T]`. "The exceptional Lebesgue-null set" is a null set of times of `[0, T]`
off which the given coefficients satisfy those conditions, the interior bound of Assumption 2.3
with `L` and the interior inequality of Assumption 2.5 with `G, β₁, β₂`; the article presupposes
one, which the `dt`-a.e. conditions give, and the paper fixes none in particular, so the sentence
holds of each. The representative is the linear maps on that set and the given coefficients off
it, with the same terminal function. "Therefore" derives the nodewise conditions from the two
preceding facts: at a node in the set the linear maps meet them with `L̂` (the sentence before), at
a node off it the given coefficients meet them with `L ≤ L̂`, because the set is exceptional for
them. "The nodewise conditions of Convention 3.1 with constants independent of the grid" is
`Convention31` (reviewed) on every grid with one set of constants: `L̂` for the bound of Assumption
2.3, `G, β₁, β₂` for the inequality of Assumption 2.5. The last sentence says how the discrete
results are applied to this representative, with `L̂` as their Lipschitz constant; it asserts
nothing further.

Proposition: on the enlarged basis of a Lévy driver with an independent `𝒢₀`, for `n, m ≥ 1`,
`T > 0` and coefficients `C` satisfying the joint Borel measurability of §2.3, Assumption 2.2 with
`ξ₀`, Assumption 2.3 with `L`, the rank condition and Assumption 2.5 with `G, α, β₁, β₂`:
(a) there is a measurable `S ⊆ [0, T]` with `volume S = 0` such that at every `t ∈ [0, T]` not in
`S`, `C` satisfies `LipInteriorAt` with `L` and `Mono27At` with `G, β₁, β₂`; and (b) for every
measurable `S ⊆ [0, T]` with `volume S = 0` and these two conditions at every `t ∈ [0, T]` not in
`S`, `redefineOn C S G β₁ β₂` (the maps of `linearGenerator G β₁ β₂` at times in `S`, those of `C`
at the others, the terminal function of `C`) satisfies `Convention31` on the grid of `N` steps,
for every `N`, with `max(L, β₁‖G‖, β₂‖G‖)`, `G`, `β₁`, `β₂`.

Correspondence:

* "the exceptional Lebesgue-null set": in (b), every `S` that is one: Lebesgue-null, contained in
  `[0, T]`, the interval of the `dt`-a.e. conditions, and with `C` satisfying the interior
  conditions of Assumptions 2.3 and 2.5, with their constants, at every time of `[0, T]` off it.
  The last hypothesis ties `S` to `C`: the set of the nodes of all grids, off which the conditions
  may fail, is not one in general. Measurability of `S` is not printed; it keeps the fixed
  representatives jointly Borel (`coeffBorelW2_redefineOn` in the implementation), as the pointwise
  Borel representatives of Convention 3.1 are. Read for every such set, the sentence is stronger
  than for one chosen set, which (a) and (b) give together.
* That such a set exists, which the remark presupposes with "the" and the `dt`-a.e. conditions
  give: (a).
* "fix the coefficient representatives on [it] by setting `(b, σ, h, f) := …`": `redefineOn`
  (reviewed) with `linearGenerator` (reviewed); the terminal function is not a coefficient
  evaluated at a time and is kept.
* "therefore satisfy the nodewise conditions of Convention 3.1": `Convention31` for the
  redefinition, concluded from the hypotheses of (b) alone, as the printed "therefore" concludes it
  from the two facts above. "Lipschitz with constant at most `L̂`" and the identity of the pairing
  are the separate clause `rem_nodewise_linear_Lhat`.
* "with constants independent of the grid": `L̂, G, β₁, β₂` are fixed before `N`, which is
  quantified last. `L̂ = max{L, β₁‖G‖, β₂‖G‖}` is `max L (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖))`, with
  `‖G‖` the operator norm.
* "For this choice of representative, all discrete constants and mesh restrictions use `L̂` in
  place of `L`": no assertion of its own; the node constant in (b) is `L̂`.
* The proposition replaces `rem_nodewise_redefine_nodes` as the clause of this sentence. That one
  asserted only that some measurable null set `S` exists for which the redefinition satisfies
  Convention 3.1 with `L̂`; nothing tied `S` to `C`, so it held trivially (the countable set of the
  nodes of all grids is such a set), and it did not state the "therefore".

Witness: `Dissertation.Acceptance.B.rem_nodewise_redefine_exceptional_hypotheses`: on the paper's
basis (a Lévy driver with `d = 1`, `ν = δ₀`, an independent `𝒢₀`) with `T = 1` and the initial
datum of law `𝒩(0, 1)` of Theorems 4.1–4.3, the coefficients `C` are the reported linear benchmark
(`n = m = 1`, `G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2`) with `y|y|` added to the
drift at `1/2`; they satisfy the joint Borel measurability and Assumptions 2.2–2.5 with the
benchmark's constants, and `S = {1/2}` is a measurable null subset of `[0, 1]` off which their
interior conditions hold at every time of `[0, 1]` with those constants: every hypothesis of (b).
`S` is not empty, and at its point the interior bound of Assumption 2.3 fails for every constant
and the interior inequality of Assumption 2.5 with `G = 1` for all constants, so the redefinition
changes the coefficients at a node (`t_k = 1/2` of every grid with `2k` steps) where they fail the
nodewise conditions. Not degenerate.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.rem_nodewise_redefine_exceptional ed839d34f480cba1a67ee74b172d920b by=claude-author source=B:rem:nodewise@119dd0b96c0b445359a20c874850e3798eb634f52070c022c9f55330ca12bef1 -->

## §6 preamble, the continuous comparator: `Dissertation.PaperSpec.B.sec6_continuous_wellposed`

Manuscript (body.tex:820–823): "Under Assumptions 2.2–2.5 the continuous system (B:eq:mvfbsdej)
admits a unique solution `Θ ∈ 𝒮` on the standing Brownian–Poisson basis, and the error below is
measured against it."

Proposition: on the enlarged basis, for `n, m, d ≥ 1`, `T > 0` and coefficients satisfying (2.3) of
the well-posedness paper and Assumptions 2.2–2.5 with `L, α, β₁, β₂, G`: there is a solution in `𝒮`
with initial datum `ξ₀`, and any two such solutions have indistinguishable `X` and `Y` on `[0, T]`
and `Z`, `U` equal in `H²_W`, `H²_N` (zero energy of the difference, coordinatewise).

Correspondence: "unique" is uniqueness up to the identifications of `𝒮`: indistinguishability
for the càdlàg components and equality `dt ⊗ dP` (and `⊗ ν`) for the integrands. The hypothesis
`d ≥ 1` (a nontrivial Brownian motion) is added; the manuscript's setting has a `d`-dimensional
Brownian motion and its examples all have `d ≥ 1`, so the proposition is weaker than the printed
sentence only for `d = 0`.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses` ((2.3) of the well-posedness paper and
Assumptions 2.2–2.5 at the benchmark, `d = 1`).

Verdict: faithful for `d ≥ 1`.

<!-- spec-review: Dissertation.PaperSpec.B.sec6_continuous_wellposed ed839d34f480cba167248c98a2fc7659 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.sec6_continuous_wellposed--claude-auditor--2026-10-19T04_09_20Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec6_continuous_wellposed ed839d34f480cba167248c98a2fc7659 by=claude-auditor -->

## Lemma 6.3, the path-regularity modulus vanishes: `Dissertation.PaperSpec.B.lem_regvanish`

Manuscript (body.tex:861–867): "Let Assumptions 2.2–2.3 hold and let `Θ = (X, Y, Z, U) ∈ 𝒮` be
any solution of (B:eq:mvfbsdej). Then `Reg(τ) → 0` as `τ → 0`."

Proposition: on the enlarged basis, for `n, m ≥ 1`, `T > 0`, coefficients satisfying (2.3) of the
well-posedness paper and Assumptions 2.2–2.3 with `L`, and every solution `(X, Y, Z, U)` in `𝒮` with
initial datum `ξ₀`: `Reg(T/N) → 0` as `N → ∞`.

Correspondence: `Reg(τ)` is defined on the uniform grid of step `τ = T/N` (Definition 6.2), so
`τ → 0` is `N → ∞`. `Reg` takes values in `[0, ∞]`; convergence to `0` there makes it finite
for large `N`. "Assumptions 2.2–2.3" include the standing measurability (2.3) of the well-posedness
paper.

Witness: `Dissertation.Acceptance.B.sec6_hypotheses` (the benchmark on the instance of
`sec4_hypotheses`, with the solution in `𝒮` given by `sec6_continuous_wellposed`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.lem_regvanish ed839d34f480cba11abcac44caceea88 by=claude-author source=B:lem:regvanish@70356520cb4cde579b8199c77e47083bd8f8e1a7449efba504d8d0a7b6c79472 source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.lem_regvanish--claude-auditor--2026-10-19T04_10_50Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.lem_regvanish ed839d34f480cba11abcac44caceea88 by=claude-auditor source=B:lem:regvanish@70356520cb4cde579b8199c77e47083bd8f8e1a7449efba504d8d0a7b6c79472 source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e -->

## Proposition 6.6, the discretisation error: `Dissertation.PaperSpec.B.prop_discerr`

Manuscript (body.tex:911–921): "Under Assumptions 2.2–2.5 and 6.4 and the standing Brownian–Poisson
basis, with `Θ = (X, Y, Z, U)` the unique continuous solution and `Θπ` the exact discrete Euler
solution, for all sufficiently small `τ`, `maxᵢ(E|X_{tᵢ} − Xπᵢ|² + E|Y_{tᵢ} − Yπᵢ|²) +
∑ᵢ τ(E|Žᵢ − Zπᵢ|²_F + E‖Ǔᵢ − Uπᵢ‖²_{L²(ν)}) + E|Mπ_N|² ≤ C(ω(τ)² + Reg(τ))`."

Proposition: there are functions `τ₀` of `(L, T, ‖G‖, c_G, α, β₁, β₂)` and the rank case and `K`
of the same and the solution's moment `M`, chosen before the model, such that on the enlarged
basis, for `n, m ≥ 1`, `T > 0`, coefficients satisfying (2.3) of the well-posedness paper and
Assumptions 2.2–2.5 and 6.4, and every solution in `𝒮` with initial datum `ξ₀`: `τ₀ > 0`, `K < ∞`,
and on every grid with `0 < T/N < τ₀`, every exact discrete solution `Θπ` with initial value `ξ₀`
satisfies `discErr ≤ K (ω(T/N)² + Reg(T/N))`.

Correspondence: "for all sufficiently small `τ`" is `T/N < τ₀`. "The exact discrete Euler
solution" is read as every tuple solving the scheme with the coefficients and initial value
`ξ₀`; by Theorem 3.8 there is exactly one. The manuscript does not say what `C` depends on; the
proposition makes it a function of the structural data and `M = freezeMoment`, finite for
solutions in `𝒮`, independent of `N`. "The unique continuous solution" is any solution in `𝒮`,
which is the same by `sec6_continuous_wellposed`.

Witness: `Dissertation.Acceptance.B.sec6_hypotheses`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.prop_discerr ed839d34f480cba1d0e96a8b11d06107 by=claude-author source=B:prop:discerr@d9d3bc73fe77178746af9fa418e852b5a8c8993dc5301517b2c254c3b4b19367 -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.prop_discerr--claude-auditor--2026-10-19T04_00_55Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.prop_discerr ed839d34f480cba1d0e96a8b11d06107 by=claude-auditor source=B:prop:discerr@d9d3bc73fe77178746af9fa418e852b5a8c8993dc5301517b2c254c3b4b19367 -->

## §6, the discrete orthogonal martingale vanishes: `Dissertation.PaperSpec.B.sec6_discrete_martingale_vanishes`

Manuscript (`paper/body.tex:924–926`, after Proposition 6.6): "The term `E|Mπ_N|²` records the
discrete orthogonal martingale, which has no continuous counterpart on the standing
Brownian–Poisson basis and vanishes as `τ → 0`."

Proposition: for every Lévy driver over the enlarged basis, `n, m ≥ 1`, `T > 0`, coefficients
with the joint Borel measurability of §2.3 and Assumptions 2.2, 2.3, 2.5 (a coupling of full rank)
and 6.4, and every continuous solution `(X, Y, Z, U)` in `𝒮` with initial datum `ξ₀`: for every
`ε > 0` there is `N₀` such that for every `N ≥ N₀` and every exact discrete solution `Θπ` on the
grid `τ = T / N` (solving the scheme, following the coefficients, `Xπ₀ = ξ₀` almost surely),
`∑_c E|Mπ_{c,N}|² ≤ ε`.

Correspondence:

* "Vanishes as `τ → 0`" is the `ε`–`N₀` form along the uniform grids `τ = T / N`, uniformly over
  the exact discrete solutions of each grid; by Theorem 3.8 a fine grid has exactly one, so the
  uniformity adds nothing to the limit of that one. `E|·|²` is the sum over the backward
  coordinates, as in the last term of `discErr` (Proposition 6.6).
* Hypotheses: the sentence prints none. It refers to the term of Proposition 6.6's bound, so the
  proposition takes the hypotheses of Proposition 6.6 as `prop_discerr` states them (Assumptions
  2.2–2.5 and 6.4, the joint Borel measurability, the standing basis and the continuous solution),
  which contain those of Lemma 6.3 (Assumptions 2.2–2.3 and a solution in `𝒮`) and Assumption
  6.4. The continuous solution is a hypothesis, as there; under the same assumptions it exists
  (`sec6_continuous_wellposed`, for `d ≥ 1`).
* "Records the discrete orthogonal martingale" names the term. "Has no continuous counterpart on
  the standing Brownian–Poisson basis" is not part of the proposition: it is the definition of the
  comparator (the solution of (1.1) carries no orthogonal martingale, so `discErr` measures `Mπ_N`
  against `0` and Definition 6.1 charges `M̂` in full, `contErr`), recorded in the scope note of
  `B:sec6:martingale-vanishes`.
* The manuscript prints no reason for the limit; the proof takes it from `prop_discerr`
  (`E|Mπ_N|² ≤ discErr ≤ K (ω(τ)² + Reg(τ))` for `τ < τ₀`) with `ω(τ) → 0` (Assumption 6.4) and
  `Reg(τ) → 0` (`lem_regvanish`), which is the reason a manuscript issue asks the text to state.

Witness: `Dissertation.Acceptance.B.sec6_discrete_martingale_vanishes_hypotheses`: the
sine-terminal benchmark of §8.1.3 at the experiments' values `β₂ = 1/2`, `a = 1`, `ε = 3/10`,
`k = 2`, `σ₀ = 1/2`, `h₀ = 0`, with `ν = δ₀`, `T = 1`, `ξ₀ = 0`, `G = 1`, `α = 2/5`, `β₁ = 0`:
every hypothesis, a continuous solution in `𝒮`, and beyond every `N₀` a grid whose exact discrete
solution has `E|Mπ_N|² > 0` (`sec8_sine_nonzero_M`). So the limit is not the trivial one of an
affine benchmark, whose exact martingale is `0`.

Verdict: faithful, with the hypotheses of Proposition 6.6 supplied (the sentence prints none) and
its reason in the proof.

<!-- spec-review: Dissertation.PaperSpec.B.sec6_discrete_martingale_vanishes ed839d34f480cba1108caac46322a2df by=claude-author source=B:sec6:martingale-vanishes@d61776f7ad9411190913ac5f7057ae1ca821829777b8fb752ca1cd3a69ffb995 -->

## Theorem 6.7, the continuous-time two-sided estimate: `Dissertation.PaperSpec.B.thm_cont`

Manuscript (body.tex:927–941): "Under Assumptions 2.2–2.5 and 6.4 and the standing Brownian–Poisson
basis, there are `0 < c ≤ C < ∞` and `τ₀ > 0` such that, for every `0 < τ < τ₀`,
`(c Eπ − C(ω(τ)² + Reg(τ)))₊ ≤ Dc ≤ C(Eπ + ω(τ)² + Reg(τ))`, where `ω` ... and `Reg(τ)` ... both
vanishing as `τ → 0` by Assumption 6.4 and Lemma 6.3. The constants depend on those of
Theorem 4.3 and on the continuous solution's `L²`-moment bound."

Proposition: there are functions `τ₀` of `(L, T, ‖G‖, c_G, α, β₁, β₂)` and the rank case and
`c, K` of the same and the moment `M` of the solution, chosen before the model, such that under
the hypotheses of `prop_discerr`: `τ₀ > 0`, `0 < c ≤ K < ∞`, `ω(T/N)² + Reg(T/N) → 0`, and on every
grid with `0 < T/N < τ₀` every candidate `Θ` satisfies both bounds, with `Eπ` at the initial datum
`ξ₀` and `Dc = contErr`.

Correspondence: `(·)₊` is truncated subtraction in `[0, ∞]`. "Depend on those of Theorem 4.3 and
on the `L²`-moment bound" is the dependence on the structural data, the rank case and `M`. The
vanishing of the remainder, which the theorem attributes to Assumption 6.4 and Lemma 6.3, is
stated as a conclusion. The candidate is any tuple of the candidate space; `Dc` is
Definition 6.1, reviewed in `definitions.md`.

Edge cases: `Eπ` reads the coefficients at the nodes through `HGridDrivers.incr` and `lawP2`,
whose conventions (`0` and `δ₀`) apply only off square-integrable values. The theorem has no node
hypothesis (no `Convention31`): under Assumption 6.4 the interior bound of Assumption 2.3 holds at
every `t < T` with the same `L` (Remark 3.2(i), `rem_nodewise_regular`), and with the joint Borel
measurability it puts the coefficient values along every candidate in `L²` (against the input
`(0, δ₀)`, `HVecTuple.memLp_evalS`), so neither convention is reached and `Eπ` is the printed
estimator. The `[0, ∞]`-valued terms (`contErr`, `ω`, `Reg`, the moment `M`) are the printed
quantities, finite for a solution in `𝒮`; `c` and `K` are functions of `M ∈ [0, ∞]`.

Witness: `Dissertation.Acceptance.B.sec6_hypotheses`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.thm_cont ed839d34f480cba157eda91ad6365ebe by=claude-author source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:thm:cont@3ec723c039750a0041389fd066c1a287928d12c302476f6aa025fbd8b4645f75 -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.thm_cont--claude-auditor--2026-10-19T04_01_26Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.thm_cont ed839d34f480cba157eda91ad6365ebe by=claude-auditor source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:thm:cont@3ec723c039750a0041389fd066c1a287928d12c302476f6aa025fbd8b4645f75 -->

## Remark 6.8, the `O(τ)` remainder: `Dissertation.PaperSpec.B.rem_cont_rate`

Manuscript (body.tex:946–954): "If in addition `ω(τ) = O(τ^{1/2})` and `Reg(τ) = O(τ)` as `τ ↓ 0`,
then (B:eq:cont) becomes `(c Eπ − Cτ)₊ ≤ Dc ≤ C(Eπ + τ)`, with `c` from Theorem 6.7 and a
possibly larger `C`."

Proposition: there are `τ₀, c, K` as in `thm_cont` and a function `K_rate` that may also depend on
the rate constants `K_ω, K_R`, all chosen before the model, such that under the hypotheses of
`thm_cont` the two-sided estimate of Theorem 6.7 holds with `τ₀, c, K`, and if moreover
`ω(T/N) ≤ K_ω (T/N)^{1/2}` and `Reg(T/N) ≤ K_R T/N` for all large `N` (`K_ω, K_R ≥ 0`), then
`c ≤ K_rate < ∞` and for all large `N` every candidate satisfies
`(c Eπ − K_rate T/N)₊ ≤ Dc ≤ K_rate (Eπ + T/N)`.

Correspondence: `O(·)` as `τ ↓ 0` along the uniform grids is a bound with an explicit constant for
all large `N`; "the same `c`" is the `c` of the first conjunct. "A possibly larger `C`" is
`K_rate ≥ c`, finite, depending also on `K_ω, K_R`. The estimate holds on all fine enough grids,
which the manuscript leaves implicit in "becomes". The rate hypotheses are in grid form:
`ω(T/N) ≤ K_ω (T/N)^{1/2}` and `Reg(T/N) ≤ K_R T/N` for all large `N`, along the uniform grids,
where the printed `ω(τ) = O(τ^{1/2})` is a condition as `τ ↓ 0` over all `τ`. The printed condition
implies the grid form, so the proposition assumes no more than printed; `Reg` is only defined on
the grids, where both readings agree.

Witness: `Dissertation.Acceptance.B.sec6_hypotheses`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.rem_cont_rate ed839d34f480cba1a1d5920c7b21059b by=claude-author source=B:rem:cont-rate@b80375877d587441500c1b965d2d769eeebb33adff66fd48c3b4291b5bd2c7fd source=B:rem:zfeedback@b60a2535e8b6840bf3eb9523612cbcdb6457dabe598c1c3b067909ed19907268 -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.rem_cont_rate--claude-auditor--2026-10-19T04_01_39Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.rem_cont_rate ed839d34f480cba1a1d5920c7b21059b by=claude-auditor source=B:rem:cont-rate@b80375877d587441500c1b965d2d769eeebb33adff66fd48c3b4291b5bd2c7fd source=B:rem:zfeedback@b60a2535e8b6840bf3eb9523612cbcdb6457dabe598c1c3b067909ed19907268 -->

## Proposition 8.2, the moduli of the linear benchmark: `Dissertation.PaperSpec.B.prop_benchreg_moduli`

Manuscript (body.tex:1241–1245): "For the linear benchmark the path-regularity modulus (B:eq:Reg)
satisfies `Reg(τ) = O(τ)`"; the proof (appendices.tex:943–982): "(i) the integrand projection
error is `O(τ²)` ... (ii) the state increment is `O(τ)` ... (iii) the value increment is `O(τ)`
... Summing, `Reg(τ) = O(τ)`"; Remark D.1 (`B:rem:benchreg-inf`, appendices.tex:984) extends
step (ii) to infinite activity.

Proposition: on the enlarged basis, for `n, m ≥ 1`, `T > 0`, data in the admissible range of
Remark D.2 (`G` of full rank, `β₁ > 0`, `β₂ ≥ 0` with `β₂ > 0` when `m > n`, `c̄, Ḡ ≥ 0`, the
determinant condition), any `σ₀`, `h₀`, any `σ`-finite `ν`, and every solution in `𝒮` of the
benchmark: there are finite `K_S, K_I, K_R` with, for every `N`, the state part of `Reg(T/N)` at
most `K_S T/N`, the integrand part at most `K_I (T/N)²` and `Reg(T/N) ≤ K_R T/N`.

Correspondence: `O(τ)` and `O(τ²)` along the uniform grids are bounds with constants independent
of `N`. The proposition holds for every `σ`-finite `ν`, so it also covers the infinite-activity
extension of Remark D.1. The constants depend on the solution (through its moments), as in the
printed proof. It is broader than the printed benchmark (`T = 1`, one mark of mass `ν(E)`): every
dimension, horizon, full-rank `G`, admissible data and σ-finite `ν`; the printed claim is its
instance at the benchmark's data, and Remark D.1's at `ν = nuInf Λ`, `h₀ = h χ_∞`.

Witness: `Dissertation.Acceptance.B.sec6_hypotheses` (a solution in `𝒮` of the benchmark at
`G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, which meet the determinant condition).

Verdict: broader (every dimension, horizon, full-rank `G`, admissible data and σ-finite `ν`), the
printed claim being its instance at the linear benchmark of §8.1.1.

<!-- spec-review: Dissertation.PaperSpec.B.prop_benchreg_moduli ed839d34f480cba179d56d3472731699 by=claude-author source=B:prop:benchreg@0f9fe74f0eeabdb496e3c7db2781a709e64bf234afafc5558e8f111d663f4ec3 source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:rem:zfeedback@b60a2535e8b6840bf3eb9523612cbcdb6457dabe598c1c3b067909ed19907268 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.prop_benchreg_moduli--claude-auditor--2026-10-19T04_09_21Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.prop_benchreg_moduli ed839d34f480cba179d56d3472731699 by=claude-auditor source=B:prop:benchreg@0f9fe74f0eeabdb496e3c7db2781a709e64bf234afafc5558e8f111d663f4ec3 source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:rem:zfeedback@b60a2535e8b6840bf3eb9523612cbcdb6457dabe598c1c3b067909ed19907268 -->

## Proposition 8.2, the first-order continuous estimate for the benchmark: `Dissertation.PaperSpec.B.prop_benchreg_continuous`

Manuscript (body.tex:1241–1245): "`Reg(τ) = O(τ)`, so (B:eq:cont-rate) holds on these instances";
(appendices.tex:980–981): "The benchmark coefficients are time-independent, so `ω ≡ 0`, and the
remainder `ω(τ)² + Reg(τ) = O(τ)`"; Remark D.1 (appendices.tex:984–1000): replacing the bound of
step (ii) by the compensated-Poisson isometry "gives `Reg(τ) = O(τ)` at `ν(E) = ∞`. Thus the
continuous `O(τ)` remainder of Theorem 6.7 holds for this benchmark", the weighted
infinite-activity benchmark of §8.1.5.

Proposition: under the hypotheses of `prop_benchreg_moduli`, for `ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)` and every
solution in `𝒮` with initial datum `ξ₀`, there are `τ₀ > 0` and `0 < c ≤ K < ∞` such that on every
grid with `0 < T/N < τ₀` every candidate satisfies `(c Eπ − K T/N)₊ ≤ Dc ≤ K (Eπ + T/N)`.

Correspondence:

* (B:eq:cont-rate) "on these instances": the constants are chosen per instance, after the data
  and the solution. The proof takes `c` to be the constant of Theorem 6.7 at the benchmark's
  Lipschitz constant; the proposition only asks for some positive `c`.
* Broader: every `n, m ≥ 1`, `d`, `T > 0`, `G` of full rank, `σ₀`, `h₀ ∈ L²(ν)`, σ-finite `ν` on a
  countably generated mark space, and data in the admissible range of Remark D.2. The printed
  benchmark (§8.1.1, `T = 1`, a single mark of mass `ν(E)`) is an instance, and so is the
  weighted infinite-activity benchmark of Remark D.1, `ν = nuInf Λ` with `h₀ = h χ_∞`: `nuInf Λ`
  is σ-finite and `h χ_∞ ∈ L²(ν)`, and the proof does not use `ν(E) < ∞`, which is the content of
  the remark. The remark's conclusion is therefore the instance of the proposition at that
  measure; no separate statement is needed.

Witness: `Dissertation.Acceptance.B.sec6_hypotheses`, the finite-mark instance `ν = δ₀` only; no
witness exercises the infinite-activity instance of Remark D.1.

Verdict: broader (every dimension, horizon, full-rank `G`, admissible data and σ-finite `ν`), the
printed claim and Remark D.1 being its instances at the linear benchmark with one mark and at the
weighted infinite-activity measure; constants per instance; witnessed at the finite-mark instance
only.

<!-- spec-review: Dissertation.PaperSpec.B.prop_benchreg_continuous ed839d34f480cba135bb35d2a6e457ce by=claude-author source=B:prop:benchreg@0f9fe74f0eeabdb496e3c7db2781a709e64bf234afafc5558e8f111d663f4ec3 source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.prop_benchreg_continuous--claude-auditor--2026-10-19T04_00_47Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.prop_benchreg_continuous ed839d34f480cba135bb35d2a6e457ce by=claude-auditor source=B:prop:benchreg@0f9fe74f0eeabdb496e3c7db2781a709e64bf234afafc5558e8f111d663f4ec3 source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d -->

## Lemma B.1, the freezing error for the sampled continuous tuple: `Dissertation.PaperSpec.B.lem_freezing_error`

Manuscript (appendices.tex:781–796): "Let Assumptions 2.2–2.3 hold, let `Θ = (X, Y, Z, U) ∈ 𝒮` be
a solution of (1.1), and let the time-modulus (6.3) satisfy `ω(τ) < ∞`. For `s ∈ [tᵢ, tᵢ₊₁)` write
the coefficient-freezing defects `δᵢb(s) := b(s, Θ_s, μ_s) − b(tᵢ, Θ̌ᵢ, μ̌ᵢ)`, analogously
`δᵢσ(s), δᵢf(s)`, and `δᵢh(s, e) := h(s, Θ⁻_s, e, μ⁻_s) − h(tᵢ, Θ̌ᵢ, e, μ̌ᵢ)`. Then (B:eq:freezesum)
`∑ᵢ ∫_{tᵢ}^{tᵢ₊₁} E[|δᵢb|² + |δᵢσ|²_F + |δᵢf|² + ‖δᵢh‖²_{L²(ν)}] ds ≤ C(ω(τ)² + Reg(τ))`, and the
auxiliary tuple `Θ̄` of (B:eq:auxcont) satisfies (B:eq:discgap)
`maxᵢ E|X̌ᵢ − X̄ᵢ|² + maxᵢ E|Y̌ᵢ − Ȳᵢ|² ≤ C(ω(τ)² + Reg(τ))`." The auxiliary tuple (body.tex:996–1007)
runs the scheme forward with the coefficients `b̌ᵢ, σ̌ᵢ, ȟᵢ, f̌ᵢ` read along `Θ̌`. The proof splits
each defect at `(s, Θ̌ᵢ, μ̌ᵢ)`: Assumption 2.3 at almost every `s` bounds the first bracket, the time
modulus the second.

Proposition: there is a function `K` of `(L, T, M)`, chosen before the model, such that on the
enlarged basis, for `n, m ≥ 1`, `T > 0`, coefficients satisfying (2.3) of the well-posedness paper
and Assumptions 2.2–2.3, and every solution in `𝒮` (with representative `γ`): `K(L, T, M) < ∞`
with `M` the moment constant of the solution, and for every `N ≥ 1` with `ω(T/N) < ∞` the freezing
sum is at most `K (ω(T/N)² + Reg(T/N))`, the coefficients along the grid sampling are square
integrable (`HVecTuple.EvalMemLp`), and the distance `Dπ` between the grid sampling and the
auxiliary tuple formed from them is at most `K (ω(T/N)² + Reg(T/N))`.

Correspondence:

* Hypotheses: Assumptions 2.2–2.3 are `Assumption22`, with the initial datum `ξ₀` of the
  solution, and `Assumption23` with `L`; (2.3), a standing assumption of the paper's model, is
  `JointBorel`; "`Θ ∈ 𝒮` a solution of (1.1)" is `SolutionSEnl` over the enlarged filtration;
  "`ω(τ) < ∞`" is `timeModulus T C (T / N) < ⊤` at the step `τ = T / N` of the grid in question.
* `C` is a function of `L`, `T` and the moments of the solution, independent of `N`, as the printed
  proof gives; it is chosen before the model.
* (B:eq:freezesum) is the bound on `freezeSum`, its left side.
* (B:eq:discgap): `Θ̄` is `auxSampled`, a candidate (an element of `𝒮_π`) when the coefficients
  along `Θ̌` are square integrable, which the proposition asserts. `Dπ(Θ̌, Θ̄)` equals the left side
  of (B:eq:discgap), since the two tuples share their integrands and have zero martingale.

Readings:

* The printed lemma does not say that `Θ̄` is a candidate; (B:eq:discgap) presupposes it, so the
  proposition states the square integrability that makes it one as a conclusion, not as a
  hypothesis. It holds under the printed hypotheses by the step of the printed proof: in each cell
  of positive length Assumption 2.3 holds at some `s`, which bounds the coefficients at
  `(s, Θ̌ᵢ, μ̌ᵢ)` by their values at the origin plus `L` times the norms of `Θ̌ᵢ` and of its law, and
  `ω(τ) < ∞` moves the bound from `s` to `tᵢ` at the cost of `ω(τ)` times the growth weight
  `1 + |Θ̌ᵢ|_H + W₂(μ̌ᵢ, δ₀)`. The interior bound of Assumption 2.3 at the nodes, which `ω(τ) < ∞`
  does not give, is not used.
* `ω(τ) < ∞` is assumed for the grid in question; `K` does not depend on it or on `N`.

Witness: `Dissertation.Acceptance.B.lem_freezing_error_hypotheses`: over a Lévy driver with
`d = 1`, `ν = δ₀` and `T = 1`, the linear benchmark of `sec6_hypotheses` (`G = 1`,
`ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2`) with the drift term `1_{[1/2, 1]}(t)`
(`Coeffs.addTimeDrift`) satisfies (2.3) and Assumptions 2.2–2.3 and has a solution in `𝒮` (the term
changes no coefficient difference at a fixed time, so Assumption 2.5 holds as for the benchmark and
the well-posedness theorem gives the solution); its time modulus is at most `1` at every `τ`, so
`ω(T/N) < ∞` on every grid, and it fails Assumption 6.4. It is an instance of the example that
separates the two readings of the lemma, `T = 1`, scalar, `b(t, θ, μ) = 1_{[1/2, 1]}(t)`,
`σ = h = f = g = 0`, `ξ₀ = 0`: `ω(δ) = 1` for every `δ > 0`, so the printed lemma applies and the
statement at `ef0fbc02`, which assumed Assumption 6.4, did not.

Verdict: faithful (the printed hypotheses, any solution in `𝒮`; the square integrability that makes
`Θ̄` a candidate is asserted).

<!-- spec-review: Dissertation.PaperSpec.B.lem_freezing_error ed839d34f480cba12c97671c2838bc86 by=claude-author source=B:lem:freezing-error@47276d11dea596fb8a3502a1d0b924a9c6cc4d0002ce829a7894d86252a0730f -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.lem_freezing_error--claude-auditor--2026-10-19T23_44_58Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.lem_freezing_error ed839d34f480cba12c97671c2838bc86 by=claude-auditor source=B:lem:freezing-error@47276d11dea596fb8a3502a1d0b924a9c6cc4d0002ce829a7894d86252a0730f -->

## §8.1.3, the exact discrete reference of the sine-terminal benchmark: `Dissertation.PaperSpec.B.sec8_sine_reference`

Manuscript (body.tex:1322–1351): the benchmark `X_{i+1} = X_i + σ₀ΔW_i + h₀ΔÑ_i`, `f(x) = β₂x`,
`g(x) = ax + ε sin(kx)`; "With the one-step characteristic factor
`φ := E[e^{ik(σ₀ΔW_i + h₀ΔÑ_i)}]`, `Ψ_i := φ^{N−i}`, `A_i := a + β₂(T − t_i)` ... the exact value
process is `Y_i = A_i X_i + ε Im(Ψ_i e^{ikX_i})`, with `Z_i, U_i` from the conditional identities
of Lemma 3.4, evaluated in closed form through the one-step characteristic function"; the
nonlinear terminal term makes `M` nonzero.

Proposition: on the enlarged basis of a Lévy driver with `d = 1`, for `T > 0`, any `β₂, a, ε, k`,
`σ₀`, `h₀`, every `N ≥ 1` and every exact discrete solution following the sine-terminal
coefficients, whatever its initial value: `Y_j = Ȳ_j` for every node, `Z_i = Z̄_i` and
`M_{i+1} − M_i = ΔM̄_i` for every step, almost surely, with `Ȳ, Z̄, ΔM̄` the closed forms along the
solution's forward path.

Correspondence: "all four printed components": the forward path is the tuple's own `X`; `Ȳ` is
the printed `A_i X_i + ε Im(Ψ_i e^{ikX_i})`; `Z̄` (the pair `(Z, U)` in `ℝ ⊕₂ L²(ν)`) and `ΔM̄` are
the closed forms "through the one-step characteristic function" that the manuscript describes
without printing, recorded in `definitions.md`. The proposition holds for any parameters; the
admissibility of the reported ones (`α = a − εk > 0`) is `sec8_sine_monotonicity`.

Witness: `Dissertation.Acceptance.B.sec8_sine_nonzero_M_hypotheses` (an exact solution on some
grid at `β₂ = 1/2`, `a = 1`, `ε = 3/10`, `k = 2`, `σ₀ = 1/2`, `h₀ = 0`, `ν = δ₀`): degenerate in
the jump channel, since `h₀ = 0` makes the forward path continuous and the jump parts of `Z̄` and
`ΔM̄` vanish; the protocol's `h₀ = 0.5` (`B:tab:setup`) is not exercised.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_sine_reference ed839d34f480cba14aa10553ee3783b0 by=claude-author source=B:ssec:sine@50d589d1138b49382185c0c0d651ff4f2b288287d3e58a5ed82fcf495a811e4a -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_sine_reference--claude-auditor--2026-10-19T04_09_41Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_sine_reference ed839d34f480cba14aa10553ee3783b0 by=claude-auditor source=B:ssec:sine@50d589d1138b49382185c0c0d651ff4f2b288287d3e58a5ed82fcf495a811e4a -->

## §8.1.1 and §9.1.4, the fine Euler reference: `Dissertation.PaperSpec.B.sec8_fine_reference`

Manuscript (body.tex:1256–1261): "we approximate the continuous solution by a fine Euler tuple at
`N_fine` ... On this affine benchmark that reference is itself an `O(τ_fine)` approximation of
the continuous solution"; (body.tex:1866–1868): "The fine reference is itself an Euler tuple with
its own continuous-time error of order `τ_fine = T/N_fine`".

Proposition: on the enlarged basis, for the linear benchmark in the admissible range of
Remark D.2 with `ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)` and every solution in `𝒮` with initial datum `ξ₀`, there are
`τ₀ > 0` and `K < ∞` such that on every grid with `0 < T/N < τ₀` every exact discrete solution
`Θπ` with initial value `ξ₀` has `Dc(Θπ) ≤ K T/N`.

Correspondence: "an `O(τ_fine)` approximation" and "continuous-time error of order `τ_fine`" are
read in the squared error `Dc` of Definition 6.1, the quantity the panel measures, with the fine
reference the exact discrete solution on the fine grid. The constants are per instance. The
proposition covers every admissible parameter set of Remark D.2, every dimension, horizon,
σ-finite `ν` and square-integrable `ℱ₀`-measurable datum; the printed sentence concerns the
§8.1.1 benchmark at the protocol's settings (`T = 1`, a single mark, `σ₀ = h₀ = 0.5`, the
reported couplings, `X₀ ∼ 𝒩(0, 1)`), an instance.

Witness: `Dissertation.Acceptance.B.sec6_hypotheses` (the benchmark, its determinant condition,
the initial datum and a solution in `𝒮`).

Verdict: broader (every admissible benchmark of Remark D.2, dimension, horizon, mark measure and
datum), the printed sentence being its instance at the protocol's settings of §8.1.1.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_fine_reference ed839d34f480cba1546f29c35ec8eb63 by=claude-author source=B:sec8:fine-reference@1d36033bf290db5752711bcba21aac293640fa25fdbaacb8e2ca473b8f9e9d11 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_fine_reference--claude-auditor--2026-10-19T04_00_34Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_fine_reference ed839d34f480cba1546f29c35ec8eb63 by=claude-auditor source=B:sec8:fine-reference@1d36033bf290db5752711bcba21aac293640fa25fdbaacb8e2ca473b8f9e9d11 -->

## §2.3, the state-law assumptions transfer: `Dissertation.PaperSpec.B.sec2_state_law_transfer`

Manuscript (body.tex:189–191): "The state-law case is recovered by restricting the interior law
argument to `Law(X_s)`; every result below then holds with the Wasserstein terms defined on
`𝒫₂(ℝⁿ)`."

Proposition: for state-law coefficients `b̃, σ̃, h̃, f̃` of `(t, θ, ρ)` with `ρ ∈ P₂(ℝⁿ)`, a terminal
function `g` and `L, L_μ ≥ 0`, the tuple-law coefficients `ψ(t, θ, μ) = ψ̃(t, θ, μ^X)`
(`ofStateLaw`) satisfy: the origin values of Assumption 2.2 exactly when the state-law ones are
square integrable; (2.3) of the well-posedness paper when the state-law maps are Borel; Assumption
2.3 with `L` when the state-law interior bound (with `W₂` on `P₂(ℝⁿ)`) and (2.6) of the
well-posedness paper hold with `L`; the interior bound of Assumption 2.3 at any time `t` (so
Convention 3.1 at the nodes) from the state-law one at `t`; Assumption C.1 with `L_μ` from the
state-law off-diagonal bound and that of `g`; and Assumption 6.4 from the state-law time regularity.

Correspondence: "every result below then holds" is reduced to the transfer of the assumptions
whose statements contain a Wasserstein term or a law argument; with the same constants the
results apply verbatim to `ofStateLaw`. Assumption 2.5 contains no Wasserstein term and is
imposed on `ofStateLaw` directly, so it needs no transfer. The marginal facts used are
`sec2_state_law_marginal`.

Witness: `Dissertation.Acceptance.B.sec2_state_law_transfer_hypotheses` (`L = L_μ = 0`; each
implication carries its own premise).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec2_state_law_transfer ed839d34f480cba1215add40ebca284c by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec2_state_law_transfer--claude-auditor--2026-10-19T04_08_00Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec2_state_law_transfer ed839d34f480cba1215add40ebca284c by=claude-auditor -->

## §2.4, progressive coefficient processes: `Dissertation.PaperSpec.B.sec2_progressive`

Manuscript (body.tex:223–224): "All coefficient evaluations along `𝒟_t` are progressively
measurable".

Proposition: for any filtration and probability, coefficients satisfying (2.3) of the well-posedness
paper satisfy `CoeffRegular`: along every progressive tuple the drift, diffusion and driver
processes are jointly and progressively measurable and the jump coefficient has a jointly
measurable, marked progressively measurable representative in `L²(ν)`, the law argument being the
tuple's own law.

Correspondence: "coefficient evaluations along `𝒟_t`" at a fixed time are the evaluations along a
tuple with its own law; as processes in `t`, "progressively measurable" is the property the
integrals of (B:eq:mvfbsdej) need. The proposition states it along the tuples of `ProgTuple`:
adapted `X, Y` with right-continuous paths, jointly progressive `Z` and jointly marked progressive
`U` of finite energy on `[0, T]`, the law argument being the tuple's own law at each time. That is
the progressive form of the class of Lemma A.1 of the well-posedness paper, which §2.2 cites
(càdlàg states and predictable integrands, `CadlagPredTuple`), and it contains the tuples of `𝒮`
extended off `[0, T]` (`exists_adapted_rightCont_extension`), along which the paper evaluates the
coefficients; it is not every progressively measurable tuple, the states being asked to be
right-continuous. The jump half asks a marked progressive representative at `(Θ_s, μ_s)`; the
predictability of the jump coefficient at the predictable tuple is `sec2_predictable_jump`.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses` (the joint Borel measurability at the
benchmark).

Verdict: faithful, along the tuples of `ProgTuple` (which contain those of `𝒮`).

<!-- spec-review: Dissertation.PaperSpec.B.sec2_progressive ed839d34f480cba11ac3211646c24c86 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.sec2_progressive--claude-auditor--2026-10-19T03_55_09Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec2_progressive ed839d34f480cba11ac3211646c24c86 by=claude-auditor -->

## §2.4, the predictable jump coefficient: `Dissertation.PaperSpec.B.sec2_predictable_jump`

Manuscript (body.tex:223–224): "... and the jump coefficient is predictable as an `L²(ν)`-valued
process."

Proposition: for coefficients satisfying (2.3) of the well-posedness paper, a predictable tuple `Θ`
and a Borel law flow `ρ : ℝ → P₂(H)` (Hilbert-norm `W₂`), the process
`s ↦ 1_{[0,T]}(s) h(s, Θ_s, ρ_s)` with values in `L²(ν; ℝⁿ)` is predictable.

Correspondence: the jump coefficient is evaluated at the predictable tuple `Θ⁻` and its law
`μ⁻`, a deterministic flow; the proposition takes any predictable tuple and any Borel flow, and
the cut-off to the horizon. Borel measurability of `s ↦ μ⁻_s` is `sec2_reps_flows`.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses` ((2.3) of the well-posedness paper at the
benchmark; a constant tuple and a constant law flow are predictable and Borel).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec2_predictable_jump ed839d34f480cba1e13c6b7ca8ccca73 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.sec2_predictable_jump--claude-auditor--2026-10-19T03_53_00Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec2_predictable_jump ed839d34f480cba1e13c6b7ca8ccca73 by=claude-auditor -->

## §2.2, the Borel law flows: `Dissertation.PaperSpec.B.sec2_reps_flows`

Manuscript (body.tex:156–161): "all coefficient identities involving `Z, U` and the law flows
`s ↦ μ_s`, `s ↦ μ⁻_s` are understood `dt`-a.e.; those flows are Borel and the identities are
independent of the chosen representatives ([CWP, Lemma A.1])."

Proposition: for `X, Y` càdlàg adapted and `Z, U` predictable, all of finite energy on `[0, T]`
(`CadlagPredTuple`), the canonical flows `s ↦ lawP2(Θ_s)` and `s ↦ lawP2(Θ⁻_s)` are Borel into
`(P₂(H), W₂)`, and for a.e. `s ∈ [0, T]` they are the laws `P ∘ Θ_s⁻¹` and `P ∘ (Θ⁻_s)⁻¹` and
coincide.

Correspondence: "those flows are Borel" is the first two conjuncts; that they are the flows of
the laws is the a.e. identification; `μ⁻ = μ` a.e. is the last. The independence of the
representatives is `sec2_reps_invariant`.

Witness: `Dissertation.Acceptance.B.sec2_reps_flows_hypotheses` (the zero tuple on a one-point
space).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec2_reps_flows ed839d34f480cba1090c1a53f2a6cf7f by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.sec2_reps_flows--claude-auditor--2026-10-19T04_08_08Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec2_reps_flows ed839d34f480cba1090c1a53f2a6cf7f by=claude-auditor -->

## Appendix A.3(i), the homotopy keeps its structural bounds: `Dissertation.PaperSpec.B.app_wp_homotopy`

Manuscript (appendices.tex:389–423): "The Lipschitz and monotonicity hypotheses are affine in the
generator, hence preserved under the convex combination with common constants ...
`|δ𝒢^λ| ≤ L'|·|`, `L' := max{L, β₁‖G‖, β₂‖G‖, ‖G‖}` ... The terminal datum is coercive with
constant `(1−λ) + λα ≥ min{1, α} =: α_*` ... Therefore Proposition 3.5 holds for every `E_λ`,
uniformly in `λ`, with `L` replaced by `L'` and `α` by `α_*`".

Proposition: on the enlarged basis, for `n, m ≥ 1`, `T > 0` and coefficients with (2.3) of the
well-posedness paper and Assumptions 2.2–2.5 (constants `L, α, β₁, β₂`, coupling matrix `G` of full
rank), on every grid at which Convention 3.1 holds, every level `C_λ = (1 − λ) C_lin + λ C`,
`λ ∈ [0, 1]`, with `C_lin = (−β₁ Gᵀy, −β₁ Gᵀz, −β₁ Gᵀu, β₂ Gx, Gx)`, satisfies (2.3) of the
well-posedness paper, Assumption 2.3 with `L'`, Assumption 2.5 with `G, min(1, α), β₁, β₂`
(admissible constant pattern included) and Convention 3.1 with `L'` on the same grid.

Correspondence: the printed `L'` and `α_*` exactly; "preserved under the convex combination with
common constants" is the transfer of each hypothesis to `C_λ`. The consequence "Proposition 3.5
holds for every `E_λ`, uniformly in `λ`" is the first conjunct of `lem_contstep`, not part of this
clause.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses` (the §8.1.1 benchmark meets (2.3) of the
well-posedness paper, Assumptions 2.2–2.5 and Convention 3.1 on all fine grids).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.app_wp_homotopy ed839d34f480cba10b714198bf9d14e3 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.app_wp_homotopy--claude-auditor--2026-10-19T04_10_16Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_wp_homotopy ed839d34f480cba10b714198bf9d14e3 by=claude-auditor -->

## Appendix A.3, completeness of the candidate space: `Dissertation.PaperSpec.B.app_wp_full_tuple_complete`

Manuscript (appendices.tex:570–573): "The admissibility constraints on `M` --- conditional mean
zero and the two conditional orthogonalities --- are kernels of continuous linear maps on the
finite product of `L²` spaces, hence closed, so `𝒮_π` is complete and the fixed-point argument of
the continuation step below applies".

Proposition: for grid drivers with integrands in a complete inner product space `H`, every
sequence of candidates `(X, Y, Z, M)` (square integrable, adapted, with `M₀ = 0`, conditionally
centred increments of `M` orthogonal to every increment `Iᵢ U`) that is Cauchy for the squared
stability distance `Dπ` has a candidate limit `Θ` with `Dπ(fₖ, Θ) → 0`.

Correspondence: `Dπ` is the squared `𝒮_π` norm of the difference
(`max E|δX|² + max E|δY|² + ∑ τ E‖δZ‖² + E|δM_N|²`), and the candidate class carries the printed
admissibility constraints on `M`; limits are classes modulo null sets, as the docstring states.
The printed argument (closed kernels) and the proof (the limit martingale as the conditional
expectations of the `L²` limit of the terminal values) are different routes to the same
statement. The proposition is stated for every family of grid drivers and every complete
integrand space `H`; the printed `𝒮_π` is its instance at `levyL2GridDriversEnl` with
`H = ℝᵈ ⊕₂ L²(ν)`, where the candidate's constraints on `M` (`E[ΔMᵢ | ℱᵢ] = 0` and the
orthogonality to every `Iᵢ U`) are the admissibility of Definition 3.3 (`isAdmissible_iff`,
through the locality of the Lévy step).

Witness: none needed (the only hypothesis is the Cauchy condition, met by constant sequences).

Verdict: broader (any grid drivers and complete integrand space), the printed claim being its
instance at the Lévy drivers `levyL2GridDriversEnl`.

<!-- spec-review: Dissertation.PaperSpec.B.app_wp_full_tuple_complete ed839d34f480cba101fd0151c65ab667 by=claude-author -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.app_wp_full_tuple_complete--claude-auditor--2026-10-19T03_57_15Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_wp_full_tuple_complete ed839d34f480cba101fd0151c65ab667 by=claude-auditor -->

## Lemma A.2, the continuation step: `Dissertation.PaperSpec.B.lem_contstep`

Manuscript (appendices.tex:595–635, Appendix A.3(iii)): "For a perturbation source
`s = (χ, γ, η, φ, ζ)`, use the norm `‖s‖²_src := ∑ᵢ τ E[|χᵢ|² + |γᵢ|²_F + ‖ηᵢ‖²_{L²(ν)} + |φᵢ|²]
+ E|ζ|²`. Set `L_lin := ‖G‖ max{1, β₁, β₂}` and `L_hom := (L + L_lin) √(10 max{1, T} + 4)`",
and Lemma A.2: "If `E_{λ₀}` is well-posed in `𝒮_π` for every square-integrable adapted source,
then so is `E_{λ₀+c}` (again for every such source) for every `c ∈ (0, min(c_⋆, 1−λ₀)]`, with
`c_⋆ := ½(K^⋆_stab L_hom)⁻¹ > 0` independent of `λ₀`, where `K^⋆_stab` is the
source-to-`𝒮_π` norm Lipschitz constant from Proposition 3.5 (the square root of its uniform
squared-estimate constant) and `L_hom` is defined above"; the mesh is restricted before step
(iii) by "take `τ < τ_wp`".

Proposition: there are `τ₀, K`, functions of `(L, T, ‖G‖, c_G, α, β₁, β₂)` and the rank case,
such that under (2.3) of the well-posedness paper, Assumptions 2.2–2.5 with `G` of full rank,
`n, m ≥ 1`, `T > 0`, with `L_lin := ‖G‖ max(1, max(β₁, β₂))` and
`L_hom := (L + L_lin) √(10 max(1, T) + 4)`: `τ₀, K, L_hom > 0`, and on every grid with `T/N < τ₀` at
which Convention 3.1 holds, (a) for every `λ ∈ [0, 1]` two solutions of `E_λ` with sources `s, s'`
and almost surely equal initial values satisfy `Dπ ≤ K² (E|ζ' − ζ|² + 𝒫(s' − s))`, and (b) if `E_λ`
has, for every adapted `L²` source and every `ℱ₀`-measurable `L²` initial datum, a solution that is
unique up to `Dπ = 0`, then so has `E_{λ+c}` for every `c ∈ (0, min(1/(2 K L_hom), 1 − λ)]`.

Correspondence: "well-posed for every source" is (b)'s existence and uniqueness; `K` is the
source-to-`𝒮_π` norm Lipschitz constant of the solution map, uniform along the homotopy: `K²`
bounds the squared distance `Dπ` by the squared source norm `E|δζ|² + 𝒫(δs) = ‖δs‖²_src` (a),
which is the printed "square root of its uniform squared-estimate constant". `L_lin` and `L_hom`
are the printed constants, not chosen; `c_⋆ = ½ (K L_hom)⁻¹` is the printed radius, independent of
`λ`, `N` and the mesh. The proposition asserts the radius for some valid stability constant `K`
(the proof takes `K = max(1, C_s^{1/2})`); a larger `K` only shrinks the radius, so this is the
printed claim. `τ₀` is the stability threshold of step (i); the other two entries of `τ_wp`
concern step (ii) and are not needed by the lemma. The Lipschitz bound (A.10) of the generator
difference with the constant `L_hom` is the step of the proof that the radius rests on; it is
not a separate proposition.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.lem_contstep ed839d34f480cba159056d12bd48cedd by=claude-author source=B:app:wp@8d7e1e685da05af6f015ca304efdba0a941721d7a50d0ba88d1a5d6b02417c04 source=B:lem:contstep@1290e246296bc15e6dc81410c411e634afe3645ae58a40e4b8b0015a3d8bd047 -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.lem_contstep--claude-auditor--2026-10-19T04_09_22Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.lem_contstep ed839d34f480cba159056d12bd48cedd by=claude-auditor source=B:app:wp@8d7e1e685da05af6f015ca304efdba0a941721d7a50d0ba88d1a5d6b02417c04 source=B:lem:contstep@1290e246296bc15e6dc81410c411e634afe3645ae58a40e4b8b0015a3d8bd047 -->

## Appendix A.3(ii), the linear base case: `Dissertation.PaperSpec.B.app_wp_linear_base`

Manuscript (appendices.tex:427–567): "This is valid in every rank case ... Moreover `E_0` is
well-posed with an arbitrary square-integrable adapted source `(χ_i, γ_i, η_i, φ_i, ζ)` in the
perturbation channels ... as the continuation step requires ... `‖Θ‖²_{𝒮_π} ≤ C(E|ξ₀|² + E|ζ|² +
𝒫)`, `C = C(T, ‖G‖, β₁, β₂)` uniform in `τ, N`", under the mesh condition
`τ‖G‖√(β₁β₂) ≤ 1` and "a Young split requiring `τ ≤ 1`".

Proposition: there is `K`, a positive function of `(‖G‖, β₁, β₂, T)`, such that on the enlarged
basis, for `n, m ≥ 1`, `T > 0`, every coupling matrix `G` and `β₁, β₂ ≥ 0`, on every grid with
`τ = T/N ≤ 1` and `τ‖G‖√(β₁β₂) ≤ 1`, the scheme of the linear generator
`(−β₁Gᵀy, −β₁Gᵀz, −β₁Gᵀu, β₂Gx, Gx)` has, for every adapted `L²` source and every
`ℱ₀`-measurable `L²` initial datum, a solution unique up to `Dπ = 0`, and every solution with
source `s` satisfies `maxₖ E|Xₖ|² + maxₖ E|Yₖ|² + ∑ᵢ τ ∑_c E‖Z_{c,i}‖² + E|M_N|²
≤ K (E|X₀|² + E|ζ|² + 𝒫)`.

Correspondence: the printed well-posedness for arbitrary sources and the printed bound with a
constant depending on `(T, ‖G‖, β₁, β₂)` only; "valid in every rank case" is the absence of a rank
hypothesis. The proof takes `K = max(1, C_lin)` with `C_lin` the constant of the Riccati
construction, and obtains uniqueness from the Riccati decoupling `Yᵢ = Pᵢ Xᵢ` of the difference of
two solutions rather than from Proposition 3.5, which needs `G` of full rank. The printed Lipschitz
property of the source-to-solution map follows from the bound by linearity and is not a separate
clause.

Witness: `Dissertation.Acceptance.B.sec4_hypotheses`.

Verdict: broader (every coupling matrix, full rank or not, every `β₁, β₂ ≥ 0`, every grid meeting
the two mesh conditions, every source and `ℱ₀`-measurable datum), the printed base case being its
instance at the `G, β₁, β₂` of Assumptions 2.4–2.5 on the grids of the continuation
(`τ ≤ 1`, `τ‖G‖√(β₁β₂) ≤ 1`) with the model's `ξ₀`.

<!-- spec-review: Dissertation.PaperSpec.B.app_wp_linear_base ed839d34f480cba1408204e3e0361435 by=claude-author source=B:app:wp@8d7e1e685da05af6f015ca304efdba0a941721d7a50d0ba88d1a5d6b02417c04 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.app_wp_linear_base--claude-auditor--2026-10-19T04_10_50Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.app_wp_linear_base ed839d34f480cba1408204e3e0361435 by=claude-auditor source=B:app:wp@8d7e1e685da05af6f015ca304efdba0a941721d7a50d0ba88d1a5d6b02417c04 -->

## §8.1.6, the small-jump asymptote: `Dissertation.PaperSpec.B.sec8_nig_asymptotic`

Manuscript (body.tex:1460–1462): "Since `K₁(z) ∼ z^{−1}` at the origin,
`ν₀(de) ∼ (δ/π)|e|^{−2} de` there".

Proposition: `z K₁(z) → 1` as `z → 0⁺`, and for `α, δ > 0`, `e² ν₀(e) → δ/π` as `e → 0`,
`e ≠ 0`, with `ν₀(e)` the printed density.

Correspondence: the two asymptotic equivalences, read as limits of the ratios.

Witness: `Dissertation.Acceptance.B.sec8_nig_hypotheses` (`α = δ = 1`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_asymptotic ed839d34f480cba1c5859dd45a4a0c5b by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.sec8_nig_asymptotic--claude-auditor--2026-10-19T03_44_20Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_asymptotic ed839d34f480cba1c5859dd45a4a0c5b by=claude-auditor -->

## §8.1.6, the moments of one NIG type: `Dissertation.PaperSpec.B.sec8_nig_moments`

Manuscript (body.tex:1464–1466): "so on each type `ν₀(ℝ∖{0}) = ∞`, `∫|e| ν₀(de) = ∞`,
`∫e² ν₀(de) = δ/α`".

Proposition: for `α, δ > 0` the measure with density `ν₀` on `ℝ` is σ-finite, has no mass at
`0`, infinite total mass and first absolute moment, and second moment `δ/α`.

Correspondence: the three printed values; a measure on `ℝ` without mass at `0` stands for the
printed measure on `ℝ∖{0}`, and σ-finiteness is what the Poisson random measure needs.

Witness: `Dissertation.Acceptance.B.sec8_nig_hypotheses`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_moments ed839d34f480cba17ad408028a702f8c by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_nig_moments--claude-auditor--2026-10-19T04_00_01Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_moments ed839d34f480cba17ad408028a702f8c by=claude-auditor -->

## §8.1.6, the symmetric cutoffs: `Dissertation.PaperSpec.B.sec8_nig_cutoff`

Manuscript (body.tex:1469–1473): "the jump integral on a single type is ... the `L²` limit of the
compensated integrals over `{|e| > η}`, which exists as `e ∈ L²(ν₀)`. Symmetry makes
`∫_{|e|>η} e ν₀(de) = 0` for every `η`, so each truncated integral is already centred".

Proposition: for `α, δ > 0` and every `η > 0`, `e` is `ν₀`-integrable on `{|e| > η}` with
integral `0`, and `∫_{|e|≤η} e² ν₀(de) → 0` as `η → 0⁺`.

Correspondence: the vanishing compensator for every cutoff, and the vanishing omitted energy,
which is the `L²(ν₀)` convergence of the truncated profiles behind the printed `L²` limit; the
convergence of the compensated integrals themselves is `sec8_nig_process`.

Witness: `Dissertation.Acceptance.B.sec8_nig_hypotheses`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_cutoff ed839d34f480cba137b2c80c7d359de8 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_nig_cutoff--claude-auditor--2026-10-19T04_00_01Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_cutoff ed839d34f480cba137b2c80c7d359de8 by=claude-auditor -->

## §8.1.6, disjoint normalised types: `Dissertation.PaperSpec.B.sec8_nig_types`

Manuscript (`paper/body.tex:1452–1498`): `J` disjoint mark types, each carrying the symmetric NIG
Lévy measure `ν₀`, `E = {1, …, J} × (ℝ ∖ {0})`, `ν = ∑ⱼ δⱼ ⊗ ν₀`; "Set `δ = α` to normalise the
energy of each type"; "Hence `ν(E) = ∞` and `∫_E e² ν(de) = J`"; "By disjointness and the
normalisation `δ = α`, `qⱼ(k, e) := 1_{j=k} e` satisfies `⟨qⱼ, qₖ⟩_{L²(ν)} = δⱼₖ`"; the typewise
profile `χ_NIG(j, e) = aⱼe`, `(a₁, a₂, a₃, a₄) = (1, 0.7, 0.4, 0)/√1.65`; "The fourth type has
zero driving coefficient and provides the off-profile perturbation direction."

Proposition: for `α > 0`: for every `J ≥ 1`, with `ν = count ⊗ nigMeasure α α` on `Fin J × ℝ`,
`ν(E) = ∞`, `∫ e² dν = J` (lower integral), `∫ qⱼqₖ dν = δⱼₖ`, and `∫ (aⱼe)² dν(j, e) = ∑ⱼ aⱼ²`
for every coefficient vector `a`; and at `J = 4`, `∫ q₄ χ_NIG dν = 0` with the printed `a`.

Correspondence:

* The types `1, …, J` are `Fin J` (the fourth type is the index `3`); the marks `ℝ ∖ {0}` are
  `ℝ`, the point `0` being null for the density measure `ν₀`; `δ = α` is the second argument of
  `nigMeasure`.
* The three printed identities, and the energy `∑ aⱼ²` of a typewise profile (with
  `sec8_nig_profile`, `‖χ_NIG‖ = 1`).
* "Provides the off-profile perturbation direction" is the orthogonality of `q₄` to `χ_NIG` in
  `L²(ν)`; "zero driving coefficient", `a₄ = 0`, is `sec8_nig_profile`. `J = 4` is `\nigTypesVal`
  (`paper/figs/aposteriori_nigmark.tex`).

Witness: `Dissertation.Acceptance.B.sec8_nig_types_hypotheses`: `α = 1`, `J = 4`.

Verdict: broader (every `α > 0` and every number of types for the identities), the printed claims
being its instance at `J = 4`.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_types ed839d34f480cba18c5675fec3173d23 by=claude-author source=B:ssec:nigmark@43fcf2bb1427c3444e556ae982fb7d87ee7b8bdf5b421c04c8a4b99baf5d6572 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_nig_types--claude-auditor--2026-10-19T08_05_09Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_types ed839d34f480cba18c5675fec3173d23 by=claude-auditor source=B:ssec:nigmark@43fcf2bb1427c3444e556ae982fb7d87ee7b8bdf5b421c04c8a4b99baf5d6572 -->

## §8.1.6, the normal variance mixture: `Dissertation.PaperSpec.B.sec8_nig_mixture`

Manuscript (body.tex:1477–1484): "`∫(cos(ue) − 1) ν₀(de) = δ(α − √(α² + u²))`, the characteristic
exponent of the symmetric NIG law ... Each type's cell increment therefore has the
`NIG(α, 0, 0, δτ)` law. In its normal variance-mixture representation the increment is `√V ξ`,
where `V` is inverse-Gaussian and `ξ` is standard normal".

Proposition: for `α, δ, τ > 0`, the inverse-Gaussian law with mean `δτ/α` and shape `(δτ)²` is a
probability law, `E e^{−u²V/2} = e^{δτ(α − √(α²+u²))}`, and under the product of that law with
the standard Gaussian, `E e^{iu√V ξ} = e^{δτ(α − √(α²+u²))}` for every `u`.

Correspondence: the printed mixture representation, with the inverse-Gaussian parameters that
make `√V ξ` the `NIG(α, 0, 0, δτ)` law: its characteristic function is the exponential of `τ`
times the printed exponent. That the cell increment of the Poisson integral has this law is
`sec8_nig_process`, and the exponent identity itself is `sec8_nig_exponent`.

Witness: `Dissertation.Acceptance.B.sec8_nig_hypotheses`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_mixture ed839d34f480cba19a3b5c371868d425 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_nig_mixture--claude-auditor--2026-10-19T04_00_02Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_mixture ed839d34f480cba19a3b5c371868d425 by=claude-auditor -->

## §8.1.6, the NIG Lévy exponent: `Dissertation.PaperSpec.B.sec8_nig_exponent`

Manuscript (body.tex:1475–1480): "By the same symmetry, the odd part of the Lévy exponent
vanishes, leaving `∫(cos(ue) − 1) ν₀(de) = δ(α − √(α² + u²))`, the characteristic exponent of the
symmetric NIG law."

Proposition: for `α, δ > 0` and every `u`, `e ↦ cos(ue) − 1` is integrable against
`nigMeasure α δ`, with integral `δ(α − √(α² + u²))`.

Correspondence: the printed identity, with `ν₀ = nigMeasure α δ`. The integrability is the
identity's implicit premise: `ν₀` has infinite first absolute moment (`sec8_nig_moments`), so the
integral exists only because `0 ≤ 1 − cos(ue) ≤ u²e²/2`. That the odd part vanishes is not part
of this real identity; it is the sine half of the complex exponent, which the proofs of
`sec8_nig_process` and `sec8_nig_independent_types` use. The proposition holds for all
`α, δ > 0`; the manuscript's normalisation `δ = α` is one instance.

Witness: `Dissertation.Acceptance.B.sec8_nig_hypotheses`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_exponent ed839d34f480cba18873021a0b39d497 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_nig_exponent--claude-auditor--2026-10-19T04_00_02Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_exponent ed839d34f480cba18873021a0b39d497 by=claude-auditor -->

## §8.1.6, the jump integral of one NIG type: `Dissertation.PaperSpec.B.sec8_nig_process`

Manuscript (body.tex:1471–1475, 1463–1466): "the jump integral on a single type is not an
uncompensated integral less a finite compensator but the `L²` limit of the compensated integrals
over `{|e| > η}`, which exists as `e ∈ L²(ν₀)` ... Each type's cell increment therefore has the
NIG`(α, 0, 0, δτ)` law. In its normal variance-mixture representation the increment is `√V ξ`,
where `V` is inverse-Gaussian and `ξ` is standard normal".

Proposition: for `α, δ > 0`, `nigMeasure α δ` is σ-finite, and for every Poisson random measure
`N` with that intensity on a probability space and every step `(a, b]` with `0 ≤ a < b`, the
compensated integral `J` of the identity mark profile over `(a, b]` is in `L²(P)`, has mean zero
and second moment `(b − a) δ/α`; the compensated integrals of the cutoff profiles
`e 𝟙{|e| > η}` converge to `J` in `L²(P)` as `η ↓ 0`; and `J` has the law of `√V ξ` under
`nigMixMeasure α (δ(b − a)) ⊗ N(0, 1)`.

Correspondence: the cell length `τ` is `b − a`. The printed `L²` limit over `{|e| > η}` is the
cutoff clause, and "which exists as `e ∈ L²(ν₀)`" is `J ∈ L²(P)`: for a square-integrable
profile, `compensatedProfile` is the `L²(P)` limit of the compensated step integrals of simple
profiles converging to it in `L²(ν₀)`. The cutoff integrals are the compensated ones; that their
compensators vanish ("no compensator is subtracted") is `sec8_nig_cutoff`. The NIG`(α, 0, 0, δτ)`
law is stated through its printed mixture representation, which `sec8_nig_mixture` ties to the
NIG characteristic function. The σ-finiteness is existential because it is needed to form a
Poisson random measure with intensity `ν₀`; it is proved, not assumed.

Witness: `Dissertation.Acceptance.B.sec8_nig_process_hypotheses`: at `α = δ = 1` and
`(a, b] = (0, 1]`, a Poisson random measure with intensity `nigMeasure 1 1` exists on some
probability space.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_process ed839d34f480cba1ccfc90b09dbe8403 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_nig_process--claude-auditor--2026-10-19T03_57_50Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_process ed839d34f480cba1ccfc90b09dbe8403 by=claude-auditor -->

## §8.1.6, independent NIG types: `Dissertation.PaperSpec.B.sec8_nig_independent_types`

Manuscript (body.tex:1480–1484): "Because the mark types are disjoint, their Lévy exponents add
and their cell increments are sampled independently. Each type's cell increment therefore has
the NIG`(α, 0, 0, δτ)` law. In its normal variance-mixture representation the increment is
`√V ξ` ...; the pairs `(V, ξ)` are independent across types."

Proposition: for `α, δ > 0` and `J` types, `count ⊗ nigMeasure α δ` on `Fin J × ℝ` is
σ-finite, and for every Poisson random measure `N` with that intensity and every step `(a, b]`
with `0 ≤ a < b`, the compensated integrals `L j` over `(a, b]` of the type profiles
`(k, e) ↦ 𝟙{k = j} e` are mutually independent, each with the law of `√V ξ` under
`nigMixMeasure α (δ(b − a)) ⊗ N(0, 1)`.

Correspondence: `ν = ∑ⱼ δⱼ ⊗ ν₀` is counting measure on the types times `ν₀`; the mark space is
`Fin J × ℝ` rather than `Fin J × (ℝ ∖ {0})`, which changes nothing since `ν₀ {0} = 0`
(`sec8_nig_moments`). Mutual independence with the one-type law is what the printed sampling
scheme, independent pairs `(Vⱼ, ξⱼ)` across types, requires of the Poisson cell increments. The
printed reason ("their Lévy exponents add") is how the proof goes: the joint characteristic
function factorises.

Witness: `Dissertation.Acceptance.B.sec8_nig_process_hypotheses`, whose last part gives, for
every `J`, a Poisson random measure with intensity `count ⊗ nigMeasure 1 1`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_independent_types ed839d34f480cba164e61a167d13d876 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_nig_independent_types--claude-auditor--2026-10-19T04_00_03Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_nig_independent_types ed839d34f480cba164e61a167d13d876 by=claude-auditor -->

## §9.1.6, the second moments of the sampled NIG increments: `Dissertation.PaperSpec.B.sec9_nig_second_moments`

Manuscript (body.tex:1949–1953): "The `L²(ν)` isometry of Definition 3.3 makes the direct jump
contributions to `Eπ` and `Dπ` depend only on the driver's second moments over the feature span.
Both the covariance-completed cutoff increments and the exactly sampled NIG increments have the
required second moments."

Proposition: for `α, δ, τ > 0`, `J` types and coefficient vectors `c, c'`, under the product over
the types of `nigMixMeasure α (δτ) ⊗ N(0, 1)`, the sampled increment `∑ⱼ cⱼ √Vⱼ ξⱼ` has mean
zero, and the increments for `c` and `c'` have cross moment
`τ ∫ (c_k e)(c'_k e) d(count ⊗ ν₀)(k, e)`.

Correspondence: the exactly sampled NIG increment of type `j` is `√Vⱼ ξⱼ` with the pairs
independent across types (§8.1.6), and the feature span is spanned by the type profiles
`qⱼ(k, e) = 𝟙{k = j} e`. The required second moments are those of the compensated Poisson
increments of the profiles `∑ⱼ cⱼ qⱼ`: mean zero and `E[I(f) I(g)] = τ ⟨f, g⟩_{L²(ν)}`; the
proposition gives exactly these for the sampled increments. The proposition is about the sampler,
not about the Poisson integral (whose law it matches by `sec8_nig_independent_types`). The
covariance-completed half of the sentence is `sec8_infmark_completion`.

Witness: `Dissertation.Acceptance.B.sec9_nig_second_moments_hypotheses`.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec9_nig_second_moments ed839d34f480cba1723b89a0c1719452 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.sec9_nig_second_moments--claude-auditor--2026-10-19T04_00_02Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec9_nig_second_moments ed839d34f480cba1723b89a0c1719452 by=claude-auditor -->

## §8.2.4, optimality of the feedback `u⋆ = −R⁻¹Y`: `Dissertation.PaperSpec.B.sec8_inventory_optimality`

Manuscript (body.tex:1670–1688): the controlled state `dXₜ = [−κXₜ − ā mₜ + uₜ] dt + σ₀ dWₜ +
h₀ dÑₜ`, `mₜ = 𝔼[Xₜ]`, the objective `J(u) = 𝔼[∫₀ᵀ (Q(Xₜ − mₜ)² + Q̄ mₜ² + R uₜ²) dt +
Q_T(X_T − m_T)² + Q̄_T m_T²]`, and "The mean-field Pontryagin principle gives the optimal
feedback `u⋆ₜ = −R⁻¹Yₜ`", with the Hamiltonian system for `(X, Y)` displayed.

Proposition: over the enlarged basis with a one-dimensional Lévy driver, for `T > 0` and
positive `R, Q, Q̄, Q_T, Q̄_T`, let `(X, Y, Z, U)` be a square-integrable solution of the
Hamiltonian system (`ContinuousSolution` for `inventoryCoeffs`) and `u = −Y/R`. For every
progressively measurable `du` with `∫₀ᵀ 𝔼 du² dt < ∞` and every progressively measurable `dx`
with `𝔼 sup_{[0,T]} dx² < ∞`, almost surely continuous on `[0, T]` and solving
`dxₜ = ∫₀ᵗ (−κ dx − ā 𝔼 dx + du) ds` almost surely for every `t ∈ [0, T]`:
`J(X + dx, u + du) − J(X, u) = J(dx, du)` and `J(X, u) ≤ J(X + dx, u + du)`.

Correspondence: a control `u + du` with the same initial condition and noise has the state
`X + dx` with `dx` solving the variation equation, since the state equation is linear with
additive noise; the proposition quantifies over all such variations, so `u⋆` minimises `J` over
them, which is the printed optimality, and the exact cost difference `J(dx, du) ≥ 0` is stronger.
The manuscript does not state the class of admissible controls; the proposition takes the
square-integrable controls progressively measurable for the standing filtration, with the
regularity a state difference has (continuity on `[0, T]`, `S²`). The adjoint's mean term
`−ā 𝔼 Y` (body.tex:1689–1690) is part of `inventoryCoeffs`. The printed model is scalar and
driven by a Poisson process; the proposition has `n = d = 1` and a Lévy driver with `h₀ ∈ L²(ν)`,
of which the Poisson case is an instance. The Hamiltonian minimisation behind the printed
feedback is `sec8_inventory_hamiltonian`.

Witness: `Dissertation.Acceptance.B.sec8_inventory_optimality_hypotheses`: at `T = 1` and the
reported costs a solution of the inventory system exists (`sec8_inventory_continuous_wellposed`),
and the zero variation `du = dx = 0` meets the hypotheses on the variation.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_optimality ed839d34f480cba1ac36fb1bfb45ab51 by=claude-author source=B:ssec:lqinv@38cc8451890ddfc5e55591eb8090b19ba364109d9970d944a9f351f7d7dfa9a6 -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.sec8_inventory_optimality--claude-auditor--2026-10-19T04_09_21Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_optimality ed839d34f480cba1ac36fb1bfb45ab51 by=claude-auditor source=B:ssec:lqinv@38cc8451890ddfc5e55591eb8090b19ba364109d9970d944a9f351f7d7dfa9a6 -->

## §8.2, the solver tuple under the paper's hypotheses: `Dissertation.PaperSpec.B.sec8_split_rollout_c1`

Manuscript (body.tex:1543–1546): "These solvers learn only `(Ŷ, Ẑ, Û)`; `X̂` is generated by the
forward recursion, and scoring sets `M̂ ≡ 0` as in Definition 3.9. The resulting five-component
tuple is adapted and square-integrable, so the population estimates apply."

Proposition: as `sec8_split_rollout`, with the growth of `b, σ, h` at the frozen law flow replaced
by the paper's hypotheses: (2.3) of the well-posedness paper, the interior bound of Assumption 2.3
with `L ≥ 0` at every node `tᵢ`, `i < N` (the Lipschitz half of Convention 3.1), and Assumption C.1
with `L_μ ≥ 0`. The law flow `ϱ` is arbitrary.

Readings:

* The plug-in scoring of §8.2 is the estimator of Proposition C.2, which assumes Assumption C.1,
  and the scheme runs under Convention 3.1; these are the hypotheses in force when the sentence is
  applied, and the proposition assumes them.
* The growth `‖ψ(tᵢ, θ, ϱᵢ)‖ ≤ ‖ψ(tᵢ, 0, δ₀)‖ + (6L + 2L_μ)‖θ‖ + L_μ W₂(ϱᵢ, δ₀)` follows by comparing
  `(θ, δ_θ)` with `(0, δ₀)` through Assumption 2.3 and `(θ, ϱᵢ)` with `(θ, δ_θ)` through
  Assumption C.1 (`norm_le_of_lipInteriorAt_offDiagonal`); the finitely many nodes give one
  constant. Assumption 2.3 alone does not give it (see the review of `sec8_split_rollout`).
* The other readings (continuous learned fields, the conditional reading of frozen parameters, the
  completed time-0 σ-algebra) are those of `sec8_split_rollout`.

Witness: `Dissertation.Acceptance.B.sec8_split_rollout_c1_hypotheses`: the linear benchmark at
`n = m = d = 1`, `ν = δ₀`, `G = 1`, `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = e₁₁`, `h₀ = 0`,
`T = 1` satisfies (2.3) of the well-posedness paper, the interior bound of Assumption 2.3 at every
time with its printed constant, and Assumption C.1; the fields `y(x) = x`, `(z, u) = 0` and the
initial datum `1` meet the rest.

Verdict: broader (only the joint measurability, the node bound of Assumption 2.3 and
Assumption C.1, any law flow and any continuous learned fields of linear growth), the printed claim
being its instance at the paper's benchmarks, the frozen pilot law `ϱ^A` and the tanh-network and
affine regression fields; with representation choices (continuous fields, as in
`sec8_split_rollout`).

<!-- spec-review: Dissertation.PaperSpec.B.sec8_split_rollout_c1 ed839d34f480cba166f3be4a168fe2fd by=claude-author source=B:sec:deepsolver@33fa57c6a989e6bd2127bd05c9248bb3ba26e1935c6ab04cb0994842325bffad -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_split_rollout_c1--claude-auditor--2026-10-19T04_09_21Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_split_rollout_c1 ed839d34f480cba166f3be4a168fe2fd by=claude-auditor source=B:sec:deepsolver@33fa57c6a989e6bd2127bd05c9248bb3ba26e1935c6ab04cb0994842325bffad -->

## §2, state-law specialisation, monotonicity: `Dissertation.PaperSpec.B.sec2_state_law_mono`

Manuscript (body.tex:192–194): restricting the interior law argument to `Law(X)` recovers the
state-law case, and every subsequent result holds with Wasserstein terms on `P₂(ℝⁿ)`.

Proposition: on every filtered probability space, for state-law coefficients `b̃, σ̃, h̃, f̃` and a
terminal function `g`, lifted by `ofStateLaw` (`ψ(t, θ, μ) = ψ̃(t, θ, μ^X)`): (a) at every time
`t`, (2.7) of the well-posedness paper for the lifted system is (2.7) of the well-posedness paper in
the state-law case (`StateLawMono27At`: the same pairing with the coefficients at `(Θ, Law X)`, the
same right-hand side), with the same `G, β₁, β₂`; (b) Assumption 2.5 for the lifted system is
Assumption 2.5 in the state-law case (`StateLawAssumption25`) with the same `G, α, β₁, β₂`; (c) for
`L ≥ 0`, the state-law Lipschitz bound and (2.7) of the well-posedness paper in the state-law case
at every node `tᵢ`, `i < N`, give Convention 3.1 for the lifted system with the same `L, G, β₁, β₂`.

Readings:

* The state-law form of Assumption 2.5 is the printed pairing with each coefficient evaluated at
  `(Θ, Law X)`; the dissipation and the constants are unchanged, as the transfer requires. The
  terminal inequality is already of state-law form.
* (a) and (b) are equivalences because `(Law Θ)^X = Law X` for square-integrable `Θ`, so the two
  pairings agree pointwise. (c) is an implication because the full-tuple Lipschitz bound with
  `W₂` on `P₂(H)` is implied by, and is weaker than, the state-law one with `W₂` on `P₂(ℝⁿ)`.
* The transport of the equations, schemes and residuals is a separate, open clause of
  `B:subsec:fulllaw`.

Witness: `Dissertation.Acceptance.B.sec2_state_law_mono_hypotheses`: the zero state-law
coefficients meet the node hypotheses of (c) at every time with `L = 0`, `G = 1`,
`β₁ = β₂ = 0`. This is a degenerate instance; (a) and
(b) have no hypotheses.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec2_state_law_mono ed839d34f480cba1cc32b297b4be7189 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec2_state_law_mono--claude-auditor--2026-10-19T04_06_35Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec2_state_law_mono ed839d34f480cba1cc32b297b4be7189 by=claude-auditor -->

## Definition 3.3, the increment identities: `Dissertation.PaperSpec.B.def_incr_identities`

Manuscript (`paper/body.tex:410–427`, Definition 3.3): "For `i = 0, …, N−1` write
`ΔWᵢ := W_{t_{i+1}} − W_{t_i}`, `ΔÑᵢ(de) := Ñ((tᵢ, tᵢ₊₁], de)`, `Eᵢ[·] := E[· | ℱ_{tᵢ}]`. For
square-integrable `ℱ_{tᵢ}`-measurable `L²(ν)`-integrands `a, a'` of compatible dimensions, the
driving increments satisfy `Eᵢ[ΔWᵢ] = 0`, `Eᵢ[∫ a ΔÑᵢ] = 0`, `Eᵢ[ΔWᵢ (∫ a ΔÑᵢ)ᵀ] = 0`,
`Eᵢ[ΔWᵢ ΔWᵢᵀ] = τ I_d`, `Eᵢ[(∫ a ΔÑᵢ)(∫ a' ΔÑᵢ)ᵀ] = τ ∫ a a'ᵀ ν(de)`."

Proposition: for every Lévy driver `D = (W, N)` with `d` Brownian coordinates and σ-finite `ν` on
a countably generated mark space, every initial σ-algebra independent of it, every grid
`τ = T / N > 0` and node `i < N`, with `ℱ_{tᵢ}` the enlarged filtration at `tᵢ = i T / N`:
`Eᵢ[ΔWᵢʲ] = 0`; `Eᵢ[∫ a ΔÑᵢ] = 0`; `Eᵢ[ΔWᵢʲ ∫ a ΔÑᵢ] = 0`; `Eᵢ[ΔWᵢʲ ΔWᵢᵏ] = τ 1_{j = k}`;
and `Eᵢ[(∫ a ΔÑᵢ)(∫ a' ΔÑᵢ)] = τ ∫ a a' dν`, almost surely, for every Brownian coordinate `j, k`
and all square-integrable `ℱ_{tᵢ}`-measurable `a, a' : Ω → L²(ν)`.

Correspondence:

* `gridDW` is the Brownian increment of the driver over the cell; `gridJump` is the compensated
  integral over the cell, the jump component of the increment step of the grid drivers, the
  continuous linear extension of `1_B u ↦ 1_B ∫_(tᵢ, tᵢ₊₁] ∫ u dÑ` (`B ∈ ℱ_{tᵢ}`): for a
  deterministic or simple `a` it is `∫ a ΔÑᵢ` as printed, and the extension is the meaning of the
  stochastic integral of an `L²` random integrand.
* The vector and matrix identities are stated entry by entry with scalar integrands; "of
  compatible dimensions" makes every entry of the printed products a product of two scalar
  increments, so the entrywise statements are the printed ones.
* "`ℱ_{tᵢ}`-measurable" is strong measurability, which agrees with measurability for `L²(ν)`
  separable (σ-finite `ν` on a countably generated space). The standing basis is that of §2: the
  augmentation of the filtration of `W`, `N` and an independent initial σ-algebra.

Witness: `Dissertation.Acceptance.B.def_incr_identities_hypotheses` (a driver with `d = 1`,
`ν = δ₀`, `𝒢₀ = ⊥`, `T = N = 1`, and a constant profile of norm `1`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.def_incr_identities ed839d34f480cba19dc8457242ac57c6 by=claude-author source=B:def:incr-adm@809a6d5c9f87b5fbf01e97b6c7c913df78846b4d322b165a932e1f03f913b47c -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.def_incr_identities--claude-auditor--2026-10-19T04_07_07Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.def_incr_identities ed839d34f480cba19dc8457242ac57c6 by=claude-auditor source=B:def:incr-adm@809a6d5c9f87b5fbf01e97b6c7c913df78846b4d322b165a932e1f03f913b47c -->

## Definition 3.10, the true error as a norm: `Dissertation.PaperSpec.B.def_Dpi_norm`

Manuscript (`paper/body.tex:595–600`, Definition 3.10): "The true discrete error of a candidate
`Θ̂` is the quantity `Dπ` of (B:eq:Dpi); in the norm of the discrete solution space,
`Dπ = ‖Θ̂ − Θπ‖²_{𝒮π}`", with (`body.tex:451–456`) `‖Θ‖²_{𝒮π} = maxᵢ E|Xᵢ|² + maxᵢ E|Yᵢ|²
+ ∑ᵢ τ (E|Zᵢ|²_F + E‖Uᵢ‖²_{L²(ν)}) + maxᵢ E|Mᵢ|²` and "for `M ∈ 𝓜π`, martingality gives
`maxᵢ E|Mᵢ|² = E|M_N|²`", while (B:eq:Dpi) carries `E|M̂_N − M^π_N|²`.

Proposition: for every two candidates `Θ, Θ'` over the grid drivers of the enlarged filtration,
`Dπ(Θ, Θ')` equals `maxₖ E|δXₖ|² + maxₖ E|δYₖ|² + ∑ᵢ τ (E|δZᵢ|²_F + E‖δUᵢ‖²_{L²(ν)})
+ maxₖ E|δMₖ|²`, the maxima over the nodes `0 … N`.

Correspondence:

* The right side is the printed `𝒮π` norm of the difference, with the integrand pair split into
  its Brownian (`.fst`, Frobenius) and jump (`.snd`, `L²(ν)`) parts and the sums over coordinates
  being the Euclidean norms.
* The printed identity is for `Θ' = Θπ`, the exact solution; the proposition holds for every pair
  of candidates (the difference of two admissible martingales is a martingale, which is what the
  maximum needs). Broader.

Witness: `Dissertation.Acceptance.B.def_Dpi_norm_hypotheses` (an exact solution of the base
benchmark and a candidate with a nonzero admissible martingale perturbation).

Verdict: faithful (broader: every pair of candidates).

<!-- spec-review: Dissertation.PaperSpec.B.def_Dpi_norm ed839d34f480cba10fa098add47dc7d2 by=claude-author source=B:def:Dpi@75ac87035500c0f9ffb03116e898b6c3b1711f94dcb766b6077a404eec669a79 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.def_Dpi_norm--claude-auditor--2026-10-19T04_06_22Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.def_Dpi_norm ed839d34f480cba10fa098add47dc7d2 by=claude-auditor source=B:def:Dpi@75ac87035500c0f9ffb03116e898b6c3b1711f94dcb766b6077a404eec669a79 -->

## Convention 3.1 and Assumption C.1 for the full-tuple-law benchmark: `Dissertation.PaperSpec.B.sec8_fulllaw_admiss`

Manuscript: Convention 3.1 (`body.tex:360–369`): "For the benchmark coefficients in this paper the
maps are time-regular and the hypotheses hold at every `t ∈ [0, T]`, so the Euler scheme is formed
from the model's own coefficients"; Assumption C.1 (`appendices.tex:852–861`): "Every benchmark
coefficient is globally Lipschitz in its measure argument and therefore satisfies this bound";
§8.1.2 (`body.tex:1282–1313`): the full-tuple-law benchmark, its 4×4 dissipation certificate.

Proposition: for every finite `ν` with `ν(E) > 0`, `T, β₁, β₂ > 0` and `λ_X, λ_Y, λ_Z, λ_U` with
the 4×4 dissipation matrix positive definite, and every `ℱ₀`-measurable square-integrable `ξ₀`,
the coefficients `correctedFullTupleCoeffs` satisfy joint Borel measurability, Assumption 2.2
with `ξ₀`, Assumption 2.3 with `L = max(β₁ + β₂ + |λ_X| + |λ_Y| + |λ_Z| + |λ_U| √ν(E), 1)`,
Assumption 2.5 with `G = 1`, `α = 1` and some `b₁, b₂ > 0`, Convention 3.1 on every grid with
the same constants, Assumption C.1 with `L_μ = L`, and have zero time modulus.

Correspondence:

* `correctedFullTupleCoeffs` is the benchmark of §8.1.2 (`n = m = d = 1`, `G = 1`,
  `b = 𝔪 − β₁ Y`, `σ = σ₀ − β₁ Z`, `h = h₀ − β₁ U`, `f = β₂ X`, `g = x`, the mean-field input
  `𝔪 = λ_X m_X + λ_Y m_Y + λ_Z m_Z + λ_U ∫ m_U dν`).
* "The hypotheses hold at every `t`": the coefficients are time-independent, so zero time modulus
  and the conditions at every node of every grid are the printed statement. The paper prints no
  Lipschitz constant for this benchmark; `L` is an explicit one, and the Assumption 2.5 constants
  are those the certificate gives (an existential, as in `fulllaw_certificate_assumption25`).
* The hypotheses are the certificate's (positive definiteness, `β₁, β₂ > 0`, `ν(E) > 0`); the
  witness is Table 6.

Witness: `Dissertation.Acceptance.B.sec8_fulllaw_admiss_hypotheses` (Table 6:
`β₁ = β₂ = ν(E) = 1`, `λ = (0.15, 0.10, 0.08, 0.06)`, and a Gaussian initial datum).

Verdict: broader (every finite `ν` with `ν(E) > 0`, every `T, β₁, β₂ > 0`, couplings with a
positive definite certificate, any `σ₀, h₀` and square-integrable `ℱ₀`-measurable datum), the
printed claim being its instance at the parameters of Table 6, the single mark of mass `1`,
`T = 1` and the protocol's datum.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_fulllaw_admiss ed839d34f480cba15f7698d196701493 by=claude-author source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_fulllaw_admiss--claude-auditor--2026-10-19T04_07_21Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_fulllaw_admiss ed839d34f480cba15f7698d196701493 by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 -->

## Convention 3.1 and Assumption C.1 for the sine-terminal benchmark: `Dissertation.PaperSpec.B.sec8_sine_admiss`

Manuscript: Convention 3.1 and Assumption C.1 as above; §8.1.3 (`body.tex:1316–1356`): the
sine-terminal benchmark, `g(x) = a x + ε sin(k x)` with `α = a − εk > 0`, `β₁ = 0`.

Proposition: for every σ-finite `ν`, `T > 0`, `ε, k ≥ 0` with `a − εk > 0`, `β₂ > 0` and every
`ℱ₀`-measurable square-integrable `ξ₀`, the coefficients `sineCoeffs` satisfy joint Borel
measurability, Assumption 2.2, Assumption 2.3 with `L = max(β₂, a + εk)`, Assumption 2.5 with
`G = 1`, `α = a − εk`, `β₁ = 0` and `β₂`, Convention 3.1 on every grid with the same constants,
Assumption C.1 with `L_μ = L`, and have zero time modulus.

Correspondence:

* `sineCoeffs` is the benchmark of §8.1.3 (`b = 0`, `σ = σ₀`, `h = h₀`, `f = β₂ x`,
  `g = a x + ε sin(k x)`); it has no law dependence, so Assumption C.1 holds with any `L_μ ≥ 0`.
* `ε, k ≥ 0` is the sign convention of the existing monotonicity statement; it loses no case, as
  `ε sin(kx) = (−ε) sin(−kx)`. The Assumption 2.5 constants are the printed ones; `L` is the exact
  Lipschitz constant.
* "At every `t`" is read as for the full-tuple benchmark (time-independent coefficients).

Witness: `Dissertation.Acceptance.B.sec8_sine_admiss_hypotheses` (`a = 1`, `ε = 3/10`, `k = 2`, so
`a − εk = 0.4` as printed, `β₂ = 1/2`, a Gaussian initial datum).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_sine_admiss ed839d34f480cba1413f68dbacca8cc9 by=claude-author source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_sine_admiss--claude-auditor--2026-10-19T04_06_44Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_sine_admiss ed839d34f480cba1413f68dbacca8cc9 by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 -->

## Convention 3.1, the linear benchmark family at every time: `Dissertation.PaperSpec.B.rem_joint_admiss_every_t`

Manuscript (`paper/body.tex:371–374` at `7bff188a`): "The discrete stability, well-posedness and
a posteriori results below therefore use representatives satisfying the relevant inequalities at
every grid node, with constants uniform in the grid. For the benchmark coefficients in this paper
the hypotheses hold for every `t ∈ [0, T]`." Remark D.4 (environment) for the constants of the
linear family.

Reading of the passage (common to the five entries `…_every_t`): "the hypotheses" are the relevant
inequalities of the previous sentence, the interior conditions of Assumptions 2.3 and 2.5, which
the convention otherwise asks only at the grid nodes; "hold for every `t ∈ [0, T]`" asks them at
every time of the closed interval, the endpoint `T` included, with the benchmark's constants. The
terminal conditions of the two assumptions have no time argument; they hold as part of the
assumptions. "The benchmark coefficients in this paper" are those of Sections 8 and 9 (see the note
of `B:conv:nodewise`): the linear family of §8.1.1 (the continuous-mark, infinite-activity and NIG
benchmarks are instances), the inventory model of §8.2.4, the full-tuple-law variant of §8.1.2,
the sine-terminal benchmark of §8.1.3 and the benchmark with nonlinear mean dependence of §8.2.2,
each under the parameter conditions and with the constants of its admissibility clause. The words
"the maps are time-regular" and "so the Euler scheme is formed from the model's own coefficients"
of `9d76681b` are no longer printed and are not stated.

Proposition: over every filtered probability space and σ-finite mark space, for `n, m ≥ 1`,
`T > 0`, `G` of full rank, `β₁ > 0`, `β₂, c̄, Ḡ ≥ 0`, `β₂ > 0` when `n < m`, and
`ā² c_G / 4 < (β₂ + c̄)β₁` with `c_G = s_min(G)⁻²`, the benchmark `benchCoeffs` satisfies
Assumption 2.3 with `L = max(β₁‖G‖, β₂‖G‖, |ā| + |c̄|‖G‖, ‖G‖ max(1, |Ḡ|))` and Assumption 2.5
with `G`, `α = 1`, `min(β₁, λ_min)`, `min(β₂, λ_min)`, and `LipInteriorAt` with `L` and `Mono27At`
with `G`, `min(β₁, λ_min)`, `min(β₂, λ_min)` hold at every `t ∈ [0, T]`.

Correspondence:

* The parameter conditions and the constants are those of Remark D.4 and `rem_joint_admiss`; the
  initial datum, which the inequalities do not involve, is dropped.
* "for every `t ∈ [0, T]`": `∀ t ∈ Set.Icc 0 T`, the endpoint included, with the constants of
  Assumptions 2.3 and 2.5.
* Every filtration: the paper's basis is an instance.

Witness: `Dissertation.Acceptance.B.rem_joint_admiss_hypotheses` (`G = 1`, `ā = c̄ = 1/5`,
`β₁ = β₂ = 1`).

Verdict: broader (every filtration, every parameter in the range of Remark D.4), the printed claim
being its instance at the paper's basis and the reported linear benchmarks.

<!-- spec-review: Dissertation.PaperSpec.B.rem_joint_admiss_every_t ed839d34f480cba157424c3e1179d4ae by=claude-author source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

## Convention 3.1, the inventory benchmark at every time: `Dissertation.PaperSpec.B.app_inventory_admissible_every_t`

Manuscript: Convention 3.1 as above (`paper/body.tex:371–374`); Appendix D.2 (environment) for the
constants of the inventory model.

Proposition: over every filtered probability space and σ-finite mark space, for `n ≥ 1`, `T > 0`,
`R, Q, Q̄, Q_T, Q̄_T > 0`, any `κ, ā` and constant `σ₀, h₀`, the inventory coefficients satisfy
Assumption 2.3 with `L = max(inventoryLip, inventoryLipT)` and Assumption 2.5 with `G = 1`,
`α = min(Q_T, Q̄_T)`, `β₁ = 0`, `β₂ = min(Q, Q̄)`, and `LipInteriorAt` with `L` and `Mono27At` with
`G = 1`, `0`, `min(Q, Q̄)` hold at every `t ∈ [0, T]`.

Correspondence: the reading of the first entry; the parameter conditions and the constants are
those of `app_inventory_admissible` (the manuscript treats `n = m = d = 1` and prints no `L`); the
initial datum is dropped.

Witness: `Dissertation.Acceptance.B.app_inventory_admissible_hypotheses` (`n = 1`, `T = R = Q = 1`,
`Q̄ = 4/5`, `Q_T = 9/10`, `Q̄_T = 7/10`).

Verdict: broader (every filtration, every `n ≥ 1` and positive costs), the printed claim being its
instance at the paper's basis and the reported costs.

<!-- spec-review: Dissertation.PaperSpec.B.app_inventory_admissible_every_t ed839d34f480cba1536e854975eb4bc4 by=claude-author source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

## Convention 3.1, the full-tuple-law variant at every time: `Dissertation.PaperSpec.B.sec8_fulllaw_admiss_every_t`

Manuscript: Convention 3.1 as above (`paper/body.tex:371–374`); §8.1.2 and Remark D.3 for the
variant and its dissipation certificate.

Proposition: over every filtered probability space and finite mark measure `ν` with `ν(E) > 0`, for
`T > 0`, `β₁, β₂ > 0` and `λ_X, λ_Y, λ_Z, λ_U` with the `4 × 4` dissipation matrix at `c_G = 1`
positive definite, and any `σ₀, h₀`, the coefficients `correctedFullTupleCoeffs` satisfy Assumption
2.3 with `L = max(β₁ + β₂ + |λ_X| + |λ_Y| + |λ_Z| + |λ_U| √ν(E), 1)`, and for some
`β̂₁, β̂₂ > 0` Assumption 2.5 with `G = 1`, `α = 1`, `β̂₁, β̂₂`, with `LipInteriorAt` with `L` and
`Mono27At` with `G = 1`, `β̂₁, β̂₂` at every `t ∈ [0, T]`.

Correspondence: the reading of the first entry; the parameter conditions and the constants are
those of `sec8_fulllaw_admiss` (the paper prints no `L` for the variant; the constants of
Assumption 2.5 are those the certificate gives, an existential, and the interior inequality at
every time is stated with the same `β̂₁, β̂₂`); the initial datum is dropped.

Witness: `Dissertation.Acceptance.B.sec8_fulllaw_admiss_hypotheses` (the values of §8.1.2:
`β₁ = β₂ = ν(E) = 1`, `λ = (0.15, 0.10, 0.08, 0.06)`).

Verdict: broader (every filtration, every finite `ν` with `ν(E) > 0`, every parameter with a
positive definite certificate), the printed claim being its instance at the paper's basis and the
values of §8.1.2.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_fulllaw_admiss_every_t ed839d34f480cba143d785b4a749fc11 by=claude-author source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

## Convention 3.1, the sine-terminal benchmark at every time: `Dissertation.PaperSpec.B.sec8_sine_admiss_every_t`

Manuscript: Convention 3.1 as above (`paper/body.tex:371–374`); §8.1.3 for the benchmark.

Proposition: over every filtered probability space and σ-finite mark space, for `T > 0`,
`ε, k ≥ 0`, `a − εk > 0`, `β₂ > 0` and any `σ₀, h₀`, the coefficients `sineCoeffs` satisfy
Assumption 2.3 with `L = max(β₂, a + εk)` and Assumption 2.5 with `G = 1`, `α = a − εk`, `β₁ = 0`,
`β₂`, and `LipInteriorAt` with `L` and `Mono27At` with `G = 1`, `0`, `β₂` hold at every
`t ∈ [0, T]`.

Correspondence: the reading of the first entry; the parameter conditions and the constants are
those of `sec8_sine_admiss` (the constants of Assumption 2.5 are the printed ones; `ε` is the
printed `c_sin`); the initial datum is dropped.

Witness: `Dissertation.Acceptance.B.sec8_sine_admiss_hypotheses` (`a = 1`, `ε = 3/10`, `k = 2`,
`β₂ = 1/2`).

Verdict: broader (every filtration and parameter in range), the printed claim being its instance
at the paper's basis and the reported parameters.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_sine_admiss_every_t ed839d34f480cba1b3ab49da9a6e6566 by=claude-author source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

## Convention 3.1, the benchmark with nonlinear mean dependence at every time: `Dissertation.PaperSpec.B.sec8_nonlinmean_admiss_every_t`

Manuscript: Convention 3.1 as above (`paper/body.tex:371–374`); §8.2.2 for the benchmark.

Proposition: over every filtered probability space and finite mark measure, for `T > 0` and
`λ ≥ 0`, `nonlinMeanCoeffs ν λ` satisfies Assumption 2.3 with `L = 1 + 2λ` and Assumption 2.5 with
`G = 1`, `α = 1`, `β₁ = β₂ = 1 + (1 − √2)/10`, and `LipInteriorAt` with `L` and `Mono27At` with
`G = 1` and these floors hold at every `t ∈ [0, T]`.

Correspondence: the reading of the first entry; the parameter conditions and the constants are
those of `sec8_nonlinmean_admiss` (the paper prints no `L` for this benchmark); the initial datum
is dropped.

Witness: `Dissertation.Acceptance.B.sec8_nonlinmean_admiss_hypotheses` (`T = 1`, `λ ∈ {0, 1}`).

Verdict: broader (every filtration, finite mark measure, horizon and `λ ≥ 0`), the printed claim
being its instance at the paper's basis, `λ ∈ {0, 1}` and unit-rate Poisson noise.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_nonlinmean_admiss_every_t ed839d34f480cba11efafe43056e7e42 by=claude-author source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

## §2.3, the state-law case as a restriction: `Dissertation.PaperSpec.B.sec2_state_law_eval`

Manuscript (`paper/body.tex:189–191`): "The state-law case is recovered by restricting the
interior law argument to `Law(X_s)`; every result below then holds with the Wasserstein terms
defined on `P₂(ℝⁿ)`."

Proposition: for state-law coefficients `b̃, σ̃, h̃, f̃` of `(t, θ, ρ)` with `ρ ∈ P₂(ℝⁿ)` and a
terminal datum `g̃`, and every square-integrable tuple `Θ`, the lifted coefficients
`ofStateLaw b̃ σ̃ h̃ f̃ g̃` at `(t, θ, Law(Θ))` are `b̃, σ̃, h̃, f̃` at `(t, θ, Law(X))`, and the lifted
terminal datum is `g̃`.

Correspondence:

* "Restricting the interior law argument to `Law(X_s)`" is `ofStateLaw`: every interior
  coefficient reads its law argument through the `X`-marginal (`margX`); the proposition says that
  along a tuple this is the law of its state, which is the restriction the paper names.
* Every equation, scheme and residual of the paper reads the interior coefficients only at a
  tuple and its own law (`HVecTuple.Follows`, `HVecCand.Epi`, the continuous equations), and the
  terminal datum at the state and its law; so with the identity they are those of the state-law
  system. That every result "then holds with the Wasserstein terms on `P₂(ℝⁿ)`" is the transfer of
  the hypotheses (`sec2_state_law_transfer`, `sec2_state_law_mono`, with `W₂` on `P₂(ℝⁿ)` and the
  nonexpansive marginal of `sec2_state_law_marginal`).
* The only hypothesis is square integrability of `Θ`, met by any constant tuple; no witness is
  needed.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec2_state_law_eval ed839d34f480cba177bc3cf6d4ec0201 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.sec2_state_law_eval--claude-auditor--2026-10-19T04_06_22Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec2_state_law_eval ed839d34f480cba177bc3cf6d4ec0201 by=claude-auditor -->

## §8.1.5, the rate of the simulated marks: `Dissertation.PaperSpec.B.sec8_infmark_rate`

Manuscript (`paper/body.tex:1416–1423`): "For numerical sampling we fix a cutoff `η` ... and
simulate the marks `e > η` explicitly. At `η = 10⁻³` their number per unit time per path has mean
`∫_η^1 Λ e⁻² de = Λ(η⁻¹ − 1) = 999`", with `ν(de) = Λ e⁻² de` on `E = (0, 1]`, `Λ = 1`.

Proposition: for `Λ > 0` and `0 < η ≤ 1`: `∫_η^1 Λ / e² de = Λ(η⁻¹ − 1)`; the measure
`nuInf Λ` of the marks above `η` is `Λ(η⁻¹ − 1)`; and for every Poisson random measure with
intensity `dt ⊗ nuInf Λ` and `0 ≤ s ≤ t`, the mean number of its points in `(s, t] × (η, ∞)` is
`(t − s) Λ(η⁻¹ − 1)`. At `Λ = 1`, `η = 10⁻³` the integral and the mass are `999`.

Correspondence:

* "Their number per unit time per path has mean ..." is the mean count of the Poisson random
  measure over a time window of length `t − s`, divided by `t − s`: the third conjunct, stronger
  than the integral identity alone, which is the first. `nuInf` is carried by `(0, 1]`, so the
  marks above `η` are `(η, 1]`.
* `η = 10⁻³` is written `1/1000`.

Witness: `Dissertation.Acceptance.B.sec8_infmark_rate_hypotheses` (`Λ = 1`, `η = 1/1000`, a
probability space carrying a Poisson random measure of intensity `dt ⊗ nuInf 1`).

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_rate ed839d34f480cba16ee3f1d6ed94cb5e by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_infmark_rate--claude-auditor--2026-10-19T04_00_02Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_infmark_rate ed839d34f480cba16ee3f1d6ed94cb5e by=claude-auditor -->

## §8.2.4, the inventory jump integrand is nonzero: `Dissertation.PaperSpec.B.sec8_inventory_jump_nonzero`

Manuscript (`paper/body.tex:1665–1668`): "Its optimality system is a fully coupled MV-FBSDEJ with
a two-Riccati state-feedback decoupling and an exact discrete reference for `X, Y, Z, U`. The
jump integrand is nonzero at every interior node, so the `U`-component of `Dπ` is tested
nontrivially"; the reference has `Uᵢ = P_{i+1}h₀` (`paper/body.tex:1702–1709`).

Proposition: over the paper's filtration, on the grid `τ = T / N > 0`, with `R > 0`,
`Q, Q̄, Q̄_T ≥ 0`, `Q_T > 0`, `h₀ ≠ 0` in `L²(ν; ℝⁿ)`, any `ā`, and a step with `1 + κτ > 0` and
either `κτ < 1` or (`κτ ≤ 1` and `Q > 0`): every exact discrete solution of `inventoryCoeffs`
has, at every node `i < N`, a jump integrand `Uᵢ = (U_{c,i})_c` that is almost surely nonzero in
`L²(ν; ℝⁿ)`, with positive energy `∑_c E‖U_{c,i}‖²_{L²(ν)}`.

Correspondence:

* "At every interior node" is read at every node `i < N`, the nodes that carry an integrand,
  which contain the interior ones; "tested nontrivially" is the positive energy: the `U`-part of
  `Dπ` at step `i` against a candidate with zero jump integrand there is positive.
* The hypotheses are not printed. `Q_T > 0` and `h₀ ≠ 0` are needed (`U_{N−1} = Q_T h₀`); the
  paper's model has cost positivity (Appendix D.2) and the compensated shock `h₀ dÑ`. A grid
  condition is needed: on a coarse grid the recursion can vanish (`τ = 1`, `κ = 2`,
  `Q = Q_T = R = 1`, `N = 2` give `P₁ = 0`). The step conditions hold on every grid with
  `κτ < 1` when `κ ≥ 0`, and on the grids of Theorem 3.8 (`|κ|τ < 1/12`, as in
  `sec8_inventory_reference`); no condition on `ā` is used.

Witness: `Dissertation.Acceptance.B.sec8_inventory_jump_nonzero_hypotheses`: `n = d = 1`,
`ν = δ₀` (one mark of mass `1`), `𝒢₀ = ⊥`, `T = 1`, `N = 40`, the canonical costs, `κ = 1/2`,
`ā = 3/10`, `R = 1` (`κτ = 1/80`), `h₀ = 3/10`, `σ₀ = 2/5`, and an exact discrete solution from
`X₀ = 1/2`. Not degenerate.

Verdict: broader (every dimension, driver, mark measure, nonnegative `Q, Q̄, Q̄_T`, any `ā`, every
step with the stated conditions), the printed sentence being its instance at the paper's
benchmark on the grids of Theorem 3.8; the parameter conditions are unprinted but hold there.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_jump_nonzero ed839d34f480cba19f5610d5770f2bf4 by=claude-author -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_inventory_jump_nonzero--claude-auditor--2026-10-19T08_05_36Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_inventory_jump_nonzero ed839d34f480cba19f5610d5770f2bf4 by=claude-auditor -->

## §8.1.1, the Moore–Penrose pseudoinverse: `Dissertation.PaperSpec.B.sec8_benchmark_pinv`

Manuscript (`paper/body.tex:1180–1181`): "Here `G⁺` is the Moore–Penrose pseudoinverse, so `G⁺G`
is the orthogonal projector onto `(ker G)^⊥`".

Proposition: for every real `G ∈ ℝ^{m×n}` there is exactly one `H ∈ ℝ^{n×m}` with
`G H G = G`, `H G H = H`, `(G H)ᵀ = G H`, `(H G)ᵀ = H G`; and for every such `H` the linear map of
`H G` on `ℝⁿ` is `kerPerpProj G`, the orthogonal projection onto `(ker G)^⊥`.

Correspondence:

* The Moore–Penrose pseudoinverse is the unique matrix satisfying the four Penrose equations; the
  first conjunct is its existence and uniqueness ("the" pseudoinverse), the second the
  identification of `G⁺G`.
* `kerPerpProj G` is what the benchmark coefficients use (`benchCoeffs`); with the proposition the
  printed `G⁺G` and the Lean coefficient are the same map. No hypothesis.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_benchmark_pinv ed839d34f480cba10738e8b8e2b1aee9 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_benchmark_pinv--claude-auditor--2026-10-19T04_00_01Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_benchmark_pinv ed839d34f480cba10738e8b8e2b1aee9 by=claude-auditor -->

## §8.2.2, the added law term: `Dissertation.PaperSpec.B.sec8_nonlinmean_lawterm`

Manuscript (`paper/body.tex:1606–1619`): the scalar benchmark with nonlinear mean dependence,
`b = 0.2m − y`, `σ = 0.5 − z`, `h = 0.5 − u`, `f = x + 0.2m + λ tanh(m/0.5)`, `g = x + 0.2m`,
`λ ∈ {0, 1}`, `m = 𝔼[X]`; "The added law term is globally Lipschitz and contributes
`−λ(m₁ − m₂)[tanh(m₁/0.5) − tanh(m₂/0.5)] ≤ 0` to the monotonicity pairing".

Proposition: for `λ ≥ 0`: `m ↦ λ tanh(m/0.5)` is Lipschitz for some constant; the contribution
`−λ(m₁ − m₂)[tanh(m₁/0.5) − tanh(m₂/0.5)]` is `≤ 0` for all reals `m₁, m₂`; and over any filtered
probability space and finite mark measure, at every time `t`, for any two diagonal inputs of
`𝒟_t` (an `ℱ_t`-measurable square-integrable tuple paired with its own law) with state means
`m₁, m₂`, if the pairing (2.7) of the well-posedness paper of the scalar linear benchmark is
integrable then the pairing of `nonlinMeanCoeffs ν λ` is integrable and its expectation is that of
the scalar linear benchmark plus the contribution.

Correspondence:

* "Globally Lipschitz" is the existence of a Lipschitz constant on `ℝ` (the proof gives `2λ`).
* The pairing is (2.7) of the well-posedness paper with `G = 1`: the driver enters it as
  `−⟨δf, G δX⟩`, so the added term `λ tanh(m/0.5)`, deterministic along a diagonal input,
  contributes
  `−𝔼[(λ tanh(m₁/0.5) − λ tanh(m₂/0.5))(X₁ − X₂)] = −λ(m₁ − m₂)[tanh(m₁/0.5) − tanh(m₂/0.5)]`; this
  is "contributes … to the monotonicity pairing" as an identity of expectations against the scalar
  benchmark with the same parameters (`benchCoeffs` at `G = 1`, `ā = c̄ = Ḡ = 0.2`, `β₁ = β₂ = 1`,
  `σ₀ = h₀ = 0.5`). The integrability of the base pairing is a hypothesis of the identity; the
  benchmark's own Assumption 2.5 supplies it, and `sec8_nonlinmean_admiss` states the preserved
  bound.
* `λ ≥ 0` covers the printed `λ ∈ {0, 1}`; the sign needs `λ ≥ 0`. The mark measure is any finite
  measure, of which unit-rate Poisson noise is an instance.

Witness: `Dissertation.Acceptance.B.sec8_nonlinmean_lawterm_hypotheses`: `λ = 1`, and the zero
tuple with its law is a diagonal input with integrable base pairing.

Verdict: broader (every `λ ≥ 0` and every finite mark measure), the printed claim being its
instance at `λ ∈ {0, 1}` and unit-rate Poisson noise on the scalar benchmark that it fixes.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_nonlinmean_lawterm ed839d34f480cba17d317cc3c2939725 by=claude-author source=B:ssec:nonlinear-mean@a562073d655d61449f2114854e50673d0f4c5f4f7952e0114c314f065dfc9f8a -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_nonlinmean_lawterm--claude-auditor--2026-10-19T03_53_52Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_nonlinmean_lawterm ed839d34f480cba17d317cc3c2939725 by=claude-auditor source=B:ssec:nonlinear-mean@a562073d655d61449f2114854e50673d0f4c5f4f7952e0114c314f065dfc9f8a -->

## §8.2.2, the preserved monotonicity bound: `Dissertation.PaperSpec.B.sec8_nonlinmean_admiss`

Manuscript (`paper/body.tex:1617–1619`): "… so the base monotonicity bound is preserved";
Convention 3.1 (`body.tex:360–369`): "For the benchmark coefficients in this paper the maps are
time-regular and the hypotheses hold at every `t ∈ [0, T]`".

Proposition: over any filtered probability space and finite mark measure, for `T > 0`, `λ ≥ 0`
and `ξ₀ ∈ L²(Ω, ℱ₀; ℝ)`, `nonlinMeanCoeffs ν λ` satisfies (2.3) of the well-posedness paper,
Assumption 2.2 with `ξ₀`, Assumption 2.3 with `L = 1 + 2λ`, Assumption 2.5 with `G = 1`, `α = 1` and
`β₁ = β₂ = 1 + (1 − √2)/10`, Convention 3.1 on every grid with `L` and these floors,
Assumption C.1 with `L_μ = L`, and zero time modulus.

Correspondence:

* "The base monotonicity bound" is that of the scalar benchmark (`λ = 0`): Table 10 at `β = 1`
  (`tab_certcard_scalar`), Assumption 2.5 with `α = 1` and the floor `β + (1 − √2)/10`. The
  proposition asserts the same bound for every `λ ≥ 0`.
* The remaining conjuncts are what Convention 3.1 asserts for every benchmark coefficient, as in
  `rem_joint_admiss`; the paper prints no Lipschitz constant for this benchmark, and `1 + 2λ` is
  the scalar benchmark's printed constant `1` plus the Lipschitz constant `2λ` of the added term.
  "At every `t`" is read, as for the other benchmarks, as zero time modulus and the conditions at
  every node of every grid.

Witness: `Dissertation.Acceptance.B.sec8_nonlinmean_admiss_hypotheses`: `T = 1`, `λ ∈ {0, 1}`,
`ξ₀ = 0`.

Verdict: broader (every `λ ≥ 0`, finite mark measure, horizon, filtered space and
square-integrable `ℱ₀`-measurable datum), the printed claim being its instance at `λ ∈ {0, 1}`,
unit-rate Poisson noise (`ν` a unit mass), `T = 1` and `X₀ ∼ N(0.75, 1)`.

<!-- spec-review: Dissertation.PaperSpec.B.sec8_nonlinmean_admiss ed839d34f480cba1d7515349fe9de851 by=claude-author source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 source=B:ssec:nonlinear-mean@a562073d655d61449f2114854e50673d0f4c5f4f7952e0114c314f065dfc9f8a -->
Review by claude-auditor: broader (report `reports/Dissertation.PaperSpec.B.sec8_nonlinmean_admiss--claude-auditor--2026-10-19T04_08_35Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_nonlinmean_admiss ed839d34f480cba1d7515349fe9de851 by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 source=B:ssec:nonlinear-mean@a562073d655d61449f2114854e50673d0f4c5f4f7952e0114c314f065dfc9f8a -->

## §8.2.2, the exact discrete reference: `Dissertation.PaperSpec.B.sec8_nonlinmean_reference`

Manuscript (`paper/body.tex:1621–1632`): "The discrete reference has `Y^π_i = A_i X^π_i + C_i`,
with the same Riccati recursion as the scalar linear benchmark and coupled mean/offset
recurrences `C_N = 0.2m_N`,
`C_i = ((0.2A_{i+1} + 0.2) m_i τ + λτ tanh(m_i/0.5) + C_{i+1}) / (1 + A_{i+1}τ)`, `m_0 = 0.75`,
`m_{i+1} = m_i + τ[0.2m_i − (A_i m_i + C_i)]`. Here `A_i = 1` and `Z^π_i = U^π_i = 1/4`."

Proposition: in the standing setting with `d = 1` and a finite mark measure, on the grid
`τ = T/N`, for every `λ` and every `A` with `A_N = 1`, `A_i = (A_{i+1} + τ)/(1 + τA_{i+1})`:
every exact discrete solution of `nonlinMeanCoeffs ν λ` whose initial state has law `N(0.75, 1)`
has, with `m_k = 𝔼X_k`, `A_k = 1` at every node, `m_0 = 0.75`, and offsets `C_k` with
`Y_k = A_k X_k + C_k` almost surely, the printed recurrences for `C` and `m`, `Z_i = 1/4` and
`U_i(e) = 1/4` for `ν`-almost every `e` almost surely, and `M ≡ 0`.

Correspondence:

* `X^π, Y^π, Z^π, U^π` are the exact discrete solution (`IsScheme`, `Follows`); `m_i` are its
  state means. "The same Riccati recursion as the scalar linear benchmark" is
  `P_i = (1 + β₁τP_{i+1}Gᵀ)⁻¹(P_{i+1} + β₂τG)` at `G = β₁ = β₂ = 1`, which is the hypothesis on
  `A`. The recurrences are those printed, with `0.2`, `0.5`, `0.75` as `1/5`, `1/2`, `3/4`.
* The offsets are existential: the proposition says every exact solution has this form, with
  `C` and `m` solving the coupled recurrences. It does not assert that the coupled recurrences
  have a solution on the grid `N = 40`; the witness exhibits an exact solution at `λ = 1` on a
  fine grid (discrete well-posedness, Theorem 3.8), where the proposition then applies.
* `Z^π_i = U^π_i = 1/4` is stated almost surely, the jump integrand for `ν`-almost every mark; the
  orthogonal martingale vanishing is part of the scheme's solution and holds.
* `T`, `λ` and the finite mark measure are arbitrary; the printed case is `T = 1`, `λ ∈ {0, 1}`,
  unit-rate Poisson noise.

Witness: `Dissertation.Acceptance.B.sec8_nonlinmean_reference_hypotheses`: `ν = δ₀`, `T = 1`,
`λ = 1`, an initial datum of law `N(0.75, 1)` generating `𝒢₀`, `A ≡ 1`.

Verdict: faithful (broader: every `T`, `λ`, `N` and finite mark measure).

<!-- spec-review: Dissertation.PaperSpec.B.sec8_nonlinmean_reference ed839d34f480cba16b337a98878a215c by=claude-author source=B:ssec:nonlinear-mean@a562073d655d61449f2114854e50673d0f4c5f4f7952e0114c314f065dfc9f8a -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec8_nonlinmean_reference--claude-auditor--2026-10-19T04_09_57Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec8_nonlinmean_reference ed839d34f480cba16b337a98878a215c by=claude-auditor source=B:ssec:nonlinear-mean@a562073d655d61449f2114854e50673d0f4c5f4f7952e0114c314f065dfc9f8a -->

## Figure 9, the components of the inventory true error: `Dissertation.PaperSpec.B.sec9_inventory_components`

Manuscript (`paper/body.tex:2136–2142`, caption of Figure 9): "Inventory true-error components,
`Dπ = D_X + D_Y + D_Z + D_U + D_M` as in (1.2) … The jump term is
`D_U = ∑_i τ ν(E) 𝔼|Û_i − U^π_i|²`; `D_M = 0` since `M̂ = M^π = 0`."

Proposition: in the standing setting with a finite mark measure, on the grid `τ = T/N`, for two
candidates whose jump integrands are constant in the mark (`Û_i(e) = û_i`, `U^π_i(e) = u^π_i`) and
whose orthogonal martingales vanish, `Dπ = D_X + D_Y + D_Z + D_U + D_M` with the five terms of
(1.2) in order, `D_U = ∑_i τ ν(E) ∑_c 𝔼|û_{c,i} − u^π_{c,i}|²`, and `D_M = 0`.

Correspondence:

* The inventory candidates and the reference carry scalar jump integrands, the same at every
  mark: the solver outputs one value per node, and the reference integrand is `P_{i+1}h₀` with
  `h₀` constant in the mark. For an integrand constant in the mark, `‖Û_i − U^π_i‖²_{L²(ν)} = ν(E)|û_i − u^π_i|²`,
  which is the printed `D_U`. The proposition takes these as hypotheses on the two candidates.
* `D_M = 0` is stated from the printed reason, `M̂ = M^π = 0`.
* The proposition holds for every number of coordinates; the inventory has one.

Witness: `Dissertation.Acceptance.B.sec9_inventory_components_hypotheses`: the candidates with
zero states and martingales and constant integrands `(0, 1)` and `0`, with `D_U > 0`.

Verdict: faithful (broader: every pair of such candidates).

<!-- spec-review: Dissertation.PaperSpec.B.sec9_inventory_components ed839d34f480cba11f9e0347a8d7c8f6 by=claude-author source=B:fig:inventory-components@73f0781c5dac4aadbf272593515c8b01e7c2e7e3bed54e8953e7c65f9c09d6f9 -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.sec9_inventory_components--claude-auditor--2026-10-19T04_08_06Z.md`).
<!-- spec-review: Dissertation.PaperSpec.B.sec9_inventory_components ed839d34f480cba11f9e0347a8d7c8f6 by=claude-auditor source=B:fig:inventory-components@73f0781c5dac4aadbf272593515c8b01e7c2e7e3bed54e8953e7c65f9c09d6f9 -->
