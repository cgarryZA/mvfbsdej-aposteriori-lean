# Readings by the author of the §6–§7 statements written or restated at `aef0a71f` (L4)

Each entry reads the manuscript passage at `aef0a71f` (`manuscript/paper/`) and the proposition
side by side. These are readings by the session that wrote the statements (`by=claude-author`),
not independent reviews. Throughout, the Lean arguments `β₁`, `β₂` of `benchCoeffs`,
`correctedFullTupleCoeffs` and `sineCoeffs` are the printed feedback constants `κ_F`, `κ_B`; the
(A4) constants are separate arguments of `Assumption25`.

The markers of the earlier readings of the restated propositions (`sec9_matched_predictions`,
`sec9_matched_scaling`, `sec8_nonlinmean_numerics`, `sec8_contmark_reference`,
`sec8_infmark_measure`, `sec8_riccati_centred`) and of the deleted ones (`sec9_matched_M_only`,
`sec9_rank_kernel_value`, `sec8_infmark_truncated_scoring`, `rem_exact_effectivity_completed`,
`sec8_infmark_rate`, `sec8_inventory_jump_nonzero`, `sec9_rank_range_state`,
`sec9_rank_range_state_respond_det`) are retired in place.

## §7.1.4, predicted effectivities: `APosteriori.PaperSpec.sec9_matched_predictions`

Manuscript (`body.tex:2058–2061`): "For perturbations confined to the integrands, Section 6.1.1
predicts effectivities of ½, approximately \matchedPredLow, and ⅕ at κ_F = 1, 0.3, 2"; the macro
`\matchedPredLow` is `0.917` (`figs/aposteriori_matched.tex`).

Proposition: `1/(1 + 0.3²) = 1/1.09`, `|1/1.09 − 0.917| < 0.0005`, `1/(1 + 2²) = 1/5`,
`1/5 = 0.2`.

Correspondence: "approximately 0.917" read as agreement to the three printed decimals
(1/1.09 = 0.91743…); ½ at κ_F = 1 is `rem_exact_effectivity_base`; the identity
`Dπ/Eπ = 1/(1 + κ_F²)` that these numbers evaluate is `rem_exact_effectivity_ratio_corr`. The
four-decimal value 0.9174 of the earlier statement is no longer printed.

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec9_matched_predictions ed839d34f480cba1c19f3590d48f326a by=claude-author source=B:ssec:matched@adaff6d0d64e8db5665812505b06b5967eb60924a7beeb656b194d0a719c593a -->

## §7.1.1, amplitude independence of the Monte Carlo estimates: `APosteriori.PaperSpec.sec9_matched_scaling`

Manuscript (`body.tex:1910–1911`): "For a fixed perturbation direction in the linear benchmark,
both Dπ and Eπ scale as ε², so the effectivity is independent of amplitude"; the protocol
(`body.tex:1069–1129`) forms the estimates on shared scoring paths with the control-variate mean
and calibrates the amplitude "on an independent batch", using "the same scale on fresh scoring
paths".

Proposition: for `P` paths of the uniform grid, realised increments linear in the integrand, the
exact path values `Θπ` solving the scheme at the Dirac laws of the exact means, `Θ¹` on the same
paths and `Θᵉ = Θπ + ε(Θ¹ − Θπ)` in every channel: `D̂π(Θᵉ) = ε² D̂π(Θ¹)`,
`Êπ(Θᵉ) = ε² Êπ(Θ¹)` (control-variate estimate) and, for `ε ≠ 0`, equal ratios. General `G`, `ν`,
`h₀` (the printed linear benchmark an instance).

Correspondence: the sentence read for the measured estimates; the population reading is
`sec9_twosided_scaling`. The calibration conjunct of the earlier statement (`ε = (d/D̂π)^{1/2}`
on the same paths gives `D̂π(Θᵉ) = d`) described a same-path protocol no longer printed and is
dropped. `ε ≠ 0` guards the ratio 0/0. Under the empirical-mean convention the scaling fails,
which the paper says itself (`body.tex:1923–1927`).

Verdict: faithful (broader in `G`, `ν`, `h₀`).

<!-- spec-review: APosteriori.PaperSpec.sec9_matched_scaling ed839d34f480cba17e615eed9e02e16b by=claude-author source=B:sec9:twosided-scaling@411f0e8346821109c591e4e9de0157901ad9bb4661b8ab85277f1a6f996f13da -->

## §7.1.1, amplitude independence of the population quantities: `APosteriori.PaperSpec.sec9_twosided_scaling`

Manuscript: as for `sec9_matched_scaling` (`body.tex:1910–1911`), read for the symbols Dπ of
(1.2) and Eπ of Definition 3.6.

Proposition: for the linear benchmark at any `G ∈ ℝ^{m×n}`, `ν`, `h₀`, `ā, c̄, ḡ, κ_F, κ_B, σ₀`, an
exact discrete solution `Θπ` with initial datum `ξ₀`, candidates `Θ¹`, `Θᵉ` with
`Θᵉ = Θπ + ε(Θ¹ − Θπ)` almost surely in X, Y, (Z, U), M: `Dπ(Θᵉ) = ε² Dπ(Θ¹)`,
`Eπ(Θᵉ) = ε² Eπ(Θ¹)` (the estimator with the coefficients read along the candidate and its own
laws) and equal ratios for `ε ≠ 0`.

Correspondence: "a fixed perturbation direction" is `Θ¹ − Θπ`; "scale as ε²" the two identities;
"independent of amplitude" the ratio identity. True because the benchmark reads the law only
through means, which move affinely in ε, and the residuals of `Θπ` vanish.

Witness: `sec9_twosided_scaling_hypotheses` (benchmark of Theorem 4.1, Brownian shift by 1 and
by ½, `Dπ(Θ¹) = 1`).

Verdict: faithful (broader).

<!-- spec-review: APosteriori.PaperSpec.sec9_twosided_scaling ed839d34f480cba1ae14c7fe7d899788 by=claude-author source=B:sec9:twosided-scaling@411f0e8346821109c591e4e9de0157901ad9bb4661b8ab85277f1a6f996f13da -->

## §7.1.1, zero exogenous diffusion: `APosteriori.PaperSpec.sec9_sigma0_zero`

Manuscript (`body.tex:1920`): "When σ₀ = 0, the exact Brownian integrand Z^π_i vanishes."

Proposition: for the linear benchmark at any `G`, `κ_F, κ_B ≥ 0`, `ā, c̄, ḡ`, `ν`, `h₀` and
`σ₀ = 0`, every exact discrete solution has `((Θ.bwd c).Z i ω).fst j = 0` almost surely, for all
steps `i`, coordinates `c`, `j`.

Correspondence: "the exact Brownian integrand" is the Brownian component of the integrand of every
backward coordinate. Hypothesis made explicit: `κ_F, κ_B ≥ 0` (the positive Riccati branch the
explicit feedback of §6.1.1 is derived on); every reported setting satisfies it, so it does not
narrow the claim at the paper's data. "A Z-only perturbation introduces the forward diffusion
coefficient −κ_F Ẑ_i" is the definition of σ at σ₀ = 0 and is not stated.

Witness: `sec9_sigma0_zero_hypotheses` (base data with `σ₀ = 0`, one mark).

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec9_sigma0_zero ed839d34f480cba13bec6820a77e802b by=claude-author source=B:sec9:sigma0-zero@34b76320e46007183778f623b2892fd1568ac7aaf553afcaa914c4dfa384b2c0 -->

## §7.1.4, pathwise residuals of an integrand-only perturbation: `APosteriori.PaperSpec.sec9_matched_residual_path`

Manuscript (`body.tex:2066`): "For integrand-only errors, C_i^X = −κ_F C_i^Y on each path".

Proposition: scalar benchmark `G = 1` (any `ā, c̄, ḡ, κ_F, κ_B, σ₀`, σ-finite `ν`, `h₀ ∈ L²(ν)`),
`Θπ` an exact discrete solution, `Θ` a candidate with the X, Y, M of `Θπ`: for every step
`i < N`, `Cˣᵢ = −κ_F Cʸᵢ` almost surely (`HVecCand.resX`, `HVecCand.resY` of (3.10)–(3.11)).

Correspondence: "integrand-only errors" are the X, Y, M hypotheses; "on each path" is almost sure
equality of the residual paths. The continuous-mark benchmark of §7.1.4 is an instance
(`ν = Λ de`, floor `h₀χ`). Check of the sign: `Cˣᵢ = κ_F Σ_{j≤i} I_j δZ_j`,
`Cʸᵢ = −Σ_{j≤i} I_j δZ_j`.

Witness: `sec9_matched_shares_hypotheses` (its hypotheses contain these).

Verdict: faithful (broader in `ν`, `h₀`).

<!-- spec-review: APosteriori.PaperSpec.sec9_matched_residual_path ed839d34f480cba1d16b96caa0d173e7 by=claude-author source=B:ssec:matched@adaff6d0d64e8db5665812505b06b5967eb60924a7beeb656b194d0a719c593a -->

## §6.1.1, both inverted matrices: `APosteriori.PaperSpec.sec8_riccati_invertible`

Manuscript (`body.tex:1029–1032, 1049–1057`): (6.2) `P_i = (I + κ_F τ P_{i+1}G*)⁻¹(P_{i+1} +
κ_B τ G)` and `Z^π_i = (I + κ_F P_{i+1}G*)⁻¹ P_{i+1}σ₀` (likewise U); "Both matrices inverted
above are invertible along the positive Riccati branch (Appendix A.3)".

Proposition: on a uniform grid `τ = T/N > 0`, for `κ_F, κ_B ≥ 0` and `P` the recursion with
`P_N = G`, at every step both `I + κ_F τ P_{i+1}Gᵀ` and `I + κ_F P_{i+1}Gᵀ` are units.

Correspondence: "the positive Riccati branch" read as `κ_F, κ_B ≥ 0` with the recursion; the
recursion determines `P` uniquely, so the statement is about the matrices of the paper.
"Invertible" is `IsUnit`.

Witness: `sec8_riccati_hypotheses`.

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_riccati_invertible ed839d34f480cba16c44f7cbbe1d1bf1 by=claude-author source=B:sec8:riccati-ref@06ad8977dec323c219fd3d98af6b175cab51d1739363afe5c4b4ceba284f2ee3 -->

## §6.1.1, zero means and zero offset of the centred benchmark: `APosteriori.PaperSpec.sec8_riccati_centred`

Manuscript (`body.tex:1013–1017`): "By centring and uniqueness, E X^π_i = E Y^π_i = 0, and hence
p_i = 0."

Proposition: for the linear benchmark with `ā, c̄, ḡ, κ_F, κ_B ≥ 0`, on every grid, every exact
discrete solution with a centred square-integrable `𝒢₀`-measurable initial datum has
`E X_i = 0`, `E Y_i = 0` at every node and coordinate, and `Y_i = P_i X_i` almost surely.

Correspondence: the zero means are now a conjunct (the earlier statement had only `p_i = 0`).
"uniqueness" is the uniqueness of the scheme the paper has from Theorem 3.5; the proof uses the
mean recursion directly. Hypotheses made explicit: `ā, c̄, ḡ ≥ 0` (the signs of the printed
data, 0.2 each) and `κ_F, κ_B ≥ 0`; the claim at other signs is not printed, so they do not
narrow the printed claim.

Witness: `sec8_riccati_centred_hypotheses` (Gaussian datum, base data).

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_riccati_centred ed839d34f480cba1e8de65683de61258 by=claude-author source=B:sec8:riccati-ref@06ad8977dec323c219fd3d98af6b175cab51d1739363afe5c4b4ceba284f2ee3 -->

## §6.2.2, the added driver term at λ = 1: `APosteriori.PaperSpec.sec8_nonlinmean_numerics`

Manuscript (`body.tex:1524–1528`): "For λ = 1, the nonlinear term remains non-negligible
throughout the grid, with λ tanh(m_i/0.5) > 0.3."

Proposition: every exact discrete solution of the nonlinear-mean benchmark at `λ = 1` on the grid
`N = 40` of `T = 1` (Table 3) with `X₀ ∼ N(0.75, 1)` has `0.3 < 1·tanh(m_k/0.5)` for every node
`k ≤ 40`, `m_k = E X_k`.

Correspondence: "throughout the grid" read as every node. "non-negligible" is the reading of the
inequality. The fall of the mean (`m₀ = 0.75`, `m_N ≈ 0.174`), no longer printed, is dropped.

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_nonlinmean_numerics ed839d34f480cba16fba75ba29f01a18 by=claude-author source=B:sec8:nonlinear-mean-numerics@a0793a6a93de0f010776eceed6943f658236bf1082f429af5174454eb26f8e30 -->

## §6.1.4, the exact reference of the continuous-mark benchmark: `APosteriori.PaperSpec.sec8_contmark_reference`

Manuscript (`body.tex:1212–1215`): "The affine coefficient A_i satisfies (6.2), and
U^π_i(e) = A_{i+1}h₀χ(e)/(1 + κ_F A_{i+1})."

Proposition: for a σ-finite `ν` on `ℝ`, `G = 1`, `κ_F, κ_B ≥ 0`, any `ā, c̄, ḡ, σ₀`, a floor
`h₀ = hχ` ν-a.e., `A` the scalar form of (6.2): every exact discrete solution has
`Y_i = A_i X_i + p_i` and `U_i(e) = A_{i+1}hχ(e)/(1 + κ_F A_{i+1})` ν-a.e., almost surely.

Correspondence: "A_i satisfies (6.2)" read with the affine relation that defines `A_i`; the scalar
`h` is the printed `h₀`. The conjunct "U_i is not ν-a.e. constant" (the unprinted "depending
nontrivially on the mark") is dropped.

Verdict: faithful (broader in `ν`).

<!-- spec-review: APosteriori.PaperSpec.sec8_contmark_reference ed839d34f480cba130659932d1d8ff66 by=claude-author source=B:ssec:contmark@3bc27e24d8b3ebf5d2b784c6177fbbdd64e62e73aa1518a279b38f9b4c9a3fd0 -->

## §6.1.6, the moments of the Lévy measure: `APosteriori.PaperSpec.sec8_infmark_measure`

Manuscript (`body.tex:1301–1305`): "ν(E) = ∞, ∫_E e ν(de) = ∞, ∫_E e² ν(de) = Λ" for
`ν(de) = Λe⁻² de` on `E = (0, 1]`.

Proposition: for `Λ > 0`, `nuInf Λ` (on ℝ, carried by (0, 1]) has infinite mass, infinite first
moment and `∫ e² dν = Λ`.

Correspondence: exact. The conjuncts `ρ²ν = Λ de` and the isometry of multiplication by `e`, no
longer printed, are dropped.

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_infmark_measure ed839d34f480cba19ec0431e49eb5a66 by=claude-author source=B:ssec:infmark@2a56a6e074aa83a6b28682abbcdc1d4cf68db6770a020218a7de2db4d805d52d -->

## §7.1.2, the drift of the full-tuple-law benchmark: `APosteriori.PaperSpec.sec9_fulllaw_drift`

Manuscript (`body.tex:1978–1980`): "Perturbing Z or U alone also changes the forward drift
through λ_Z E[δZ_i] or λ_U E[∫_E δU_i(e) ν(de)], respectively"; the benchmark of §6.1.2
(`body.tex:1138–1140`): `b = 𝔪_t − κ_F Y`, `𝔪 = λ_X E X + λ_Y E Y + λ_Z E Z + λ_U E∫U dν`.

Proposition: for a finite `ν`, any `κ_F, κ_B, λ's, σ₀, h₀`, a tuple `Θπ` and a candidate `Θ` with
the X and Y of `Θπ` almost surely: at every step, almost surely, the drift read along `Θ` with its
own laws minus the drift along `Θπ` equals `λ_Z E[δZ_i] + λ_U E[∫_E δU_i dν]`.

Correspondence: "Z or U alone" are the X, Y hypotheses (each case is the general identity with
the other difference zero). Hypothesis made explicit: ν finite (the printed ν(E) = 1; for
infinite ν, ∫U dν is undefined on L²); does not narrow. `Θπ` need not be exact: broader. The
drift is the population drift; the measured study uses the control-variate mean.

Witness: `sec9_fulllaw_drift_hypotheses` (the printed data, a unit Brownian shift, E[δZ_i] = 1).

Verdict: faithful (broader).

<!-- spec-review: APosteriori.PaperSpec.sec9_fulllaw_drift ed839d34f480cba17961c7c2552c07c2 by=claude-author source=B:sec9:fulllaw-drift@db3d3880263680ff9f109d28acdf5d33a3a79ff304d62d4ca72b56c89f0f1ccb -->

## §6.1.1, the coupling commutes with the mean: `APosteriori.PaperSpec.sec8_benchmark_mean_commute`

Manuscript (`body.tex:974`): "The mean-field terms depend on the law only through
G E X = E[GX]."

Proposition: for `G ∈ ℝ^{m×n}` and an integrable `X : Ω → ℝⁿ`, `G(∫X dP) = ∫ GX dP`.

Correspondence: the identity of the sentence; "depend on the law only through" is
`sec8_benchmark_projector` with `sec8_benchmark_state_law`. Any measure, not only a probability:
broader.

Witness: `sec8_benchmark_mean_commute_hypotheses`.

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_benchmark_mean_commute ed839d34f480cba102ce4c3360450754 by=claude-author source=B:sec8:linear-benchmark@1b3d3f6626ac9f86041a1ffd99818b31f0982dbf5ce4d18314df0552760e2339 -->

## §7.2.1, the martingale floor: `APosteriori.PaperSpec.sec9_martingale_floor`

Manuscript (`body.tex:2124–2127`): "With M̂ = 0, the reference martingale contributes an
irreducible error whose seed mean is …".

Proposition: on the grid drivers of a Lévy driver, for every candidate `Θ̂` with `M̂_N = 0`
almost surely and every reference `Θ`, `Σ_c E|M_{c,N}|² ≤ Dπ(Θ̂, Θ)`.

Correspondence: "irreducible" read as a lower bound of the true error (1.2) independent of the
other components of the candidate; the reference is any candidate (the exact tuple of the
state-nonlinear benchmark an instance): broader. The seed mean is a measurement.

Witness: `sec9_martingale_floor_hypotheses` (positive floor).

Verdict: faithful. No inventory entry carries this sentence yet, so no marker is recorded.

## Witness of `def_reg_projection` (`B:def:grid-sampling`)

The witness is now `APosteriori.Acceptance.def_reg_projection_hypotheses` at the integrands of a
solution in `𝒮`: for the solution `(X, Y, Z, U)` of the linear benchmark of `sec6_hypotheses`
(T = 1), on the cell `[0, 1]`, `zMat Z` (values in `ℝ^{m×d}`) and `uFib ν U` (values in
`L²(ν; ℝᵐ)`) are jointly strongly measurable with finite energy, from
`stronglyMeasurable_zMat_of_tuple`, `zMat_energy_lt_top` and their `uFib` analogues applied to
the solution's `toPaperWeakTuple`. The proposition is unchanged; its markers stand.
