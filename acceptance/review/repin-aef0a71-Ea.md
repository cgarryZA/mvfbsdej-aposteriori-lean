# Readings by the author of the particle statements of §6.2.4 at `aef0a71f` (author Ea)

Each entry reads the manuscript passage at `aef0a71f` (`manuscript/paper/body.tex`, and the proof
of Appendix D.3 in `appendices.tex`) and the proposition or definition side by side. These are
readings by the session that wrote the statements (`by=claude-author`), not independent reviews.

## The particle setting (shared by every statement below)

Manuscript (`body.tex:1628–1651`): "each checkpoint is evaluated as the closed-loop feedback
`ûᵢ = −R⁻¹Ŷᵢ` on a system of `p` interacting particles with independent initial data and driving
noises", `v̄ = p⁻¹𝟙ᵀv`, `ṽ = v − v̄𝟙`, `|v|²_p = p⁻¹∑|vᵃ|²`; "Replacing `E[Xᵢ]` and `E[Yᵢ]` by the
empirical means `X̄ᵢ` and `Ȳᵢ` gives the corresponding particle FBSDE in `ℝ^p`"; "Its Brownian and
jump integrands are `p × p` matrices … normalized Frobenius norm `|A|²_{p,F} = p⁻¹|A|²_F`, with
jump-integrand norm `ν(E)|A|²_{p,F}`. We write `Eπ,p` and `Dπ,p` for the resulting estimator and
discrete error."

Reading, recorded once for all statements:

* The driving noises. The `p` independent Brownian motions are the coordinates of the
  `p`-dimensional Brownian motion of one Lévy driver; the `p` independent compensated Poisson
  measures of intensity `ν` are the restrictions to `{a} × E` of one Poisson random measure on
  `Fin p × E` of intensity `count ⊗ ν` (`particleMarks`). Restrictions of a Poisson random measure
  to disjoint sets are independent Poisson random measures, and conversely `p` independent ones
  superpose to such a measure, so this is the printed noise. The initial data are any
  `X₀ ∈ L²(𝒢₀; ℝ^p)` with `𝒢₀` independent of the driver; the printed "independent initial data"
  (i.i.d. `N(0.5, 0.2²)` at the data) is an instance, and only Proposition 6.2(iii) and the second
  consequence need more (a second-moment bound, below).
* The jump coefficient `h₀` is a real number and `ν` a finite measure (`IsFiniteMeasure`): the
  printed `h₀ dÑ_t`, `h₀ = 0.3`, `ν(E) = 1`, and the printed jump norm `ν(E)|A|²_{p,F}` presuppose
  both. The jump of particle `a` moves only coordinate `a` by `h₀`.
* The particle FBSDE is the law-free system `particleCoeffs` on `ℝ^p`; it is discretised by the
  scheme (3.1)–(3.2) of §3 (`IsScheme`, `Follows`) on the grid drivers `levyL2GridDriversEnl` of
  the enlarged filtration, with step `τ = T/N`.
* `Eπ,p = p⁻¹ Eπ` and `Dπ,p = p⁻¹ Dπ` (`particleEpi`, `particleDpi`), `Eπ` and `Dπ` those of
  Definition 3.6 and (1.2) for the particle FBSDE. The coordinate sums of `Eπ` divided by `p` are
  the norms `|·|²_p`; the integrand term `∑_c E‖Z_c‖²` of `Dπ`, divided by `p`, is
  `E|Z|²_{p,F} + p⁻¹∑_c E‖U_c‖²_{L²(count⊗ν)}`, which for a mark-constant jump integrand
  `U_c(a, e) = U_{ca}` is `ν(E)E|U|²_{p,F}`, the printed norm; for integrands that vary with the
  mark it is the `L²` norm (broader than the printed `p × p` matrices, which are an instance).
* The sign conditions `R > 0` and `Q, Q̄, Q_T, Q̄_T ≥ 0` are hypotheses of every statement. §6.2.4
  does not print them; the paper grants them in Appendix D.2 (`appendices.tex:1158`: "Under
  `Q, Q̄, R, Q_T, Q̄_T > 0`, Assumption (A4) holds"), and they hold at the data. The statements
  ask `≥ 0` for the costs, which is weaker than D.2's `> 0`, so this narrows nothing the paper
  covers.

## §6.2.4, the Euler solution of the particle FBSDE: `APosteriori.PaperSpec.sec8_particles_euler`

Manuscript (`body.tex:1653–1664`): "Its Euler solution is `Y^π_i = Pᵢ X̃^π_i + Πᵢ X̄^π_i 𝟙`.
Define `𝖯ᵢ := PᵢI + (Πᵢ − Pᵢ)𝟙𝟙ᵀ/p`. Then `Z^π_i = σ₀𝖯_{i+1}`, `U^π_i = h₀𝖯_{i+1}`", with `Pᵢ`,
`Πᵢ` the recursions of `body.tex:1594–1601`.

Proposition: in the particle setting, for `R > 0`, `Q, Q̄, Q_T, Q̄_T ≥ 0`, `1 + κτ > 0` and
`1 + (κ + ā)τ > 0`, for every `X₀ ∈ L²(𝒢₀; ℝ^p)`: an exact discrete solution started at `X₀`
exists; every exact discrete solution has, almost surely, `Y_{c,k} = P_k (X_{c,k} − X̄_k) +
Π_k X̄_k` at every node `k` and coordinate `c`; at every step `i` and coordinate `c`, almost surely,
`Z_{cj,i} = σ₀ (𝖯_{i+1})_{cj}` for every `j` and `U_{c,i}(a, e) = h₀ (𝖯_{i+1})_{ca}` for
`count ⊗ ν`-almost every mark; `M ≡ 0`; and any two exact solutions with almost surely equal
initial data agree almost surely.

Correspondence:

* `Pᵢ`, `Πᵢ` are `InvData.Pr`, `InvData.Pb` (`invRic κ R Q Q_T τ N`, `invRic (κ + ā) R Q̄ Q̄_T τ N`),
  the printed recursions; `𝖯` is `InvData.Pmat`.
* "Its Euler solution is": every exact discrete solution (whatever its initial datum) has the
  printed form, existence for every square-integrable `𝒢₀`-measurable initial datum, and
  uniqueness. Existence and uniqueness make "its" (the) Euler solution well defined; uniqueness
  is the stronger reading of the definite article, and is true.
* The integrands: the Brownian integrand of backward coordinate `c` is row `c` of `Z ∈ ℝ^{p×p}`;
  the jump integrand is a function of the mark `(a, e)`, and the printed matrix entry `U_{ca}` is
  its value on `{a} × E`.
* `M ≡ 0` is not printed; the printed tuple `(Y, Z, U)` with the scheme forces it, and it is the
  martingale component of the Euler solution, so it is stated.
* Unprinted hypotheses: `R > 0`, the cost signs (above), and `1 + κτ > 0`, `1 + (κ + ā)τ > 0`,
  which make the denominators of the recursions positive (the hypotheses of
  `sec8_inventory_reference` for the population benchmark). They hold on every grid of the data.

Witness: `APosteriori.Acceptance.sec8_particles_euler_hypotheses` (two particles, `ν = δ₀`,
`T = 1`, `N = 40`, the reported parameters, `X₀ = 1/2`, the reported mean; the reported initial
law `N(0.5, 0.2²)` would need an independent Gaussian on the product space, which the hypotheses do
not need).

Verdict: faithful (with existence and uniqueness, slightly stronger than the printed sentence).

<!-- spec-review: APosteriori.PaperSpec.sec8_particles_euler ed839d34f480cba1f1cbb28b3316df4a by=claude-author source=B:ssec:lqinv-particles@33e9b658402aad2c6a427909a3e4c3d744aa6a0d4ed160ec426f095da11ccd0d -->

## §6.2.4, the minimiser of `J_{π,p}`: `APosteriori.PaperSpec.sec8_particles_minimiser`

Manuscript (`body.tex:1668–1690`): "The left-endpoint discretisation of the control objective is
`J_{π,p}(u) := E[∑_{i=0}^{N−1} τ(Q|X̃ᵢ|²_p + Q̄X̄ᵢ² + R|uᵢ|²_p) + Q_T|X̃_N|²_p + Q̄_T X̄_N²]`. Its
minimiser over adapted controls is `u⋆ᵢ = −kᵢX̃ᵢ − k̄ᵢX̄ᵢ𝟙`", with `ℓ`, `ℓ̄`, `S`, `S̄`, `k`, `k̄`
as printed.

Proposition: in the particle setting, for `R > 0` and `Q, Q̄, Q_T, Q̄_T ≥ 0`, for every
`X₀ ∈ L²(𝒢₀; ℝ^p)`: `u⋆ᵢ = −kᵢ X̃ᵢ − k̄ᵢ X̄ᵢ 𝟙` along its own state, `u⋆` is adapted and square
integrable, `J(u⋆) ≤ J(u)` in `[0, ∞]` for every adapted control `u`, and every adapted `u` with
`J(u) ≤ J(u⋆)` agrees with `u⋆` almost surely at every step.

Correspondence:

* "adapted controls": every `u` with `uᵢᵃ` strongly measurable for the node σ-algebra `ℱᵢ`
  (`IsAdaptedCtrl`), with no integrability. The state of `u` is the controlled particle recursion
  `X_{i+1} = Xᵢ + τ(−κXᵢ − āX̄ᵢ𝟙 + uᵢ) + ξᵢ` from `X₀` (`ctrlState`), the printed controlled dynamics
  with the empirical mean in place of `m_t`.
* `J` (`costJENN`) is the expectation of the cost in `[0, ∞]`, `∫⁻ ofReal(cost)`. Decision on
  T5's question: the cost is nonnegative, and the expectation of a nonnegative variable is in
  `[0, ∞]` for every adapted control; this is the natural reading of the printed `E[…]` over all
  adapted controls. Under it the sentence is true (no refutation). A Bochner-valued `J` over all
  adapted controls would give non-integrable costs the value `0` and make the sentence false, but
  that is an artefact of the Bochner integral, not a reading of the text. For square-integrable
  controls the two agree (`costJENN_eq_ofReal`), and `regret` uses the Bochner `costJ`, as
  Proposition 6.2(i) is stated for square-integrable controls.
* "Its minimiser … is `u⋆`": `u⋆` is a minimiser, and every adapted minimiser equals it almost
  surely (the definite article). `u⋆` is a feedback: `optCtrl` is defined along the closed-loop
  state `optState`, and the first conjunct shows the printed formula along the state of `u⋆`
  itself.
* `S`, `S̄`, `k`, `k̄` are `InvData.S`, `InvData.Sbar`, `InvData.gain`, `InvData.gainBar`, the
  printed recursions (`ctrlRic`, `ctrlGain` with `ℓ = 1 − κτ`, `ℓ̄ = 1 − (κ + ā)τ`).
* Unprinted hypotheses: `R > 0` and the cost signs (needed for `R + τS_{i+1} > 0`; above). No
  grid condition is needed.

Witness: `APosteriori.Acceptance.sec8_regret_hypotheses` (its sign conditions and `X₀ = 1/2` at
the data).

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_particles_minimiser ed839d34f480cba13a2303ae4320bc5e by=claude-author source=B:ssec:lqinv-particles@33e9b658402aad2c6a427909a3e4c3d744aa6a0d4ed160ec426f095da11ccd0d -->

## Proposition 6.2(i): `APosteriori.PaperSpec.sec8_regret_identity`

Manuscript (`body.tex:1701–1711`): "Assume that `Pᵢ, Πᵢ ≥ 0`, `φᵢ := 1 − τ(κ + Pᵢ/R) ∈ [0, 1]`,
`φ̄ᵢ := 1 − τ(κ + ā + Πᵢ/R) ∈ [0, 1]`. (i) For every adapted, square-integrable control `u`,
`ℛ_{π,p}(u) = E∑_{i=0}^{N−1} τ[(R + τS_{i+1})|ũᵢ + kᵢX̃ᵢ|²_p + (R + τS̄_{i+1})|ūᵢ + k̄ᵢX̄ᵢ|²]`."

Proposition: in the particle setting, for `R > 0`, `Q, Q̄, Q_T, Q̄_T ≥ 0`, under the hypotheses
`Pᵢ, Πᵢ ≥ 0`, `φᵢ, φ̄ᵢ ∈ [0, 1]` at every node `0 ≤ i ≤ N`, for every `X₀ ∈ L²(𝒢₀; ℝ^p)` and every
adapted square-integrable `u` with state `X = ctrlState X₀ u`: `regret X₀ u` equals the printed
expectation.

Correspondence:

* `ℛ_{π,p}(u) = J(u) − J(u⋆)` (`regret`), with the Bochner `J` (`costJ`); the control is square
  integrable, so `J(u)` is the expectation of an integrable cost.
* `X` is the state of `u`; `|ũᵢ + kᵢX̃ᵢ|²_p` is `pNormSq` of the vector `a ↦ ũᵢᵃ + kᵢX̃ᵢᵃ`, and
  `|ūᵢ + k̄ᵢX̄ᵢ|²` is the square of the absolute value of a real number, as printed.
* The standing hypotheses of the proposition are carried although (i) does not need them (the
  identity holds under `R > 0` and the cost signs alone); this is the printed claim.
* The index range of the hypotheses is not printed; it is read as every node `0 ≤ i ≤ N`, where
  `Pᵢ`, `Πᵢ`, `φᵢ`, `φ̄ᵢ` are defined (see 6.2(ii) for why this matters there).

Witness: `APosteriori.Acceptance.sec8_regret_hypotheses` (two particles, `ν = δ₀`, `T = 1`,
`N = 40`, the reported parameters: the sign conditions, `Pᵢ, Πᵢ ≥ 0` and `φᵢ, φ̄ᵢ ∈ [0, 1]` at
every node by `regret_hypotheses_of`, `X₀ = 1/2`, and the zero control).

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_regret_identity ed839d34f480cba1bbb0af2b63edb48c by=claude-author source=B:prop:regret@898096d6c6147a4b448df4fa6989e9058d62006a9b6b68df66b1eaaac3b161aa -->

## Proposition 6.2(ii): `APosteriori.PaperSpec.sec8_regret_bound` (statement only, not proved)

Manuscript (`body.tex:1712–1724`): "Let `Θ̂` be a square-integrable tuple with `X̂₀ = X₀` whose
forward component follows the particle Euler recursion under `û = −R⁻¹Ŷ`, with adapted `Ẑ, Û` and
admissible `M̂`. Then `|√ℛ_{π,p}(û) − √B_{π,p}| ≤ √(C_inv Eπ,p(Θ̂))`, `C_inv := 10Tw_max(1 +
TΔ_k)²/R²`, with `w_max := maxᵢ max{R + τS_{i+1}, R + τS̄_{i+1}}`,
`Δ_k := maxᵢ max{|kᵢ − Pᵢ/R|, |k̄ᵢ − Πᵢ/R|}`."

Proposition: the hypotheses of 6.2(i) (with the sign conditions and the range `0 ≤ i ≤ N`), every
exact Euler solution `Θπ` of the particle FBSDE with `X^π₀ = X₀` almost surely, every
`Θ̂ ∈ 𝒮_π` (`HVecCand`: square integrable, adapted, `Ẑ, Û` `ℱᵢ`-measurable, admissible `M̂` with
`M̂₀ = 0`) with `X̂₀ = X₀` almost surely and `X̂_{i+1} = X̂ᵢ + τ(−κX̂ᵢ − āX̄̂ᵢ𝟙 − R⁻¹Ŷᵢ) + ξᵢ` almost
surely: `|√(regret X₀ (−R⁻¹Ŷ)) − √(baseline X₀ Θπ)| ≤ √(cInv · particleEpi Θ̂)`.

Correspondence:

* `B_{π,p} = ℛ(u^FB)`, `u^FB = −R⁻¹Y^π` of the exact Euler solution with `X^π₀ = X₀` (the printed
  definition); `sec8_particles_euler` gives one, unique.
* `w_max`, `Δ_k` are maxima over the steps `i < N` (`S_{i+1}`, `kᵢ` exist for `i < N`).
* Index range of the hypotheses. Read as `0 ≤ i ≤ N`. T5 (reader) found that under the reading
  `i < N` the claim is false, and I checked its counterexample: `N = 1`, `T = τ = 1`, `p = 1`,
  `R = 1`, `κ = 0`, `ā = −0.95`, `Q = Q_T = Q̄_T = 0`, `Q̄ = 0.05`, `X₀ = 0`: `P ≡ 0`, `Π₁ = 0`,
  `Π₀ = 1`, `φ₀ = φ₁ = 1`, `φ̄₀ = 0.95`, `φ̄₁ = 1.95`; `J(u) = E u₀²`, `u⋆ = u^FB = 0`, `B = 0`; the
  candidate `Ŷ₀ = 20c`, `X̂₁ = −20c + ξ₀`, `Ŷ₁ = c`, `Ẑ = Û = 0`, `M̂ = 0` has `C^Y₀ = 0`,
  `r^Y_T = c`, `Eπ,1 = c²`, `√ℛ(û) = 20|c|`, `w_max = 1`, `Δ_k = 1`, `C_inv = 40`,
  `√(C_inv Eπ) = 2√10|c| < 20|c|`. The printed range is not `i < N` (it is unprinted), so this is
  not a refutation of the printed claim; the proof uses `φ_{i+1} ≤ 1` up to `i + 1 = N`
  (`D_i ≥ 1`, appendices.tex, (ii)), which confirms the reading.
* Status: statement only. T5 checked the printed proof (appendices.tex 1198–1295) by hand; I did
  not prove it.

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_regret_bound ed839d34f480cba15e2a2cc03444bdcb by=claude-author source=B:prop:regret@898096d6c6147a4b448df4fa6989e9058d62006a9b6b68df66b1eaaac3b161aa -->

## Proposition 6.2(iii): `APosteriori.PaperSpec.sec8_regret_rate` (statement only, not proved)

Manuscript (`body.tex:1725`): "`Δ_k = O(τ)`, and `B_{π,p} = O(τ²)` uniformly in `p`."

Proposition: for every finite `ν`, parameters with `R > 0` and nonnegative costs, `T > 0` and
`m₂`, there is `C` such that on every grid `τ = T/N` satisfying the hypotheses of Proposition 6.2:
`Δ_k ≤ Cτ`, and for every `p ≥ 1`, every particle setting, every `X₀ ∈ L²(𝒢₀; ℝ^p)` with
`E|X₀|²_p ≤ m₂` and every exact Euler solution `Θπ` with `X^π₀ = X₀`, `B_{π,p} ≤ Cτ²`.

Correspondence:

* `O(τ)`, `O(τ²)` as `τ → 0`: a constant for all grids of the horizon satisfying the hypotheses.
  Equivalent to a bound for small `τ` because the iterates are bounded.
* "uniformly in `p`": `C` is chosen before `p`, the probability space and the data.
* The second-moment bound `E|X₀|²_p ≤ m₂` is an added hypothesis (H3 of T5), and `C` depends on
  `m₂` and on `ν` (through `E|ξᵢ|²_p = (σ₀² + h₀²ν(E))τ`). Without a moment bound "uniformly in
  `p`" is false: `X₀ = √p·x₀𝟙` has `E|X₀|²_p = p x₀²`, and `B_{π,p}` grows like `p` when
  `k̄_{N−1} ≠ Π_{N−1}/R`. The paper's proof ("the maximum is bounded uniformly in `p` and `τ`")
  uses it, and the printed initial data (i.i.d., `E|X₀|²_p = E|X₀¹|² = 0.29`) satisfy it. It
  narrows the claim only by excluding the false case.
* Proof gap noted by T5: the printed proof uses `0 ≤ ℓ ≤ 1`, i.e. `κ ≥ 0`, `κ + ā ≥ 0`, which the
  hypotheses do not give; T5 argues the claim survives by a Grönwall bound. I did not check this.
* Status: statement only, not proved.

Verdict: faithful (with the recorded moment hypothesis).

<!-- spec-review: APosteriori.PaperSpec.sec8_regret_rate ed839d34f480cba1dc1c65168fd8b904 by=claude-author source=B:prop:regret@898096d6c6147a4b448df4fa6989e9058d62006a9b6b68df66b1eaaac3b161aa -->

## After Proposition 6.2, the limit: `APosteriori.PaperSpec.sec8_regret_limit` (statement only)

Manuscript (`body.tex:1729–1733`): "At fixed `τ` and `p`, part (ii) gives
`Eπ,p(Θ̂) → 0 ⟹ ℛ_{π,p}(û) → B_{π,p}`."

Proposition: the setting and hypotheses of 6.2(ii), an exact Euler solution `Θπ` with
`X^π₀ = X₀`, and a sequence `Θ̂ₙ` of candidates each as in 6.2(ii): if `Eπ,p(Θ̂ₙ) → 0` then
`ℛ(−R⁻¹Ŷₙ) → B_{π,p}`.

Correspondence: "at fixed `τ` and `p`": the grid, `p`, the probability space, the data and `X₀`
are fixed and only the candidate varies. Immediate from (ii) (`C_inv` fixed). Status: statement
only, not proved.

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_regret_limit ed839d34f480cba1fffd64a4103773af by=claude-author source=B:sec8:regret-consequences@8cb1fb1012a41db7856a4bde6a675f262ea286a6228a4f331b76b873d4aa6145 -->

## After Proposition 6.2, the bound: `APosteriori.PaperSpec.sec8_regret_consequence` (statement only)

Manuscript (`body.tex:1736–1740`): "By parts (ii) and (iii), `ℛ_{π,p}(û) ≤ C(Eπ,p(Θ̂) + τ²)`,
with `C` independent of `p`."

Proposition: the quantifier order of (iii) (finite `ν`, data with the sign conditions, `T > 0`,
`m₂`, then `C`), and for every grid satisfying the hypotheses, every `p`, setting, `X₀` with
`E|X₀|²_p ≤ m₂`, exact Euler solution `Θπ` and candidate `Θ̂` as in (ii):
`ℛ(−R⁻¹Ŷ) ≤ C(Eπ,p(Θ̂) + τ²)`.

Correspondence: "`C` independent of `p`": chosen before `p`; it is also independent of the grid
and the candidate, as the bound is meant as a bound in `τ`. The moment hypothesis is that of
(iii), for the same reason. Status: statement only, not proved.

Verdict: faithful (with the recorded moment hypothesis).

<!-- spec-review: APosteriori.PaperSpec.sec8_regret_consequence ed839d34f480cba1cba27224e50f61bb by=claude-author source=B:sec8:regret-consequences@8cb1fb1012a41db7856a4bde6a675f262ea286a6228a4f331b76b873d4aa6145 -->

## Definitions of the closure

* `APosteriori.InvData`, `APosteriori.InvData.mk` and its fields `κ`, `abar`, `R`, `Q`, `Qbar`,
  `QT`, `QbarT`, `σ₀`, `h₀`: the nine real parameters of §6.2.4 (`body.tex:1565–1571`), `σ₀`, `h₀`
  real numbers. Faithful.
* `APosteriori.particleMarks ν p`: `count ⊗ ν` on `Fin p × E`. Faithful (the noise reading above).
* `APosteriori.empMean v = p⁻¹ ∑ₐ vᵃ`, `APosteriori.empCentre v = v − v̄𝟙`,
  `APosteriori.pNormSq v = p⁻¹ ∑ₐ (vᵃ)²`: `v̄`, `ṽ`, `|v|²_p` of `body.tex:1636–1640`. Faithful.
* `APosteriori.invRic k R q qT τ N`: `r_N = q_T`, `rᵢ = ((1 − kτ)r_{i+1} + τq)/(1 + kτ + τr_{i+1}/R)`,
  the recursions `P`, `Π` of `body.tex:1594–1601` at `(κ, Q, Q_T)`, `(κ + ā, Q̄, Q̄_T)` (real
  division, positive denominators under the stated hypotheses). Faithful.
* `APosteriori.InvData.Pr`, `APosteriori.InvData.Pb`: `invRic κ R Q Q_T τ N`,
  `invRic (κ + ā) R Q̄ Q̄_T τ N`. Faithful.
* `APosteriori.InvData.Pmat τ N p k a b = (if a = b then P_k else 0) + (Π_k − P_k)/p`:
  `𝖯_k = P_kI + (Π_k − P_k)𝟙𝟙ᵀ/p` (`body.tex:1657`). Faithful.
* `APosteriori.ctrlRic k R q qT τ N`: `S_N = q_T`, `Sᵢ = τq + (1 − kτ)²R S_{i+1}/(R + τS_{i+1})`;
  `APosteriori.ctrlGain`: `kᵢ = (1 − kτ)S_{i+1}/(R + τS_{i+1})` (`body.tex:1677–1690`, `ℓ = 1 − κτ`,
  `ℓ̄ = 1 − (κ + ā)τ`). Faithful.
* `APosteriori.InvData.S`, `Sbar`, `gain`, `gainBar`: at `(κ, Q, Q_T)` and `(κ + ā, Q̄, Q̄_T)`.
  Faithful.
* `APosteriori.InvData.wMax`, `APosteriori.InvData.gainGap`: `maxᵢ max{R + τS_{i+1}, R + τS̄_{i+1}}`
  and `maxᵢ max{|kᵢ − Pᵢ/R|, |k̄ᵢ − Πᵢ/R|}` over `i < N`; `APosteriori.InvData.cInv τ N T =
  10 T w_max/R² · (1 + TΔ_k)²` (`body.tex:1716–1724`). Faithful.
* `APosteriori.particleSigma p σ₀`: the array `σ₀ I_p`. Faithful.
* `APosteriori.particleInd ν p a`: `𝟙_{{a} × E}` in `L²(count ⊗ ν)`. Faithful.
* `APosteriori.lpSingle ν k r`: `e ↦ r(e) e_k` in `L²(ν; ℝ^ι)`. Faithful.
* `APosteriori.particleJump ν p h₀ = ∑ₐ lpSingle a (h₀ 𝟙_{{a}×E})`: `(a, e) ↦ h₀ eₐ`, the jump of
  particle `a` moves coordinate `a` by `h₀`. Faithful.
* `APosteriori.particleCoeffs ν p c`: `b = −κx − āx̄𝟙 − R⁻¹y`, `σ = σ₀I_p`, `h = particleJump`,
  `f = −κy − āȳ𝟙 + Q x̃ + Q̄ x̄𝟙`, `g = Q_T x̃ + Q̄_T x̄𝟙`, ignoring time, `z`, `u` and the law: the
  optimality system of `body.tex:1578–1584` with `E[X]`, `E[Y]` replaced by the empirical means
  (`body.tex:1642–1643`). Faithful.
* `APosteriori.particleIntegrand ν p c a`: the forward integrand of coordinate `a` of
  `particleCoeffs`, `(σ₀eₐ, h₀𝟙_{{a}×E})` (`particleIntegrand_fst`, `particleIntegrand_snd`).
  Faithful.
* `APosteriori.particleNoise G c i ω a`: `ξᵢᵃ = σ₀ΔWᵢᵃ + h₀ΔÑᵢᵃ`, the increment of
  `particleIntegrand a` over step `i` (an `ℱ_{i+1}`-measurable representative). Faithful.
* `APosteriori.ctrlState G c X₀ u`: `X₀`, `X_{i+1} = Xᵢ + τ(−κXᵢ − āX̄ᵢ𝟙 + uᵢ) + ξᵢ`, the
  controlled particle dynamics (`body.tex:1565`, empirical mean, Euler step). Faithful.
* `APosteriori.ctrlCost`, `APosteriori.costJ`, `APosteriori.costJENN`: the cost along a path and
  `J_{π,p}` of `body.tex:1668–1672`, as a Bochner integral and in `[0, ∞]`. Faithful.
* `APosteriori.optState`, `APosteriori.optCtrl`: the closed-loop state of
  `u⋆ᵢ = −kᵢX̃ᵢ − k̄ᵢX̄ᵢ𝟙` and `u⋆` along it (`body.tex:1673–1675`). Faithful.
* `APosteriori.regret G c X₀ u = J(u) − J(u⋆)`; `APosteriori.valueCtrl c Y = −R⁻¹Yᵢ`;
  `APosteriori.baseline G c X₀ Θπ = ℛ(−R⁻¹Y^π)` (`body.tex:1691–1697`). Faithful.
* `APosteriori.IsAdaptedCtrl`, `APosteriori.IsL2Ctrl`: `uᵢᵃ` is `ℱᵢ`-measurable, `uᵢᵃ ∈ L²`.
  Faithful.
* `APosteriori.particleEpi = p⁻¹ Eπ`, `APosteriori.particleDpi = p⁻¹ Dπ` for the particle FBSDE:
  `Eπ,p`, `Dπ,p` (`body.tex:1644–1651`; the setting section above). Faithful.

<!-- def-review: APosteriori.InvData f743d5d40f14218f0000000000000000 by=claude-author -->
<!-- def-review: APosteriori.InvData.Pb d438d97e78c08a74eebf1f65225bffa7 by=claude-author -->
<!-- def-review: APosteriori.InvData.Pmat 26cc96c6daf1661a3f16b6c9b2a609b9 by=claude-author -->
<!-- def-review: APosteriori.InvData.Pr d438d97e78c08a74ae3b898a504c029d by=claude-author -->
<!-- def-review: APosteriori.InvData.Q 6013a3f6aa81350f4080236c7f4bd64b by=claude-author -->
<!-- def-review: APosteriori.InvData.QT 6013a3f6aa81350f656d29745e6b3c9c by=claude-author -->
<!-- def-review: APosteriori.InvData.Qbar 6013a3f6aa81350f66c051d651c9b070 by=claude-author -->
<!-- def-review: APosteriori.InvData.QbarT 6013a3f6aa81350fde6264e082bf590b by=claude-author -->
<!-- def-review: APosteriori.InvData.R 6013a3f6aa81350fd445e10be1e8aec9 by=claude-author -->
<!-- def-review: APosteriori.InvData.S d438d97e78c08a74ec50d3c6d1045215 by=claude-author -->
<!-- def-review: APosteriori.InvData.Sbar d438d97e78c08a74b5d2220758a86c16 by=claude-author -->
<!-- def-review: APosteriori.InvData.abar 6013a3f6aa81350fbff3549d8b9002bd by=claude-author -->
<!-- def-review: APosteriori.InvData.cInv 9f02d34418e81fa57178ae76658a86a9 by=claude-author -->
<!-- def-review: APosteriori.InvData.gain 63c83769868a943b35f7ad046b9a250a by=claude-author -->
<!-- def-review: APosteriori.InvData.gainBar 63c83769868a943bd4b58e3f6b9607fb by=claude-author -->
<!-- def-review: APosteriori.InvData.gainGap 5ffee1ceabfa150c57df998b7233eff4 by=claude-author -->
<!-- def-review: APosteriori.InvData.h₀ 6013a3f6aa81350f3d576dcadfde59f9 by=claude-author -->
<!-- def-review: APosteriori.InvData.mk a4616842e938461d0000000000000000 by=claude-author -->
<!-- def-review: APosteriori.InvData.wMax 5ffee1ceabfa150c2f3a8f763c4f48d2 by=claude-author -->
<!-- def-review: APosteriori.InvData.κ 6013a3f6aa81350f9e2422a0a9f5747e by=claude-author -->
<!-- def-review: APosteriori.InvData.σ₀ 6013a3f6aa81350f05406b97ebd0e6ab by=claude-author -->
<!-- def-review: APosteriori.IsAdaptedCtrl f5541d426af70eb53dcf59292309052d by=claude-author -->
<!-- def-review: APosteriori.IsL2Ctrl bc757dcec77441cf8ff8aece5b7cd989 by=claude-author -->
<!-- def-review: APosteriori.baseline 1a1bdcf4a3866c491ad8ced20656763d by=claude-author -->
<!-- def-review: APosteriori.costJ af59602984fb9af524e79976e9784104 by=claude-author -->
<!-- def-review: APosteriori.costJENN 639f860d7fa52e59ad9cf0d11fd7b863 by=claude-author -->
<!-- def-review: APosteriori.ctrlCost 54a0aa48174623ee00c33f84e665f71b by=claude-author -->
<!-- def-review: APosteriori.ctrlGain 7db97f471b32a031bb2f634c8092e84b by=claude-author -->
<!-- def-review: APosteriori.ctrlRic ab3a4e6d871ccb26003e47d4a8292aaa by=claude-author -->
<!-- def-review: APosteriori.ctrlState 56cfc1a42511bd3462d409cdc7f9edef by=claude-author -->
<!-- def-review: APosteriori.empCentre cb57c78545ed6657513aa03accba929a by=claude-author -->
<!-- def-review: APosteriori.empMean d6b0083cf9bba087b7a90ee9436e46b7 by=claude-author -->
<!-- def-review: APosteriori.invRic ab3a4e6d871ccb2691eadaa74db33542 by=claude-author -->
<!-- def-review: APosteriori.lpSingle 343f4011d5c0f7beb7eea19090e3f902 by=claude-author -->
<!-- def-review: APosteriori.optCtrl 53b1b87ae0c05714118dfb3671f018c3 by=claude-author -->
<!-- def-review: APosteriori.optState adb236ef429358b7bda49b02b295ce6b by=claude-author -->
<!-- def-review: APosteriori.pNormSq d6b0083cf9bba08772d77a77dac3dd45 by=claude-author -->
<!-- def-review: APosteriori.particleCoeffs 78a7252623ecb69b4ba74044d906cb8f by=claude-author -->
<!-- def-review: APosteriori.particleEpi e1ca0c441b1a0b19340b2c7da5d18c63 by=claude-author -->
<!-- def-review: APosteriori.particleInd b85a132a72dc744518958dc343256ef2 by=claude-author -->
<!-- def-review: APosteriori.particleIntegrand e4bd25ff2fa7fd9e99caf765992e54ed by=claude-author -->
<!-- def-review: APosteriori.particleJump f6ad161d055c58ba41909cd926a56786 by=claude-author -->
<!-- def-review: APosteriori.particleMarks 2ecef6e645d240817e1eb11ec08634d4 by=claude-author -->
<!-- def-review: APosteriori.particleNoise f33e47b7f661ad7bda93c0abfa3d1706 by=claude-author -->
<!-- def-review: APosteriori.particleSigma 45158f5d38420a8e63c9101e0f4a0e7c by=claude-author -->
<!-- def-review: APosteriori.regret af59602984fb9af588154b9c48112927 by=claude-author -->
<!-- def-review: APosteriori.valueCtrl 221ec3a4787c13b60bd8d77ccc266172 by=claude-author -->
<!-- def-review: APosteriori.particleDpi 924a0cdf833753ef603b9718bff9c684 by=claude-author -->
