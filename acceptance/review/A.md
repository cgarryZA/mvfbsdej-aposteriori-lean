# Reviews of statements of the companion well-posedness paper (`e939294`)

The entries of the well-posedness paper's reviews whose propositions this repository carries in
`Dissertation/PaperSpec/A/` because the proofs of the paper use them. Each entry reads the
manuscript passage and the proposition side by side. The marker records the hash of the proposition
reviewed; a change of the proposition reopens the entry.

## Remark 2.6, (2.8): `Dissertation.PaperSpec.A.eq_coupling`

Manuscript (`paper/sections/02-model-assumptions.tex`, Remark "Wasserstein bounds"): for two
diagonal inputs `(Θ, μ), (Θ', μ')` at the same time on the same probability space, the pair
`(Θ, Θ')` is a coupling of `(μ, μ')`, so
`W₂(μ, μ')² ≤ 𝔼[|δX|² + |δY|² + |δZ|²_F + ‖δU‖²_{L²(ν)}]`.

Proposition: for every probability space, every σ-finite `ν` on a countably generated `(E, ℰ)`,
all `n, m, d`, and all `Θ, Θ' : Ω → H` in `L²`,
`w2H (lawP2 P Θ) (lawP2 P Θ')² ≤ ∫ (‖δX‖² + ‖δY‖² + ‖δZ‖² + ‖δU‖²) dP`.

Correspondence:

* `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)` is `TupleH ν n m d`; the `m × d` channel is
  `EuclideanSpace ℝ (Fin m × Fin d)`, whose norm is the Frobenius norm; the `U` channel is
  `Lp (EuclideanSpace ℝ (Fin m)) 2 ν` with its norm.
* `W₂` for the Hilbert norm of `H` is `w2H`: the 2-Wasserstein distance (infimum over couplings of
  the quadratic cost, `w2sq`, `IsCoupling`, `transportCostSq`) of the images under `toL2`, the
  identification of `H` with the `ℓ²` product of its channels.
* `μ = Law(Θ)` is `lawP2 P Θ`, the image measure for `Θ ∈ L²`.
* The proposition is broader than the printed claim: it holds for any two square-integrable
  tuples on one probability space, not only for two diagonal inputs at a common time. The printed
  claim is the instance at two diagonal inputs, which are square integrable (Definition 2.1).

Verdict: faithful (broader, printed claim an instance).

<!-- spec-review: Dissertation.PaperSpec.A.eq_coupling ed839d34f480cba17af7c36ae6c33114 by=claude-author -->

## Remark 2.6, (2.9): `Dissertation.PaperSpec.A.eq_couplingT`

Manuscript: `W₂(ρ, ρ')² ≤ 𝔼|δX|²` for the induced terminal laws `ρ = Law(X_T)`,
`ρ' = Law(X'_T)`, "the `X`-marginal case of (2.8)".

Proposition: for every probability space, all `n` and all `X, X' : Ω → ℝⁿ` in `L²`,
`w2P (lawP2 P X) (lawP2 P X')² ≤ ∫ ‖X − X'‖² dP`, with `w2P` the 2-Wasserstein distance of the
Euclidean norm on `P₂(ℝⁿ)`.

Correspondence: `X_T, X'_T ∈ L²(Ω, ℱ_T; ℝⁿ)` in the manuscript; the proposition asks square
integrability only, so it is broader, and the printed claim is its instance at `ℱ_T`-measurable
terminal values.

Verdict: faithful (broader, printed claim an instance).

<!-- spec-review: Dissertation.PaperSpec.A.eq_couplingT ed839d34f480cba1b0b3c75b14edd5d3 by=claude-author -->

## Theorem 3.5: `Dissertation.PaperSpec.A.thm_cwp`, and its continuous dependence

Manuscript (`paper/sections/03-main-results.tex`, Theorem `thm:cwp`): for every horizon `T > 0`,
under Assumptions 2.2–2.5 the system (1.1) admits a solution `Θ = (X, Y, Z, U) ∈ ℍ`, unique by
Theorem 3.3 and depending continuously on the coefficients and data in the sense of the estimate
(3.1) of Theorem 3.1.

Proposition `thm_cwp`: for every stochastic basis of §2 (`enlJoint`), all `n, m, d ≥ 1`, `T > 0`,
all `L, α, β₁, β₂`, `G`, coefficients `C` and initial datum `ξ₀ : Ω → ℝⁿ`, under (2.3) and
Assumptions 2.2–2.5: there are `X, Y, Z, U` with `Solution`, and any two `Solution`s with this
datum have `X` and `Y` indistinguishable on `[0, T]`, and `𝔼 ∫_0^T |Z¹ − Z²|²_F dt = 0`,
`𝔼 ∫_0^T ‖U¹ − U²‖²_{L²(ν)} dt = 0`, coordinatewise.

Correspondence:

* Hypotheses: as for Theorem 3.1 (system 1): (2.3) `JointBorel`, Assumption 2.2 `Assumption22`
  with the initial datum (which carries `ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)`), 2.3 `Assumption23` with `L`, 2.4
  `G.rank = min m n`, 2.5 `Assumption25`.
* "admits a solution `Θ ∈ ℍ`": the existential over `Solution`, the solution notion reviewed in
  `definitions.md` (paths càdlàg on `[0, T]`, `S²` bounds, predictable `Z, U` in `H²`, the
  identities of (1.1) almost surely at every time).
* "unique": equality in `ℍ`, whose elements are classes: `S²` identifies indistinguishable
  processes, `H²_W` and `H²_N` identify processes equal `dt ⊗ dP`-almost everywhere on `[0, T]`,
  which is the vanishing of the energies of the differences (`Z` and `U` vanish off `[0, T]`).
  The proposition asks uniqueness among solutions in `ℍ`, the class of the theorem; uniqueness
  in `ℍ_weak`, which the theorem cites, is Theorem 3.3's own claim (`A:thm:uniq`).
* "depending continuously on the coefficients and data in the sense of the estimate (3.1)": the
  second clause of the claim, the proposition `thm_stab` of Theorem 3.1, reviewed above. The
  manuscript names the sense, the estimate itself, so no separate continuity statement (a
  modulus, or continuity of a solution map in a topology) is read into it.

Witness: `Dissertation.Acceptance.A.thm_cwp_hypotheses`: at the instance of the Theorem 3.1
witness, system 1 (Example 5.1(i), `β₁ = β₂ = 1`, `σ_c = 0`, `h_c = 0`, datum `0`, `ν = δ₀`,
`n = m = d = 1`, `T = 1`, `G = 1`, `L = α = 1`) satisfies (2.3) and Assumptions 2.2–2.5, stated in
the order of the proposition.

Verdict: faithful.

<!-- spec-review: Dissertation.PaperSpec.A.thm_cwp ed839d34f480cba10deeabcd10e6e74d by=claude-author -->

## Assumption 2.4 (the bounds after "Then"): `Dissertation.PaperSpec.A.ass_G`

Manuscript (`paper/sections/02-model-assumptions.tex`, Assumption `ass:G`): `G ∈ ℝ^{m×n}` has
full rank; `‖G‖` its operator norm, so `|Gv| ≤ ‖G‖ |v|` and `|G*v| ≤ ‖G‖ |v|`, and `s_min(G) > 0`
its smallest singular value; `c_G := s_min(G)⁻²`. Then `|x|² ≤ c_G |Gx|²` (`m ≥ n`),
`|y|² ≤ c_G |G*y|²` (`n ≥ m`); when `G*` is injective the second bound extends to
`|Z|²_F ≤ c_G |G*Z|²_F` and `‖U‖²_{L²(ν)} ≤ c_G ‖G*U‖²_{L²(ν)}`.

Scope decision: the assumption is the full rank of `G`, which every statement using it carries
as `G.rank = min m n`; the rest of the environment asserts consequences, stated as `ass_G`.

Proposition: for `m, n ≥ 1` and `G` with `G.rank = min m n`: `0 < sMin G`; the two operator-norm
bounds with `‖GX G‖`; the two coercivity bounds with `(sMin G ^ 2)⁻¹`; and, if the adjoint of
`GX G` is injective, the bounds for `Z ∈ ℝ^{m×d}` (every `d`, `GZ`) and `U ∈ L²(ν; ℝᵐ)` (every
measure `ν`, `GU`), with the adjoints of `GZ`, `GU` for `G*`.

Correspondence: `G*` is the adjoint (`Gᵀ` for real `G`); `GX, GZ, GU, sMin` are reviewed in
`definitions.md` (`sMin` is the smallest of the `min(m, n)` singular values, the square root of
the least eigenvalue of `GᵀG` or `GGᵀ`); `c_G = (sMin G ^ 2)⁻¹`. The `U` bound is asserted for
every measure `ν` on every measurable `E`, broader than the standing σ-finite `ν`.

Witness: `Dissertation.Acceptance.A.ass_G_hypotheses` (`m = n = 1`, `G = 1`).

Verdict: faithful (the `U` clause broader, the printed claim an instance).

<!-- spec-review: Dissertation.PaperSpec.A.ass_G ed839d34f480cba1654da9b84ef073af by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.A.ass_G--claude-auditor--2026-10-19T04_00_03Z.md`).
<!-- spec-review: Dissertation.PaperSpec.A.ass_G ed839d34f480cba1654da9b84ef073af by=claude-auditor -->

## Remarks 2.7–2.11: `Dissertation.PaperSpec.A.rem_diag_mono`, `rem_diag_mono_converse`, `rem_intrinsic_uniform`, `rem_intrinsic_coupling`, `rem_intrinsic_basis`, `rem_beta1_fibre`, `rem_beta1_dich`, `rem_beta1_zero`, `rem_margin_reduce`, `rem_margin_unweighted`, `rem_margin_sharp`

Manuscript: Remark 2.7 (`rem:G-pairing`) explains the role of the full-rank `G`; its mathematical
content, `G`-coercivity controlling the forward variables when `m ≥ n` and the backward ones when
`n ≥ m`, is the bounds of Assumption 2.4 (claim `A:ass:G`, proposition `ass_G`), so the claim is
recorded as a duplicate of `A:ass:G`. Remark 2.8 (`rem:diag-mono`): the pointwise form of (2.7)
gives Assumption 2.5 by taking expectations, and the converse fails (Proposition 3.8); Examples
5.1(i) and 5.4 verify Assumption 2.5 exactly and perturbatively. Remark 2.9 (`rem:intrinsic`): for
`t > 0`, `ℱ_t` supports a uniform variable, a function of `W¹_t`; every coupling of two laws in
`P₂(H)` is the joint law of two `ℱ_t`-measurable inputs (Kallenberg, Lemma 4.22); so Assumptions
2.3 and 2.5 are properties of the coefficients, not of the basis; no richness of `ℱ_0` is needed;
the proofs use only the expected diagonal form. Remark 2.10 (`rem:beta1-dich`): for `ν ≠ 0`,
`L²(ν) ≠ {0}`; (2.7) with `δX = δY = δZ = 0` reduces to the jump channel; an additive
`h = h(t, x, e)` forces `β₁ = 0`, hence `m ≥ n` and `α, β₂ > 0`; when `m < n` the jump coefficient
must be `U`-dissipative; at `ν = 0` the restriction disappears (Example 5.2, both rank branches);
the theorem does not cover the additive form when `m < n`, `ν ≠ 0`; a comparison with
domination-monotonicity results (literature, claim `A:rem2.10:domination`). Remark 2.11
(`rem:margin`): the definition (2.12) of a margin; (2.7) with `β̄₁, β̄₂` is (2.12) with
`β̄ᵢ − c` and margin `c` for `0 < c < min β̄ᵢ`; for `m = n` a margin `c` in (2.12) gives `c / c_G`,
"not `c`", in the unweighted form (2.13).

Propositions:

* `rem_diag_mono` — Remark 2.8, first half, under (2.3) and Assumption 2.3 with some `L`: the
  pointwise inequality at almost every `t`, all points and laws, gives (2.7) (`Mono27At`) at almost
  every `t`.
* `rem_diag_mono_converse` — Remark 2.8, second half: at `n = m = d = 1` and every `T > 0`, the
  system of Proposition 3.8 (Example 5.1(i) with the drift (3.6), `β₁ = 2`, `β₂ = 1`, `ε = 1`)
  satisfies (2.3), Assumption 2.3 and Assumption 2.5 at `G = 1`, and for no `β ≥ 0`, `β'` the
  pointwise inequality.
* `rem_intrinsic_uniform`, `rem_intrinsic_coupling` — Remark 2.9, the uniform variable
  `Φ(W¹_t / √t)` and the realisation of couplings, over `enlJoint 𝒢₀ D h𝒢₀`, `d ≥ 1`, `t > 0`.
* `rem_intrinsic_basis` — Remark 2.9, "intrinsic": for two standing bases with the same `ν`, `d ≥ 1`
  and any `𝒢₀, 𝒢₀'` (no condition on `ℱ_0`), coefficients with (2.3) and `T > 0`, Assumption 2.3
  holds over one exactly when over the other, and, Assumption 2.3 holding, so does Assumption 2.5.
* `rem_beta1_fibre`, `rem_beta1_dich`, `rem_beta1_zero` — Remark 2.10 as listed above, with `n,
  m ≥ 1`, `T > 0`, `G` of full rank; "additive" read as `h(t, θ, μ) = h(t, θ', μ')` whenever
  `θ, θ'` have the same forward state; at `ν = 0` the instance is Example 5.1(i) at `n = m`, the
  `m < n` branch being `ex_brownian` (Example 5.2, whose generator has an additive jump
  coefficient).
* `rem_margin_reduce`, `rem_margin_unweighted`, `rem_margin_sharp` — Remark 2.11: the reduction
  for `0 < c < min β̄ᵢ`; for `m = n`, `G` of full rank, `c_G = s_min(G)⁻²` and `c > 0`, (2.12) with
  margin `c` gives (2.13) with margin `c / c_G`; and "not `c`": at `n = m = d = 1`, `G = 1/2`, the
  scaled Example 5.1(i) has (2.12) with margin `1` and fails (2.13) with margin `1`.

Correspondence:

* (2.7), (2.12), (2.13) are read with the expectation of the pairing existing (`Mono27At`,
  `Margin212`, `Margin213`). The printed step of Remark 2.8 ("taking expectations") holds without
  further hypotheses in the extended reading: the positive part of the pairing is bounded by the
  integrable right-hand side, so its expectation exists in `[−∞, ∞)`. For the integrable reading
  the proposition assumes (2.3) and Assumption 2.3, which hold wherever Assumption 2.5 is used; for
  a coefficient without them the pairing need not be integrable (`b = −y − y³` along
  `Y ∈ L² \ L⁴`). The minimum manuscript change is to say "under Assumption 2.3 and (2.3)" or to
  state the extended reading.
* Remark 2.9's basis independence of Assumption 2.5 is stated given Assumption 2.3 (which supplies
  the integrability of the pairing on both bases); for Assumption 2.3 it is unconditional given
  (2.3). Without (2.3) an integrand on `H × H` need not be measurable for a coupling, which is why
  (2.3) is assumed, as it is standing in the paper. "The proofs use only the expected diagonal
  form" is a statement about the proofs, not formalised.
* Remark 2.10's "so `β₁ > 0` forces `h` to be strictly `U`-dissipative" is the reading of the first
  conjunct; "the restriction is structural" is exposition.
* Remark 2.11's "is" (the bound is (2.12)) is stated as the implication used; "recording weaker
  constants turns the difference into slack, which a perturbation … leaves intact" is the
  mechanism of Corollary 3.6, reviewed there.

Witnesses: `Dissertation.Acceptance.A.rem_affine_hypotheses` (Example 5.1(i) with `β₁ = β₂ = 1`
over a Lévy driver with `d = 1`, `ν = δ₀ ≠ 0`, `𝒢₀ = ⊥`, `T = 1`: (2.3), Assumption 2.3, the
pointwise condition, Assumption 2.5 with `G = 1`, and `0 < 1/2 < 1`); `rem_margin_hypotheses`
(the same system has (2.12) with constants and margin `1/2`); `rem_coupling_hypotheses`
(`δ_{(0,0)}` couples `δ₀` with itself); `ex_concrete_hypotheses`, `ex_brownian_hypotheses`.

Verdict: faithful, with the readings listed (the integrable reading of (2.7) in Remark 2.8, and
Assumption 2.3 assumed for the basis independence of Assumption 2.5).

<!-- spec-review: Dissertation.PaperSpec.A.rem_diag_mono ed839d34f480cba1e7ac23388d31fdc9 by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.rem_diag_mono_converse ed839d34f480cba14b5e4594e14d9dc7 by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.rem_intrinsic_uniform ed839d34f480cba13b7a9a5f65a5b218 by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.rem_intrinsic_coupling ed839d34f480cba1ff8eb9ca359fa48b by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.rem_intrinsic_basis ed839d34f480cba173243f3338d3fedc by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.rem_beta1_fibre ed839d34f480cba1c9fa0ba4a3588e95 by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.rem_beta1_dich ed839d34f480cba1312ac03d25ff8ea1 by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.rem_beta1_zero ed839d34f480cba10a600b0e388b329d by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.rem_margin_reduce ed839d34f480cba15843e0ffe4756126 by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.rem_margin_unweighted ed839d34f480cba1ba4163c9b3d796bd by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.rem_margin_sharp ed839d34f480cba1f5295e520594119c by=claude-author -->

## Section 2, the setting: `Dissertation.PaperSpec.A.sec2_separable`, `sec2_infinite_activity`, `eq_compid`, `eq_zeromean`, `sec2_prp`, `sec2_hborel`

Manuscript (§2, `sec:main-assumptions`): `ν` σ-finite on a countably generated `(E, ℰ)`, "so that
`L²(ν; ℝʲ)` is separable for every `j ≥ 1`" (`A:sec2:separable-L2nu`); the infinite-activity
regime, "in which `N` has infinitely many atoms on every nondegenerate time interval"
(`A:sec2:infinite-activity-atoms`); the compensation formula (2.1) for predictable `ψ ≥ 0`, in
`[0, ∞]` (`A:eq:compid`); the zero mean (2.2) of the compensated integral whenever
`𝔼 ∫_0^T ∫_E |ψ| ν(de) ds < ∞` (`A:eq:zeromean`); the predictable representation property of the
filtration of `W` and `N`, passed to the independent initial enlargement by `ℱ₀`: every
square-integrable `(ℱ_t)`-martingale is `M_0 + ∫ Z dW + ∫∫ U dÑ` for every `t ∈ [0, T]`, with
`M_0` `ℱ₀`-measurable and `(Z, U)` predictable square integrable, unique up to null sets
(`A:sec2:prp`); and the paragraph after (2.3): joint pointwise measurability of
`(t, θ, e, μ) ↦ h(t, θ, e, μ)` gives (2.3), "by Tonelli" and the Pettis theorem
(`A:sec2:hborel-derivation`).

Propositions:

* `sec2_separable` — for `ν` σ-finite on a countably generated space and `j ≥ 1`,
  `L²(ν; ℝʲ)` is separable.
* `sec2_infinite_activity` — for a Lévy driver with `ν(E) = ∞`, almost surely
  `N((s, t] × E) = ∞` for all `0 ≤ s < t`.
* `eq_compid` — over the filtration of §2 (`enlJoint`, `ℱ₀ = 𝒢₀` independent of the driver), for
  `ψ : Ω × ℝ × E → [0, ∞]` measurable for the marked predictable σ-algebra and every `T`,
  `𝔼 ∫_{(0, T] × E} ψ dN = 𝔼 ∫_{(0, T]} ∫_E ψ ν(de) ds`.
* `eq_zeromean` — in the same setting, for real `ψ` measurable for the marked predictable
  σ-algebra with `𝔼 ∫_{(0, T]} ∫_E |ψ| ν(de) ds < ∞`,
  `𝔼 (∫_{(0, T] × E} ψ dN − ∫_{(0, T]} ∫_E ψ ν(de) ds) = 0`.
* `sec2_prp` — for `d ≥ 1`, `T > 0` and a real martingale `M` of the filtration of §2 with
  `M_t ∈ L²` for every `t`: some pair `(Z, U)` represents `M` on `[0, T]` (`RepresentsMart`:
  predictable, finite energy, vanishing off `[0, T]`, and `M_t = M_0 + ∫_0^t Z dW + ∫_0^t ∫ U dÑ`
  almost surely for every `t ∈ [0, T]`, with the stochastic integrals of the solution notion); and
  any two representing pairs have differences of zero energy.
* `sec2_hborel` — for coefficients `C` and `H : ([0, T] × H × P₂(H)) × E → ℝⁿ` measurable for the
  Borel σ-algebra of `[0, T] × H × P₂(H)` (with `W₂` of the Hilbert norm) times `ℰ`, whose
  `e`-sections represent `C.h` in `L²(ν)`, the map `(t, θ, μ) ↦ h(t, θ, ·, μ)` is Borel
  measurable into `L²(ν; ℝⁿ)`.

Readings:

* "Infinitely many atoms" is read as `N((s, t] × E) = ∞`, the count of the integer-valued random
  measure on the interval; the library's Poisson random measure is a random measure with Poisson
  counts, without a representation as a sum of Dirac masses, so the atoms themselves are not
  formalised. The time intervals are those of `[0, ∞)`, on which `N` lives. The statement holds
  simultaneously for all intervals, almost surely.
* "Predictable `ψ`" in (2.1)–(2.2) is measurability for `markedPredictableSigma`, the σ-algebra
  `𝒫 ⊗ ℰ` generated by `F × (r, q] × B` with `F ∈ ℱ_r` (reviewed in `definitions.md`). The
  integral against `N` is over `(0, T] × E`; the integral in time over `(0, T]` (Lebesgue measure
  does not see the endpoint).
* In (2.2) the compensated integral of an integrand with `𝔼 ∫∫ |ψ| ν ds < ∞` is read pathwise as
  `∫ ψ dN − ∫∫ ψ ν ds`; by (2.1) both terms are finite almost surely. The `L²` compensated
  integral of the solution notion agrees with it when both exist; that agreement is not part of
  the claim.
* The predictable representation property is stated for real-valued martingales; a vector
  martingale is represented coordinatewise. "For every `t ∈ [0, T]`" is read as almost surely for
  each `t`; "unique up to null sets" as the energies of the differences of the integrands being
  zero, i.e. equality `dt ⊗ dP`-almost everywhere (resp. `dt ⊗ dP ⊗ ν`), among pairs representing
  `M` on `[0, T]`. `M_0` is `ℱ₀`-measurable because a martingale is adapted. The standing
  `d ≥ 1` and `T > 0` of the paper are hypotheses.
* In the paragraph after (2.3), "joint pointwise measurability" is measurability for
  `borel([0, T] × H × P₂(H)) ⊗ ℰ`; the proof goes through the distances
  `x ↦ ‖h(x) − y‖_{L²(ν)}`, measurable by Tonelli, and the separability of `L²(ν)`, in place of
  the paper's weak measurability and the Pettis theorem.

Witnesses: `sec2_infinite_activity_hypotheses` (Lebesgue measure on `ℝ` has infinite mass and
carries a Lévy driver). The following witnesses replace, for (2.1), (2.2), the representation
property and the paragraph after (2.3), the earlier ones
(`sec2_setting_hypotheses` with the zero martingale and `ψ = 0`, `sec2_hborel_hypotheses` with
`h = 0`), which exercised only zero conclusions and remain theorems; each is over a
Lévy driver with `d = 1`, `ν = δ₀` on `ℝ`, `𝒢₀ = ⊥`:

* `sec2_compensation_nonzero_hypotheses` (for `eq_compid` and `eq_zeromean`): the integrand
  `ψ_s(e) = 1_{(0, 1]}(s)`, as a real function and through `ofReal` as an `[0, ∞]`-valued one, is
  measurable for the marked predictable σ-algebra of the enlarged filtration; with `T = 1`,
  `𝔼 ∫_0^1 ∫ |ψ| dν ds = 1 < ∞` (the hypothesis of (2.2)), and both sides of (2.1) equal `1`
  (the right side computed, the left side `𝔼 N((0, 1] × ℝ)` from (2.1) itself). It does not
  state that the compensated integral of (2.2) is a nonzero random variable.
* `sec2_prp_nonzero_hypotheses` (for `sec2_prp`): `M_t = 𝔼[J | ℱ_t]` with `J = W_1 + Ñ((0, 1] × ℝ)`,
  the joint integral of `Z = U = 1_{(0, 1]}`, is a martingale of the enlarged filtration with
  `M_t ∈ L²` for every `t` (the hypotheses of the proposition, with `d = 1`, `T = 1`); `(Z, U)`
  represents `M` on `[0, 1]` (`RepresentsMart`), both energies equal `1`, and, by `sec2_prp`
  itself, every pair representing `M` agrees with `(Z, U)` up to null sets. With `𝒢₀ = ⊥` the
  initial enlargement is trivial at this instance; the ticket's variant with an independent
  Rademacher initial variable is not formalised.
* `sec2_hborel_nonzero_hypotheses` (for `sec2_hborel`): at `n = m = d = 1`, `T = 1`, Example 5.1(i)
  with `β₁ = 1`, `β₂ = 0`, `σ_c = h_c = 0` has `h(t, θ, μ) = −u`; the function
  `H((t, θ, μ), e) = −⟨e₁, u⟩_{L²(δ₀)} e₁`, with `e₁` the constant unit vector of `L²(δ₀; ℝ¹)`,
  is continuous in `(t, θ, μ)` and constant in `e`, hence measurable for
  `borel([0, 1] × H × P₂(H)) ⊗ ℰ`; it represents `h` `ν`-almost everywhere (through the inner
  product with `e₁`, not a point evaluation of the class `u`), and it is not the zero function.

Verdict: faithful, with the readings listed (in particular "atoms" as the count of `N`).

<!-- spec-review: Dissertation.PaperSpec.A.sec2_separable ed839d34f480cba1673cfd9d331f5aa6 by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.sec2_infinite_activity ed839d34f480cba13a9f48f6bc72d40f by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.eq_compid ed839d34f480cba1551f4f42ffdf2fa8 by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.eq_zeromean ed839d34f480cba1ca027a9d4d1614c9 by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.sec2_prp ed839d34f480cba1577f0ed2476fcdb5 by=claude-author -->
<!-- spec-review: Dissertation.PaperSpec.A.sec2_hborel ed839d34f480cba1c7bf6ee7f1e38851 by=claude-author -->

