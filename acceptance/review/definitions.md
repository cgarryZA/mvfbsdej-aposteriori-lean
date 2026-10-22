# Reviews of the definitions the statements depend on

Every declaration of `APosteriori` or `LevyStochCalc` in the definition closure of a statement of
`APosteriori.PaperSpec` is read here against the mathematics it stands for. The marker records
the hash reviewed (type and value, proofs erased); a change reopens the entry. Mathlib and the
pinned upstream libraries are taken as foundations. The hash of a structure covers its type only,
so structures with the same parameters share it (`HForwardData`, `HBackwardData`, `HFwdPert` and
`HPerturbation`, for instance); their fields are pinned by the hashes of the constructor and the
projections, reviewed with the structure.

## Laws and the 2-Wasserstein distance (`APosteriori/Law/`)

* `IsCoupling μ ν γ`: `γ` is a measure on `E × E` with marginals `μ` and `ν` (`γ.fst = μ`,
  `γ.snd = ν`). The definition of a coupling (Villani, *Optimal transport*, Def. 1.1).
  <!-- def-review: MVFBSDEJ.Law.IsCoupling b0bdef6c32a05af44418b437fabafbee by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.IsCoupling--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: MVFBSDEJ.Law.IsCoupling b0bdef6c32a05af44418b437fabafbee by=claude-auditor -->
* `transportCostSq γ = ∫⁻ ‖x − y‖² dγ` in `[0, ∞]`: the quadratic transport cost.
  <!-- def-review: MVFBSDEJ.Law.transportCostSq 26527e1b01e0a835bf6cd2c0e3b72557 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.transportCostSq--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: MVFBSDEJ.Law.transportCostSq 26527e1b01e0a835bf6cd2c0e3b72557 by=claude-auditor -->
* `w2sq μ ν = inf over couplings γ of transportCostSq γ`: the squared 2-Wasserstein distance
  (Villani, Def. 6.1, `p = 2`), in `[0, ∞]`.
  <!-- def-review: MVFBSDEJ.Law.w2sq 6e694fea4529496c5ca60966807eca4e by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.w2sq--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: MVFBSDEJ.Law.w2sq 6e694fea4529496c5ca60966807eca4e by=claude-auditor -->
* `w2 μ ν = √(w2sq μ ν).toReal`: the distance as a real number. An infinite squared distance is
  sent to `0`; on laws of finite second moment the squared distance is finite
  (`w2sq_ne_top`), so there `w2` is the 2-Wasserstein distance.
  <!-- def-review: MVFBSDEJ.Law.w2 d92ca7948d3f7f2f2765327d97ac2fa7 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.w2--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: MVFBSDEJ.Law.w2 d92ca7948d3f7f2f2765327d97ac2fa7 by=claude-auditor -->
* `secondMoment μ = ∫⁻ ‖x‖² dμ`: the second moment about the origin, for the norm of the space. On
  `TupleH`, whose norm is the maximum of the channel norms, it is at most the Hilbert-norm second
  moment and at least a quarter of it, so its finiteness, the membership in `P₂(H)`, is the same.
  <!-- def-review: MVFBSDEJ.Law.secondMoment f576c608076b2c8115cf34b105438676 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Law.secondMoment--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: MVFBSDEJ.Law.secondMoment f576c608076b2c8115cf34b105438676 by=claude-auditor -->
* `P2 E`, with constructor `P2.mk` and projection `P2.law`: a probability measure on `E` with
  finite second moment, i.e. an element of `P₂(E)`.
  <!-- def-review: MVFBSDEJ.Law.P2 d98c9fdcb43519180000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Law.P2--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: MVFBSDEJ.Law.P2 d98c9fdcb43519180000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.Law.P2.mk 74b6b76ffa4973e10000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Law.P2.mk--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: MVFBSDEJ.Law.P2.mk 74b6b76ffa4973e10000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.Law.P2.law bb2910c5480414c7e636219b4a85205b by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2.law--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: MVFBSDEJ.Law.P2.law bb2910c5480414c7e636219b4a85205b by=claude-auditor -->
* `P2.dirac a`: the Dirac mass at `a`, an element of `P₂(E)`.
  <!-- def-review: MVFBSDEJ.Law.P2.dirac 55d8a13c1c0971398a19efe41838bdb9 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2.dirac--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: MVFBSDEJ.Law.P2.dirac 55d8a13c1c0971398a19efe41838bdb9 by=claude-auditor -->
* `w2P μ ν = w2 μ.law ν.law`: the 2-Wasserstein distance on `P₂(E)` for the norm of `E`.
  <!-- def-review: MVFBSDEJ.Law.w2P 1bfad47c6a95141e7abc87c84c84d2ff by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.w2P--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: MVFBSDEJ.Law.w2P 1bfad47c6a95141e7abc87c84c84d2ff by=claude-auditor -->
* `lawP2 P Θ`: the law `P ∘ Θ⁻¹` of `Θ` when `Θ ∈ L²(P)`, and `δ₀` otherwise. The manuscripts
  take laws of square-integrable variables only; the value off `L²` is a convention, and a
  statement quantifying over `L²` variables never reaches it.
  <!-- def-review: MVFBSDEJ.Law.lawP2 ed84cd1114f294f90f45b5f95750d4cf by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Law.lawP2--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: MVFBSDEJ.Law.lawP2 ed84cd1114f294f90f45b5f95750d4cf by=claude-auditor -->

Verdict: faithful with representation choices (`w2` of an infinite squared distance read as `0`,
the value `δ₀` of `lawP2` off `L²`).

## The tuple space (`APosteriori/WellPosedness/`)

* `Tuple HX HY HZY HUY = HX × HY × HZY × HUY`, the product of the four channels, with the
  maximum of the channel norms (Mathlib's product norm).
  <!-- def-review: MVFBSDEJ.WellPosedness.Tuple efc2de5eec83280ededc740a2b5da27e by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Tuple--claude-auditor--2026-10-19T03_42_25Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.Tuple efc2de5eec83280ededc740a2b5da27e by=claude-auditor -->
* `TupleH ν n m d`: the channels `ℝⁿ`, `ℝᵐ`, `ℝ^{m×d}` and `L²(ν; ℝᵐ)`, as
  `EuclideanSpace ℝ (Fin n)`, `EuclideanSpace ℝ (Fin m)`, `EuclideanSpace ℝ (Fin m × Fin d)`
  (whose norm is the Frobenius norm) and `Lp (EuclideanSpace ℝ (Fin m)) 2 ν`: the set `H` of §2.3
  (body.tex:169–170) and of the well-posedness paper's §2. Choice: the product carries the maximum
  of the channel norms (`Tuple`), not the Hilbert norm; `‖θ‖_max ≤ ‖θ‖_H ≤ 2 ‖θ‖_max` on four
  channels, so the two give the same topology, Borel sets and `L²` classes, and `w2P` on
  `P₂(TupleH)` is within a factor `2` of the paper's `W₂`. The statements with an exact constant
  use `w2H`, the distance for the Hilbert norm (`TupleL2`, `toL2` below).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleH fd49e3c7112f415532925681da98a93f by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.TupleH--claude-auditor--2026-10-19T03_42_25Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleH fd49e3c7112f415532925681da98a93f by=claude-auditor -->
* `lpMeasurableSpace`: the Borel σ-algebra on `L²(ν; F)`.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.lpMeasurableSpace fee4e2519c9a83360a35b3d1a9e70db3 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.lpMeasurableSpace--claude-auditor--2026-10-19T03_42_25Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.lpMeasurableSpace fee4e2519c9a83360a35b3d1a9e70db3 by=claude-auditor -->
* `TupleL2 HX HY HZY HUY`: the same four channels combined as nested `ℓ²` products
  (`WithLp 2`), so that `‖θ‖² = ‖x‖² + ‖y‖² + ‖z‖² + ‖u‖²`: `H` with its Hilbert norm.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleL2 5c620c846d4820ad66b1a5b8e7220ca2 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.TupleL2--claude-auditor--2026-10-19T03_45_01Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleL2 5c620c846d4820ad66b1a5b8e7220ca2 by=claude-auditor -->
* `toL2 θ`: the identity of the underlying set, from the product with the maximum norm to the
  product with the Hilbert norm.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.toL2 2a224662a8cd24601f2ae23bd1407b29 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.toL2--claude-auditor--2026-10-19T03_45_01Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.toL2 2a224662a8cd24601f2ae23bd1407b29 by=claude-auditor -->
* `w2H μ μ' = w2 (μ.law.map toL2) (μ'.law.map toL2)`: the 2-Wasserstein distance on `P₂(H)`
  for the Hilbert norm of `H`, the distance of the manuscript's §2.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.w2H d31384069425cfac28b44407592bfdb6 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.w2H--claude-auditor--2026-10-19T03_45_01Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.w2H d31384069425cfac28b44407592bfdb6 by=claude-auditor -->

Verdict: faithful with representation choices (the maximum norm on `TupleH`, the Hilbert norm
through `TupleL2` and `w2H`).

## Brownian motion and its filtrations (`LevyStochCalc/Brownian/`)

Manuscript (§2.1, body.tex:130–144): the probability space supports a `d`-dimensional Brownian
motion `W` and a Poisson random measure `N` independent of `W`, and the filtration is the usual
augmentation of the one generated by `W`, `N` and an independent initial σ-algebra `ℱ₀`.

* `Brownian.BrownianMotion P`, with projection `W` and constructor `.mk`: a real process `W_t(ω)`
  indexed by `t ∈ ℝ`, measurable in `ω` for each `t` and jointly measurable in `(t, ω)`, with
  `W_0 = 0` almost surely, `W_t − W_s` of law `𝒩(0, t − s)` for `0 ≤ s < t`, almost surely
  continuous paths, `W_s = 0` almost surely for each `s < 0`, and `σ(W_u : u ≤ s)` independent of
  `W_t − W_s` for `0 ≤ s < t`: a one-dimensional Brownian motion; `W` is the path map. Choices, read
  alike for the structure, its projection and its constructor: the time axis is `ℝ`, with `W` almost
  surely `0` before time `0`, a convention under which the times `u < 0` add to `σ(W_u : u ≤ s)`
  only events of probability `0` or `1`; `W_0 = 0` and the continuity hold almost surely rather than
  for every path; the joint measurability is asked in addition, and a Brownian motion redefined as
  `0` on a measurable null set carrying its discontinuous paths has continuous paths, hence has it.
  Independence of the past from each later increment gives the joint independence of the increments
  by induction.
<!-- def-review: LevyStochCalc.Brownian.BrownianMotion caf7babc7d9b82d50000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Brownian.BrownianMotion--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: LevyStochCalc.Brownian.BrownianMotion caf7babc7d9b82d50000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.BrownianMotion.W 37fa09fc2e9f5aed48543ee8d8bbca0f by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Brownian.BrownianMotion.W--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: LevyStochCalc.Brownian.BrownianMotion.W 37fa09fc2e9f5aed48543ee8d8bbca0f by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.BrownianMotion.mk a9e961694b283fba0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Brownian.BrownianMotion.mk--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Brownian.BrownianMotion.mk a9e961694b283fba0000000000000000 by=claude-auditor -->
* `Brownian.IsBrownianFiltration W ℱ`, with constructor `.mk`: `W_t` is `ℱ_t`-measurable for every
  `t`, and for `s ≥ 0` the σ-algebra `ℱ_s` is independent of `σ(W_t − W_s : t > s)`: `W` is an
  `(ℱ_t)`-Brownian motion, in the usual form in which `ℱ_s` is independent of all the later
  increments at once. The filtration is indexed by `ℝ` and nothing is asked of it before time `0`.
<!-- def-review: LevyStochCalc.Brownian.IsBrownianFiltration 6b9d7c4909eee8db0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Brownian.IsBrownianFiltration--claude-auditor--2026-10-19T03_46_17Z.md`).
<!-- def-review: LevyStochCalc.Brownian.IsBrownianFiltration 6b9d7c4909eee8db0000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.IsBrownianFiltration.mk 72b9d0c6dbc50a990000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Brownian.IsBrownianFiltration.mk--claude-auditor--2026-10-19T03_46_17Z.md`).
<!-- def-review: LevyStochCalc.Brownian.IsBrownianFiltration.mk 72b9d0c6dbc50a990000000000000000 by=claude-auditor -->
* `Brownian.sigmaBrownian W = ⨆_t σ(W_t)`: the σ-algebra generated by the path of `W`, in which the
  independence of `W` and `N` is stated.
<!-- def-review: LevyStochCalc.Brownian.sigmaBrownian badc0e2b10ae37cadc199bed86170e9f by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Brownian.sigmaBrownian--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Brownian.sigmaBrownian badc0e2b10ae37cadc199bed86170e9f by=claude-auditor -->
* `Brownian.Martingale.naturalFiltration W`: `t ↦ σ(W_u : u ≤ t)` (Mathlib's `Filtration.natural`),
  the natural filtration of `W`; the times `u < 0` add only events of probability `0` or `1`.
<!-- def-review: LevyStochCalc.Brownian.Martingale.naturalFiltration 54bfb40f60b0a75070cf2269380f1d3d by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Brownian.Martingale.naturalFiltration--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Martingale.naturalFiltration 54bfb40f60b0a75070cf2269380f1d3d by=claude-auditor -->
* `Brownian.Multidim.MultidimBrownianMotion P d`, with projection `W` and constructor `.mk`: `d`
  one-dimensional Brownian motions `W¹, …, Wᵈ` (the projection `W`, the family of coordinates) on
  one probability space, independent as path-valued random variables (`iIndepFun` for the product
  σ-algebra on `ℝ → ℝ`), with almost surely continuous joint paths: a `d`-dimensional Brownian
  motion, with the choices of `BrownianMotion` in each coordinate.
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion 3b79773f55ea8d890000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion 3b79773f55ea8d890000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.W 1cfeb648b43624357bd81521c555728a by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.W--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.W 1cfeb648b43624357bd81521c555728a by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.mk 2f29b9a2ad355ba10000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.mk--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.mk 2f29b9a2ad355ba10000000000000000 by=claude-auditor -->
* `MultidimBrownianMotion.naturalFiltration W = ⨆_i ℱ^{Wⁱ}`: the join of the natural filtrations of
  the coordinates, which is `t ↦ σ(W_u : u ≤ t)` for the vector process.
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.naturalFiltration 925f72cc1b0a3caef8e2abe005107ea4 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.naturalFiltration--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.naturalFiltration 925f72cc1b0a3caef8e2abe005107ea4 by=claude-auditor -->

Verdict: faithful with representation choices.

## The Poisson random measure and its filtrations (`LevyStochCalc/Poisson/`)

Manuscript (§2.1, body.tex:131–136): `N(dt, de)` is a Poisson random measure on `[0, T] × E`
independent of `W`, with intensity `dt ν(de)` over a σ-finite, countably generated mark space
`(E, ℰ, ν)`, and `Ñ(dt, de) = N(dt, de) − dt ν(de)` is its compensated measure.

* `Poisson.referenceIntensity ν = (Lebesgue on [0, ∞)) ⊗ ν` on `ℝ × E`: the intensity `dt ν(de)` of
  `N`, extended by `0` to negative times; the paper's `[0, T] × E` is a window of it.
<!-- def-review: LevyStochCalc.Poisson.referenceIntensity 22b0e836f3d3268f75c31fc958e5d10d by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.referenceIntensity--claude-auditor--2026-10-19T03_41_37Z.md`).
<!-- def-review: LevyStochCalc.Poisson.referenceIntensity 22b0e836f3d3268f75c31fc958e5d10d by=claude-auditor -->
* `Poisson.poissonMeasureENN μ`: the Poisson law of mean `μ ≥ 0` carried to `[0, ∞]` along
  `ℕ ↪ [0, ∞]`, the law of a count read in `[0, ∞]`.
<!-- def-review: LevyStochCalc.Poisson.poissonMeasureENN 599fddfd2c12e9e4b502f9d73d19721c by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.poissonMeasureENN--claude-auditor--2026-10-19T03_41_37Z.md`).
<!-- def-review: LevyStochCalc.Poisson.poissonMeasureENN 599fddfd2c12e9e4b502f9d73d19721c by=claude-auditor -->
* `Poisson.PoissonRandomMeasure P ν`, with projection `N` and constructor `.mk`: an `ω`-indexed
  family `N(ω, ·)` of measures on `ℝ × E` (the projection `N`) whose counts `N(·, B)` are
  measurable; for `B` of finite intensity `N(·, B)` has the Poisson law with mean the intensity of
  `B` and is almost surely an integer, for `B` of infinite intensity `N(·, B) = ∞` almost surely;
  the counts of a countable disjoint family are independent; and the counts of the regions of
  `(−∞, s] × E` are independent of the count of `(s, t] × A`, `0 ≤ s < t`, `ν(A) < ∞`. This is the
  Poisson random measure of the paper with two choices, under which the structure, its projection
  and its constructor are read alike. The time axis is `ℝ`, and the zero intensity before time `0`
  makes every count there `0` almost surely. `N(ω, ·)` is not asked to be a counting measure for
  every `ω`, only each count to be almost surely an integer; the paper uses `N` through the laws of
  its counts and their independence (the compensated integrals of (1.1), the cell integrals
  `∫ a ΔÑᵢ` of Definition 3.3, the representation property of §2.1), which the fields record, and
  a Poisson random measure with counting-measure values satisfies them, the last field following
  from the independence on disjoint regions.
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure 351b24f2cb8b3f890000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.PoissonRandomMeasure--claude-auditor--2026-10-19T03_42_27Z.md`).
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure 351b24f2cb8b3f890000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure.N d7f846758c36ed7d92e849bb24beb4db by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.PoissonRandomMeasure.N--claude-auditor--2026-10-19T03_42_27Z.md`).
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure.N d7f846758c36ed7d92e849bb24beb4db by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure.mk 9e96bd1e7398d9ca0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.PoissonRandomMeasure.mk--claude-auditor--2026-10-19T03_41_36Z.md`).
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure.mk 9e96bd1e7398d9ca0000000000000000 by=claude-auditor -->
* `PoissonRandomMeasure.compensated N B ω = N(ω, B) − (dt ν)(B)`, both read as reals: `Ñ(B)` for a
  region of finite intensity, whose count is almost surely finite. Otherwise the value follows
  Lean's `toReal` convention (`∞` read as `0`); the integrals use it only on regions `(a, b] × B`
  with `ν(B) < ∞`.
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure.compensated 98b57d8ea9507e8faf4b33861dc8f3a1 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.PoissonRandomMeasure.compensated--claude-auditor--2026-10-19T03_41_36Z.md`).
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure.compensated 98b57d8ea9507e8faf4b33861dc8f3a1 by=claude-auditor -->
* `Poisson.IsPoissonFiltration N ℱ`, with constructor `.mk`: for every `t` the counts `N(·, B)` of
  the measurable `B ⊆ (−∞, t] × E` are `ℱ_t`-measurable, and for `s ≥ 0` the σ-algebra `ℱ_s` is
  independent of the σ-algebra of the counts of the measurable regions of `(s, ∞) × E`: `N` is a
  Poisson random measure for `(ℱ_t)`, adapted and with future independent of the present, in the
  usual form in which `ℱ_s` is independent of all the future counts at once. The structure and its
  constructor are read alike; the filtration is indexed by `ℝ` and nothing is asked of it before
  time `0`.
<!-- def-review: LevyStochCalc.Poisson.IsPoissonFiltration e2b9154a25a8113f0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.IsPoissonFiltration--claude-auditor--2026-10-19T03_46_20Z.md`).
<!-- def-review: LevyStochCalc.Poisson.IsPoissonFiltration e2b9154a25a8113f0000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.IsPoissonFiltration.mk 32b14d502e31e2800000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.IsPoissonFiltration.mk--claude-auditor--2026-10-19T03_46_21Z.md`).
<!-- def-review: LevyStochCalc.Poisson.IsPoissonFiltration.mk 32b14d502e31e2800000000000000000 by=claude-auditor -->
* `Poisson.naturalFiltration N`: `t ↦ σ(N(·, B) : B ⊆ (−∞, t] × E measurable)`, the natural
  filtration of `N`.
<!-- def-review: LevyStochCalc.Poisson.naturalFiltration b85445b099adc2b315a246d0941d25b6 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.naturalFiltration--claude-auditor--2026-10-19T03_41_37Z.md`).
<!-- def-review: LevyStochCalc.Poisson.naturalFiltration b85445b099adc2b315a246d0941d25b6 by=claude-auditor -->

Verdict: faithful with representation choices (`PoissonRandomMeasure` with its projection `N` and
constructor `.mk`, and `IsPoissonFiltration` with its constructor `.mk`, alike).

## The driver and the filtration of the paper

Manuscript (§2.1, body.tex:131–144): `W` and `N` are independent, and "the filtration `(ℱ_t)` is
the usual augmentation of the one generated by `W, N` and an independent initial σ-algebra `ℱ₀`,
which carries any auxiliary randomness a numerical candidate brings".

* `Driver.LevyDriver P d ν`, with projections `N`, `W` and constructor `.mk`: a `d`-dimensional
  Brownian motion `W` and a Poisson random measure `N` with intensity `dt ν(de)` on one probability
  space, with `⨆_i sigmaBrownian Wⁱ = σ(W)` independent of `sigmaPoisson N = σ(N)`: the driving pair
  of the paper, `W` and an independent `N`, with the choices of the two structures. The projections
  are the two drivers.
<!-- def-review: LevyStochCalc.Driver.LevyDriver 62718398086e79200000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Driver.LevyDriver--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Driver.LevyDriver 62718398086e79200000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Driver.LevyDriver.N 5a083be1dafe7d36f9ed1dcbab2d13fc by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Driver.LevyDriver.N--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Driver.LevyDriver.N 5a083be1dafe7d36f9ed1dcbab2d13fc by=claude-auditor -->
<!-- def-review: LevyStochCalc.Driver.LevyDriver.W a4417688f8409d5aea3c41b147d06901 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Driver.LevyDriver.W--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Driver.LevyDriver.W a4417688f8409d5aea3c41b147d06901 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Driver.LevyDriver.mk 8b4f158ed4b608ae0000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Driver.LevyDriver.mk--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Driver.LevyDriver.mk 8b4f158ed4b608ae0000000000000000 by=claude-auditor -->
* `Driver.sigmaPoisson N`: the σ-algebra generated by all the counts `N(·, B)`, `B ⊆ ℝ × E`
  measurable, i.e. by `N`.
<!-- def-review: LevyStochCalc.Driver.sigmaPoisson a2a2909ee119ac9ac46169345dbcc2fe by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Driver.sigmaPoisson--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Driver.sigmaPoisson a2a2909ee119ac9ac46169345dbcc2fe by=claude-auditor -->
* `Driver.LevyDriver.filtration D = (⨆_i ℱ^{Wⁱ}) ⊔ ℱ^N`: `t ↦ σ(W_u, N(·, B) : u ≤ t, B ⊆ (−∞, t] ×
  E)`, the filtration generated by `W` and `N`, before augmentation.
<!-- def-review: LevyStochCalc.Driver.LevyDriver.filtration 1788864ffc8d4806240c2702eece8252 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Driver.LevyDriver.filtration--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Driver.LevyDriver.filtration 1788864ffc8d4806240c2702eece8252 by=claude-auditor -->
* `Probability.aug m m₀ μ`: the `m₀`-measurable sets `A` with `μ(A ∆ B) = 0` for some `B ∈ m`, i.e.
  `m` augmented by the `μ`-null sets. These are the null sets of the ambient σ-algebra `m₀`, not of
  its completion; on a complete probability space, which the usual conditions presuppose, they are
  all the null sets.
<!-- def-review: LevyStochCalc.Probability.aug 14d37d0154cad2a45462fbc0e9dca39d by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Probability.aug--claude-auditor--2026-10-19T03_41_37Z.md`).
<!-- def-review: LevyStochCalc.Probability.aug 14d37d0154cad2a45462fbc0e9dca39d by=claude-auditor -->
* `Brownian.augFiltration ℱ μ`: `t ↦ aug (ℱ (max t 0))`, the filtration frozen at its time-`0` value
  before time `0` and augmented at each time by the null sets.
<!-- def-review: LevyStochCalc.Brownian.augFiltration 62f593ac7205c9672616e31e5936c2fa by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Brownian.augFiltration--claude-auditor--2026-10-19T03_42_26Z.md`).
<!-- def-review: LevyStochCalc.Brownian.augFiltration 62f593ac7205c9672616e31e5936c2fa by=claude-auditor -->
* `WellPosedness.Enlarged.initJoint 𝒢₀ D h𝒢₀`: `t ↦ ℱ^{W,N}_t ⊔ 𝒢₀`, the filtration generated by the
  driver and the initial σ-algebra `𝒢₀`, the paper's `ℱ₀`.
<!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Enlarged.initJoint--claude-auditor--2026-10-19T03_42_24Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-auditor -->
* `WellPosedness.Enlarged.enlJoint 𝒢₀ D h𝒢₀ = augFiltration (initJoint 𝒢₀ D h𝒢₀)₊ P`: the
  right-continuous version of `initJoint`, frozen before time `0` and augmented by the null sets:
  the usual augmentation of `ℱ^{W,N}_t ∨ ℱ₀`, the filtration of the paper. Augmentation commutes
  with the countable decreasing intersections of the right-continuous version
  (`aug_iInf_of_antitone`), so the order of the two steps does not matter. The independence of `𝒢₀`
  from the driver is not part of the definition; the statements assume it as
  `hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P`, the independence of `ℱ₀` from `(W, N)`.
<!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.enlJoint c9ac55281f8264f87e82c4bf9bff8a94 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Enlarged.enlJoint--claude-auditor--2026-10-19T03_42_24Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.enlJoint c9ac55281f8264f87e82c4bf9bff8a94 by=claude-auditor -->

Verdict: faithful with representation choices.

## Measurability classes of processes (`LevyStochCalc/Probability/`)

Manuscript (§2.2–§2.4, body.tex:155–166, 193–204, 223–224): `Z` and `U` are fixed predictable
representatives of their `L²(dt ⊗ dP)` and `L²(dt ⊗ dP ⊗ ν)` classes, the classes `H²_W` and
`H²_N` of `𝒮` consist of predictable processes, the coefficient evaluations along `𝒟_t` are
progressively measurable, and the jump coefficient is predictable as an `L²(ν)`-valued process.

* `Probability.ProgressivelyMeasurable ℱ H`: for every `t`, `(ω, s) ↦ 1_{s ≤ t} H(ω, s)` is strongly
  `ℱ_t ⊗ 𝔅(ℝ)`-measurable: progressive measurability. Choices: time runs over `ℝ`, and the window
  `s ≤ t` includes negative times; the condition splits into the usual one on `[0, t]` and a
  condition on the values before time `0`, which a process extended by `0` there meets and which
  does not involve its values on `[0, T]`. Strong measurability is measurability for the
  finite-dimensional value spaces and adds a separable range for a process with values in `L²(ν)`.
<!-- def-review: LevyStochCalc.Probability.ProgressivelyMeasurable 29ce1b1b7a20e5156d5f9c33b358fa7f by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Probability.ProgressivelyMeasurable--claude-auditor--2026-10-19T03_46_21Z.md`).
<!-- def-review: LevyStochCalc.Probability.ProgressivelyMeasurable 29ce1b1b7a20e5156d5f9c33b358fa7f by=claude-auditor -->
* `Probability.MarkedProgressivelyMeasurable ℱ φ`: for every `t`, `(ω, s, e) ↦ 1_{s ≤ t} φ(ω, s, e)`
  is strongly `ℱ_t ⊗ 𝔅(ℝ) ⊗ ℰ`-measurable: progressive measurability of a mark-indexed process, with
  the same choices. It is weaker than `𝒫 ⊗ ℰ`-measurability: a marked-predictable field is marked
  progressive (`MarkedPredictable.markedProgressivelyMeasurable`), and the library's compensated
  integral of a marked progressive integrand is the isometric extension of the integral of adapted
  step integrands, which for a `𝒫 ⊗ ℰ`-measurable integrand is the paper's.
<!-- def-review: LevyStochCalc.Probability.MarkedProgressivelyMeasurable 3768ee472ea8756ac41aefffc2091b0b by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Probability.MarkedProgressivelyMeasurable--claude-auditor--2026-10-19T03_46_21Z.md`).
<!-- def-review: LevyStochCalc.Probability.MarkedProgressivelyMeasurable 3768ee472ea8756ac41aefffc2091b0b by=claude-auditor -->
* `Probability.predictableSigma ℱ`: the σ-algebra on `ℝ × Ω` generated by `(−∞, 0] × A`, `A ∈ ℱ_0`,
  and `(r, ∞) × A`, `A ∈ ℱ_r`, `r ∈ ℝ`. On `[0, ∞) × Ω` these sets trace the usual generators
  `{0} × A`, `A ∈ ℱ_0`, and `(r, q] × A = ((r, ∞) \ (q, ∞)) × A`, `A ∈ ℱ_r`, so the trace is the
  predictable σ-field `𝒫`; the cell `(−∞, 0] × A` carries the time-`0` sets to negative times, which
  matter only for processes not vanishing there.
<!-- def-review: LevyStochCalc.Probability.predictableSigma 9af29befcf36c1f234d23c2a4611da87 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Probability.predictableSigma--claude-auditor--2026-10-19T03_46_21Z.md`).
<!-- def-review: LevyStochCalc.Probability.predictableSigma 9af29befcf36c1f234d23c2a4611da87 by=claude-auditor -->
* `Probability.Predictable ℱ H`: `(s, ω) ↦ H(ω, s)` is strongly measurable for `predictableSigma ℱ`:
  predictability, with the choices above.
<!-- def-review: LevyStochCalc.Probability.Predictable 15a7903d5fe90c1df6412e0a501eaa5b by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Probability.Predictable--claude-auditor--2026-10-19T03_46_21Z.md`).
<!-- def-review: LevyStochCalc.Probability.Predictable 15a7903d5fe90c1df6412e0a501eaa5b by=claude-auditor -->
* `Probability.markedPredictableRect ℱ ν`: the rectangles `F × (r, q] × B` with `r ≥ 0`, `F ∈ ℱ_r`
  and `B` measurable of finite `ν`-measure, the predictable rectangles of the time–mark space.
<!-- def-review: LevyStochCalc.Probability.markedPredictableRect 87996b432b2b8cfe106f0f7a940c10d8 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Probability.markedPredictableRect--claude-auditor--2026-10-19T03_46_21Z.md`).
<!-- def-review: LevyStochCalc.Probability.markedPredictableRect 87996b432b2b8cfe106f0f7a940c10d8 by=claude-auditor -->
* `Probability.markedPredictableSigma ℱ ν`: the σ-algebra on `Ω × ℝ × E` generated by these
  rectangles. For σ-finite `ν` the mark sets of finite measure generate `ℰ`, so on positive times
  this is `𝒫 ⊗ ℰ`. The generating rectangles start at `r ≥ 0` and there are no time-`0` sets, so
  every set of the σ-algebra contains or misses all of `Ω × (−∞, 0] × E`; unlike `predictableSigma`,
  which has the time-`0` sets.
<!-- def-review: LevyStochCalc.Probability.markedPredictableSigma 802b939730e12ea992958da67e6f2150 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Probability.markedPredictableSigma--claude-auditor--2026-10-19T03_46_21Z.md`).
<!-- def-review: LevyStochCalc.Probability.markedPredictableSigma 802b939730e12ea992958da67e6f2150 by=claude-auditor -->
* `Probability.MarkedPredictable ℱ ν ψ`: `(ω, s, e) ↦ ψ(ω, s, e)` is measurable for
  `markedPredictableSigma ℱ ν`: the predictability of a mark-indexed integrand read jointly in
  `(ω, s, e)`, i.e. `𝒫 ⊗ ℰ`-measurability. By the remark above, a real marked-predictable field is
  constant for `t ≤ 0`; with the vanishing off `[0, T]` that the statements ask, `U_0 = 0`, at the
  `dt`-null time `0`, which no integral sees.
<!-- def-review: LevyStochCalc.Probability.MarkedPredictable 35cc10827f7a7db887e9099b1605e255 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Probability.MarkedPredictable--claude-auditor--2026-10-19T03_46_21Z.md`).
<!-- def-review: LevyStochCalc.Probability.MarkedPredictable 35cc10827f7a7db887e9099b1605e255 by=claude-auditor -->

Verdict: faithful with representation choices (`markedPredictableSigma` without time-`0` sets).

## The Brownian Itô integral (`LevyStochCalc/Brownian/Ito*`)

Manuscript ((1.1), §2.3): `∫_0^t Z_s dW_s` is the `L²` Itô integral of a predictable `Z` with
`𝔼 ∫_0^T |Z_s|²_F ds < ∞`, the class `H²_W` of `𝒮`.

* `Brownian.Ito.energy P T H = 𝔼 ∫_{[0, T]} |H(ω, s)|² ds`, an iterated lower integral in `[0, ∞]`:
  the squared norm of `H` in `L²(Ω × [0, T], dP ⊗ dt)`, defined for every `H` with no measurability
  presupposed, `∞` when infinite.
<!-- def-review: LevyStochCalc.Brownian.Ito.energy d863e7f664002259c7c4c422b7f327c7 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Brownian.Ito.energy--claude-auditor--2026-10-19T03_46_18Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Ito.energy d863e7f664002259c7c4c422b7f327c7 by=claude-auditor -->
* `Brownian.Ito.SimplePredictable Ω T`, with projections `N`, `partition`, `ξ` and constructor
  `.mk`: a partition `0 = t_0 < ⋯ < t_N ≤ T` (`partition`, with `N` pieces) and coefficients
  `ξ_0, …, ξ_{N−1}` (`ξ`), each bounded and measurable, standing for `∑_i ξ_i 1_{(t_i, t_{i+1}]}`.
  The structure and its constructor are broader than the paper's simple predictable integrands: they
  carry no filtration, and the coefficients are only bounded and measurable. The paper's notion is
  the structure together with adaptedness at the left end, `ξ_i` `ℱ_{t_i}`-measurable, which
  `masterApprox` imposes at every use (`masterApprox_adapt`). The projections read the number of
  pieces, the partition and the coefficients, as printed.
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable 095844f503e4a7e50000000000000000 by=claude-author -->
Review by claude-auditor: broader (report `reports/LevyStochCalc.Brownian.Ito.SimplePredictable--claude-auditor--2026-10-19T03_46_17Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable 095844f503e4a7e50000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.N 12c9ba642316c53035aaa7419ff6e7e7 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Brownian.Ito.SimplePredictable.N--claude-auditor--2026-10-19T03_46_18Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.N 12c9ba642316c53035aaa7419ff6e7e7 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.partition 8d3a8228f2eaa5da0cf79dfff5cea25d by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Brownian.Ito.SimplePredictable.partition--claude-auditor--2026-10-19T03_46_18Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.partition 8d3a8228f2eaa5da0cf79dfff5cea25d by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.ξ a05453682c8999447dd6f53efb617007 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Brownian.Ito.SimplePredictable.ξ--claude-auditor--2026-10-19T03_46_18Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.ξ a05453682c8999447dd6f53efb617007 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.mk 25ac9f29c6c3f9220000000000000000 by=claude-author -->
Review by claude-auditor: broader (report `reports/LevyStochCalc.Brownian.Ito.SimplePredictable.mk--claude-auditor--2026-10-19T03_46_18Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.mk 25ac9f29c6c3f9220000000000000000 by=claude-auditor -->
* `SimplePredictable.eval H t ω = ∑_i ξ_i(ω) 1_{(t_i, t_{i+1}]}(t)`: the integrand as a process.
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.eval 3d79b84163943973343eb497386c5538 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Brownian.Ito.SimplePredictable.eval--claude-auditor--2026-10-19T03_46_18Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.eval 3d79b84163943973343eb497386c5538 by=claude-auditor -->
* `Brownian.Ito.simpleIntegral W H t ω = ∑_i ξ_i(ω) (W_{t_{i+1} ∧ t} − W_{t_i ∧ t})`: the elementary
  integral `∫_0^t H dW`.
<!-- def-review: LevyStochCalc.Brownian.Ito.simpleIntegral 1a897ae182e91c2d9e8ab5364d5848bb by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Brownian.Ito.simpleIntegral--claude-auditor--2026-10-19T03_46_18Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Ito.simpleIntegral 1a897ae182e91c2d9e8ab5364d5848bb by=claude-auditor -->
* `Brownian.Ito.masterApprox ℱ H … n`: for `H` jointly measurable, progressive and of finite energy
  on every horizon, a chosen simple integrand on `[0, n + 1]` whose coefficients are
  `ℱ_{t_i}`-measurable (`masterApprox_adapt`) and whose energy distance to `H` on `[0, n + 1]` is
  below `1/(n + 1)` (`masterApprox_within`), from the density of the adapted simple integrands: the
  approximating sequence of the construction. The choice does not affect the limit, which the
  isometry determines.
<!-- def-review: LevyStochCalc.Brownian.Ito.masterApprox 8590dd88f726df792bc395a002d2695e by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Brownian.Ito.masterApprox--claude-auditor--2026-10-19T03_46_18Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Ito.masterApprox 8590dd88f726df792bc395a002d2695e by=claude-auditor -->
* `Brownian.Ito.masterLp … t n`: the class in `L²(P)` of `simpleIntegral W (masterApprox n) t` for
  `0 ≤ t ≤ n + 1`, and `0` otherwise.
<!-- def-review: LevyStochCalc.Brownian.Ito.masterLp ed9f750f32d4e782710be84c23dfa758 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Brownian.Ito.masterLp--claude-auditor--2026-10-19T03_46_18Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Ito.masterLp ed9f750f32d4e782710be84c23dfa758 by=claude-auditor -->
* `Brownian.Ito.stochasticIntegralBrownianLp … t`: the limit in `L²(P)` (`limUnder`) of
  `masterLp … t n` as `n → ∞`. The sequence is Cauchy at every `t ≥ 0` and `0` for `t < 0`, so
  `limUnder` never takes its junk value: this is the `L²` Itô integral `∫_0^t H dW` as an element of
  `L²(P)`, `0` before time `0`.
<!-- def-review: LevyStochCalc.Brownian.Ito.stochasticIntegralBrownianLp 06fc0ca46cd58663ccf8a97ed9638128 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Brownian.Ito.stochasticIntegralBrownianLp--claude-auditor--2026-10-19T03_46_18Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Ito.stochasticIntegralBrownianLp 06fc0ca46cd58663ccf8a97ed9638128 by=claude-auditor -->
* `Brownian.Ito.stochasticIntegralBrownian … t`: an `ℱ_t`-measurable function in that class
  (`AEStronglyMeasurable.mk`), chosen at each time separately: a version of `∫_0^t H dW` at each
  `t`, with no path regularity; the solution notion reads the Brownian integrals through a càdlàg
  version (the fields `fwd`, `bwd` of `PaperWeakSolution`).
<!-- def-review: LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian 2c173e4f8affd8d994743b6229ec7957 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian--claude-auditor--2026-10-19T03_46_18Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian 2c173e4f8affd8d994743b6229ec7957 by=claude-auditor -->
* `Brownian.Ito.stochasticIntegral W ℱ hℱ H … T = stochasticIntegralBrownian … T`: the Itô integral
  `∫_0^T H dW` against a one-dimensional `(ℱ_t)`-Brownian motion, for `H` jointly measurable,
  progressive and of finite energy on every horizon. The integrands are progressive rather than
  predictable, the class of the `L²` integral of Karatzas–Shreve §3.2; for a predictable `H` it is
  the paper's integral. The integrands of the statements vanish off `[0, T]`, which gives the finite
  energy on every horizon.
<!-- def-review: LevyStochCalc.Brownian.Ito.stochasticIntegral 2c173e4f8affd8d9fb9c03a2213aee2d by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Brownian.Ito.stochasticIntegral--claude-auditor--2026-10-19T03_46_18Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Ito.stochasticIntegral 2c173e4f8affd8d9fb9c03a2213aee2d by=claude-auditor -->
* `MultidimBrownianMotion.stochasticIntegral W ℱ hℱ Z … T = ∑_j ∫_0^T Z^j dW^j`: the integral of a
  vector integrand against the `d`-dimensional `W`, coordinate by coordinate, one row of `∫ Z dW`
  for `Z ∈ ℝ^{m×d}`.
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral 7a8c23649dc43d3d0eb5bb888b122b88 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral--claude-auditor--2026-10-19T03_46_18Z.md`).
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral 7a8c23649dc43d3d0eb5bb888b122b88 by=claude-auditor -->

Verdict: faithful with representation choices; `SimplePredictable` (with its constructor `.mk`)
broader, the paper's simple predictable integrands being its instances with every `ξ_i`
`ℱ_{t_i}`-measurable, the form in which it is used (`masterApprox_adapt`).

## The compensated Poisson integral (`LevyStochCalc/Poisson/Compensated*`, `MarkStep*`)

Manuscript ((1.1), §2.1–§2.3): `∫_0^t ∫_E U_s(e) Ñ(ds, de)` is the compensated Poisson integral of
a predictable `U` with `𝔼 ∫_0^T ‖U_s‖²_{L²(ν)} ds < ∞`, the class `H²_N` of `𝒮`, and the jump
coefficient enters through its representative `h(t, θ, μ)(e) = h(t, θ, e, μ)` (body.tex:182–188).

* `Poisson.Compensated.markedEnergy P ν T φ = 𝔼 ∫_{[0, T]} ∫_E |φ(ω, s, e)|² ν(de) ds`, an iterated
  lower integral in `[0, ∞]`: the squared norm of `φ` in `L²(dP ⊗ dt ⊗ ν)` on `[0, T]`, with no
  measurability presupposed.
<!-- def-review: LevyStochCalc.Poisson.Compensated.markedEnergy 2cb843d4d0d59f2db65e60392e647c8a by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.markedEnergy--claude-auditor--2026-10-19T03_46_20Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.markedEnergy 2cb843d4d0d59f2db65e60392e647c8a by=claude-auditor -->
* `Poisson.Compensated.TimeGrid`, with projections `N₀`, `p` and constructor `.mk`: a grid
  `0 = p_0 < p_1 < ⋯ < p_{N₀}`, the values of `p` beyond `N₀` unused.
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid f743d5d40f14218f0000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.TimeGrid--claude-auditor--2026-10-19T03_46_19Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid f743d5d40f14218f0000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.N₀ 96a3829b277b5ce438918b7312dbff61 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.TimeGrid.N₀--claude-auditor--2026-10-19T03_46_19Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.N₀ 96a3829b277b5ce438918b7312dbff61 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.p 57d3a20338cbc4687e319ddece66a22f by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.TimeGrid.p--claude-auditor--2026-10-19T03_46_19Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.p 57d3a20338cbc4687e319ddece66a22f by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.mk 33f8672dd33944890000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.TimeGrid.mk--claude-auditor--2026-10-19T03_46_19Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.mk 33f8672dd33944890000000000000000 by=claude-auditor -->
* `TimeGrid.dyadic T hT n`: the grid `p_i = i T / 2ⁿ`, `i ≤ 2ⁿ`, of `[0, T]`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.dyadic 95a28fb6db0dc434182c96d67c581601 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.TimeGrid.dyadic--claude-auditor--2026-10-19T03_46_19Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.dyadic 95a28fb6db0dc434182c96d67c581601 by=claude-auditor -->
* `Poisson.Compensated.MarkStep Ω E ν g`, with projections `K`, `B`, `ξ` and constructor `.mk`: mark
  sets `B_1, …, B_K` of finite `ν`-measure and coefficients `ξ_{ik}`, bounded and measurable,
  standing for `∑_i 1_{(p_i, p_{i+1}]}(s) ∑_k ξ_{ik}(ω) 1_{B_k}(e)` on the grid `g`. As for
  `SimplePredictable`, the structure and its constructor are broader than the paper's simple
  predictable integrands: they carry no filtration, and the coefficients are only bounded and
  measurable. The paper's notion is the structure together with adaptedness at the left end of each
  piece, `MarkStep.Adapted`, which every approximant of the construction carries (`master_adapted`).
  The projections read the number of mark sets, the mark sets and the coefficients, as printed.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep a1ee2ea0e1457b990000000000000000 by=claude-author -->
Review by claude-auditor: broader (report `reports/LevyStochCalc.Poisson.Compensated.MarkStep--claude-auditor--2026-10-19T03_46_19Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep a1ee2ea0e1457b990000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.K 69b93339d92d0211761d8983c191e8a4 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.MarkStep.K--claude-auditor--2026-10-19T03_46_19Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.K 69b93339d92d0211761d8983c191e8a4 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.B cd1a4d6799bbdd79ee01c9f6b801a7a2 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.MarkStep.B--claude-auditor--2026-10-19T03_46_19Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.B cd1a4d6799bbdd79ee01c9f6b801a7a2 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.ξ 0be3e10909ab07b6258c2d3d03a8b983 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.MarkStep.ξ--claude-auditor--2026-10-19T03_46_19Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.ξ 0be3e10909ab07b6258c2d3d03a8b983 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.mk 3c5a9069f74059b30000000000000000 by=claude-author -->
Review by claude-auditor: broader (report `reports/LevyStochCalc.Poisson.Compensated.MarkStep.mk--claude-auditor--2026-10-19T03_46_19Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.mk 3c5a9069f74059b30000000000000000 by=claude-auditor -->
* `MarkStep.Adapted ℱ G`: `ξ_{ik}` strongly `ℱ_{p_i}`-measurable for every piece `i < N₀` and mark
  set `k`: adaptedness at the left end of each piece.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.Adapted ecd786abe075b89b145b9c7361973099 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.MarkStep.Adapted--claude-auditor--2026-10-19T03_46_19Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.Adapted ecd786abe075b89b145b9c7361973099 by=claude-auditor -->
* `MarkStep.eval G s e ω = ∑_i 1_{(p_i, p_{i+1}]}(s) ∑_k ξ_{ik}(ω) 1_{B_k}(e)`: the integrand as a
  field.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.eval 29db58ad6d1eaba10f37be13a59482ea by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.MarkStep.eval--claude-auditor--2026-10-19T03_46_19Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.eval 29db58ad6d1eaba10f37be13a59482ea by=claude-auditor -->
* `MarkStep.integral N G t ω = ∑_i ∑_k ξ_{ik}(ω) Ñ((p_i ∧ t, p_{i+1} ∧ t] × B_k)(ω)`: the elementary
  compensated integral up to `t`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.integral 3186dcea8bb974d243fe79cd74ac17f2 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.MarkStep.integral--claude-auditor--2026-10-19T03_46_19Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.integral 3186dcea8bb974d243fe79cd74ac17f2 by=claude-auditor -->
* `Poisson.Compensated.stageHorizon n = 2ⁿ`: the horizon of stage `n`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageHorizon c8740e4d49db17c3a53710c3133d9af0 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.stageHorizon--claude-auditor--2026-10-19T03_46_20Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageHorizon c8740e4d49db17c3a53710c3133d9af0 by=claude-auditor -->
* `Poisson.Compensated.stageErr φ P n G = 𝔼 ∫_{[0, 2ⁿ]} ∫_E |φ − G.eval|² dν ds`: the energy
  distance of a step integrand to `φ` on the horizon of stage `n`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageErr b9fbd75c3a71823527cf969f16cf7a60 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.stageErr--claude-auditor--2026-10-19T03_46_20Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageErr b9fbd75c3a71823527cf969f16cf7a60 by=claude-auditor -->
* `Poisson.Compensated.master N ℱ φ … n`: a chosen pair of a dyadic level `ℓ_n` and an adapted step
  integrand on the dyadic grid of level `ℓ_n` of `[0, 2ⁿ]`, within `1/(n + 1)` of `φ` in energy
  (`master_adapted`, `master_err`), the levels increasing (`master_level_succ`); `master._f` and
  `master.match_1` are the auxiliary declarations Lean generates for this recursion on `n`, with no
  content of their own. The choice does not affect the limit.
<!-- def-review: LevyStochCalc.Poisson.Compensated.master fe975a59e5bdb39048afe361b1d43cfe by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.master--claude-auditor--2026-10-19T03_46_20Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.master fe975a59e5bdb39048afe361b1d43cfe by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.master._f 424be9f1c393f5ccd609f8b82c95bb19 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.master._f--claude-auditor--2026-10-19T03_46_20Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.master._f 424be9f1c393f5ccd609f8b82c95bb19 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.master.match_1 39be9c3f3ff3768c322be17b50fb7b55 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.master.match_1--claude-auditor--2026-10-19T03_46_20Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.master.match_1 39be9c3f3ff3768c322be17b50fb7b55 by=claude-auditor -->
* `Poisson.Compensated.stageIntegral … n t = (master n).integral N t`: the integral of the stage-`n`
  approximant up to `t`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageIntegral 684f75cf6cc2aa0c47441d48e213f8c3 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.stageIntegral--claude-auditor--2026-10-19T03_46_20Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageIntegral 684f75cf6cc2aa0c47441d48e213f8c3 by=claude-auditor -->
* `Poisson.Compensated.stageLp … t n`: its class in `L²(P)`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageLp 3b161903923f1566d14a46b6c0b141a8 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.stageLp--claude-auditor--2026-10-19T03_46_20Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageLp 3b161903923f1566d14a46b6c0b141a8 by=claude-auditor -->
* `Poisson.Compensated.processLp … t`: the limit in `L²(P)` (`limUnder`) of `stageLp … t n`, a
  Cauchy sequence at every `t` (`stageLp_cauchySeq`), so never the junk value of `limUnder`:
  `∫_0^t ∫_E φ dÑ` as an element of `L²(P)`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.processLp f8fb86e34b629e10db696374a7fa3068 by=claude-author -->
Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.processLp--claude-auditor--2026-10-19T03_46_20Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.processLp f8fb86e34b629e10db696374a7fa3068 by=claude-auditor -->
* `Poisson.Compensated.process … t`: an `ℱ_t`-measurable function in that class, chosen at each time
  separately.
<!-- def-review: LevyStochCalc.Poisson.Compensated.process 0f01c66ebd3c9ea130e0117d5d2cc43b by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.Compensated.process--claude-auditor--2026-10-19T03_46_20Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.process 0f01c66ebd3c9ea130e0117d5d2cc43b by=claude-auditor -->
* `Poisson.Compensated.stochasticIntegral N ℱ hℱ φ … T`: the value at `T` of a chosen modification
  of `process` that is adapted to `ℱ₊` and has almost surely càdlàg paths
  (`exists_cadlag_modification`): the compensated Poisson integral `∫_0^T ∫_E φ(s, e) Ñ(ds, de)`,
  for `φ` jointly measurable, marked progressive and of finite marked energy on every horizon.
  Choices: the version is càdlàg and adapted to the right-continuous version `ℱ₊`, which is `ℱ` for
  the right-continuous filtrations of the statements (`enlJoint`); the integrand is marked
  progressive rather than `𝒫 ⊗ ℰ`-measurable, and for a `𝒫 ⊗ ℰ`-measurable integrand the integral is
  the paper's.
<!-- def-review: LevyStochCalc.Poisson.Compensated.stochasticIntegral 0f01c66ebd3c9ea16c0e39e9314f702b by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.Compensated.stochasticIntegral--claude-auditor--2026-10-19T03_46_20Z.md`).
<!-- def-review: LevyStochCalc.Poisson.Compensated.stochasticIntegral 0f01c66ebd3c9ea16c0e39e9314f702b by=claude-auditor -->

Verdict: faithful with representation choices; `MarkStep` (with its constructor `.mk`) broader, the
paper's simple predictable integrands being its instances with `MarkStep.Adapted`, the form in which
it is used (`master_adapted`).

## Laws with the Wasserstein topology and the `L²(ν)` representative

Manuscript (§2.3–§2.4, body.tex:168–191, 269): the laws `μ ∈ P₂(H)` of the tuple, `H` the
Hilbert product space, and `ρ ∈ P₂(ℝⁿ)` of the terminal state are the law arguments of the
coefficients, `W₂` is the 2-Wasserstein distance, and the coefficients are jointly Borel functions
of their arguments.

* `Law.P2W E`: the type `P2 E` of the laws of finite second moment, carrying the 2-Wasserstein
  distance `w2P`, its topology and the Borel σ-algebra of that topology; a type synonym, so that
  this σ-algebra and the evaluation σ-algebra of `P2 E` stay apart.
<!-- def-review: MVFBSDEJ.Law.P2W d98c9fdcb435191872f24816c5ace010 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2W--claude-auditor--2026-10-19T03_44_59Z.md`).
<!-- def-review: MVFBSDEJ.Law.P2W d98c9fdcb435191872f24816c5ace010 by=claude-auditor -->
* `Law.P2.toP2W`: the identity map from `P2 E` to `P2W E`.
<!-- def-review: MVFBSDEJ.Law.P2.toP2W 6364ddbc2460c93ce43fdfac1320068b by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2.toP2W--claude-auditor--2026-10-19T03_44_59Z.md`).
<!-- def-review: MVFBSDEJ.Law.P2.toP2W 6364ddbc2460c93ce43fdfac1320068b by=claude-auditor -->
* `Law.P2W.toP2`: the identity map back.
<!-- def-review: MVFBSDEJ.Law.P2W.toP2 aa48515eb706b87c558e415eccf852f1 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2W.toP2--claude-auditor--2026-10-19T03_44_59Z.md`).
<!-- def-review: MVFBSDEJ.Law.P2W.toP2 aa48515eb706b87c558e415eccf852f1 by=claude-auditor -->
* `Law.P2W.instPseudoMetricSpace`: the distance `w2P` on `P2W E`, for `E` complete, Borel and second
  countable: the paper's `(P₂(E), W₂)`. It is recorded as a pseudometric, the separation of `W₂`
  (vanishing only on equal laws) not being used; the topology is the `W₂` topology all the same.
<!-- def-review: MVFBSDEJ.Law.P2W.instPseudoMetricSpace deb697e07b323d68c07f1938ba527f40 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2W.instPseudoMetricSpace--claude-auditor--2026-10-19T03_44_59Z.md`).
<!-- def-review: MVFBSDEJ.Law.P2W.instPseudoMetricSpace deb697e07b323d68c07f1938ba527f40 by=claude-auditor -->
* `Law.P2.mapOfLe μ hφ hc`: the image law `φ_# μ` for `φ` measurable with `‖φ x‖ ≤ c ‖x‖`, an
  element of `P₂(F)`, its second moment being at most `c²` times that of `μ`.
<!-- def-review: MVFBSDEJ.Law.P2.mapOfLe a3027fda85c8a68e15b12b295b9c5b34 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2.mapOfLe--claude-auditor--2026-10-19T03_44_59Z.md`).
<!-- def-review: MVFBSDEJ.Law.P2.mapOfLe a3027fda85c8a68e15b12b295b9c5b34 by=claude-auditor -->
* `System.lawToL2 μ = toL2_# μ`: a law on the tuple space carried to the same set with the Hilbert
  norm (`TupleL2`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.lawToL2 cd26c5371a931d00b9d2620e4a601586 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.lawToL2--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.lawToL2 cd26c5371a931d00b9d2620e4a601586 by=claude-auditor -->
* `System.P2WH HX HY HZY HUY`: the laws of finite second moment on the tuple space, carrying the
  2-Wasserstein distance of the Hilbert norm and the Borel σ-algebra of its topology; a type synonym
  of `P2 (Tuple HX HY HZY HUY)`, kept apart from its evaluation σ-algebra as `P2W` is.
<!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH 8b570604f2bfe77fd02ea1946ed372f6 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.P2WH--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH 8b570604f2bfe77fd02ea1946ed372f6 by=claude-auditor -->
* `System.P2WH.toP2`: the identity map back to `P2 (Tuple HX HY HZY HUY)`.
<!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH.toP2 5dd79877dc9f47e46540cd4157bdedf5 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.P2WH.toP2--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH.toP2 5dd79877dc9f47e46540cd4157bdedf5 by=claude-auditor -->
* `System.P2WH.instPseudoMetricSpace`: the pseudometric induced by `μ ↦ (lawToL2 μ).toP2W`, whose
  distance of `μ, μ'` is `w2 (toL2_# μ) (toL2_# μ')`, that is `w2H μ μ'`: `P₂(H)` with the
  paper's `W₂`.
<!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH.instPseudoMetricSpace e0b05718e48c06230c179aa7e26ebdeb by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.P2WH.instPseudoMetricSpace--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH.instPseudoMetricSpace e0b05718e48c06230c179aa7e26ebdeb by=claude-auditor -->
* `System.TupleP2WH ν n m d`: `P2WH` for the channels `ℝⁿ`, `ℝᵐ`, `ℝ^{m×d}` and `L²(ν; ℝᵐ)`: the
  paper's `(P₂(H), W₂)`.
<!-- def-review: MVFBSDEJ.WellPosedness.System.TupleP2WH 18ca34ab14491b05ceae08abe9f47d1f by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.TupleP2WH--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.TupleP2WH 18ca34ab14491b05ceae08abe9f47d1f by=claude-auditor -->

Verdict: faithful with representation choices.

## The coefficients, the tuple and the coupling matrix (`APosteriori/WellPosedness/System/`)

Manuscript (§2.1–§2.4, body.tex:147–153, 168–191, 207–216, 272–282): `b, σ, h, f` map
`[0, T] × H × P₂(H)` to `ℝⁿ`, `ℝ^{n×d}`, `L²(ν; ℝⁿ)` and `ℝᵐ`, and `g` maps `ℝⁿ × P₂(ℝⁿ)` to `ℝᵐ`;
`Θ_t = (X_t, Y_t, Z_t, U_t)` and `Θ⁻_t = (X_{t−}, Y_{t−}, Z_t, U_t)`; `𝒟_t` is the diagonal of
Definition 2.1; `G ∈ ℝ^{m×n}` acts on the channels, with smallest singular value `s_min(G)` and
`c_G = s_min(G)⁻²` (Assumption 2.4).

* `System.Coeffs ν n m d`, with projections `b`, `σ`, `h`, `f`, `g` and constructor `.mk`: the five
  coefficient functions with the printed signatures, `σ` valued in
  `EuclideanSpace ℝ (Fin n × Fin d)` (whose norm is the Frobenius norm), `h` in `L²(ν; ℝⁿ)`, the law
  argument in `P2 (TupleH ν n m d)`, and `g` a function of a point of `ℝⁿ` and a law of `P₂(ℝⁿ)`.
  Choices: time ranges over `ℝ`, of which only `[0, T]` enters the statements; no measurability is
  part of the structure, the joint Borel measurability of §2.3 being `JointBorel`, assumed where
  the paper assumes it. The projections are the five coefficients and the constructor takes them.
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs fd49e3c7112f41550000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.Coeffs--claude-auditor--2026-10-19T03_42_24Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs fd49e3c7112f41550000000000000000 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.b bc08e9996ff84737d8975b81de3fa439 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.Coeffs.b--claude-auditor--2026-10-19T03_42_24Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.b bc08e9996ff84737d8975b81de3fa439 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.σ 9ce740f2b9edaee531a774987db0342b by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.Coeffs.σ--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.σ 9ce740f2b9edaee531a774987db0342b by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.h 789edd1ca0ce74d33c81453fc8e552a4 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.Coeffs.h--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.h 789edd1ca0ce74d33c81453fc8e552a4 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.f c6dd01bda978de4685de4003d1087973 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.Coeffs.f--claude-auditor--2026-10-19T03_42_24Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.f c6dd01bda978de4685de4003d1087973 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.g e49c4b30976b5706c3a3b861d7256ce0 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.Coeffs.g--claude-auditor--2026-10-19T03_42_24Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.g e49c4b30976b5706c3a3b861d7256ce0 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.mk 04e3837a08a0193e0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.Coeffs.mk--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.mk 04e3837a08a0193e0000000000000000 by=claude-auditor -->
* `System.uLift ν u`: the `L²(ν)` class of a mark-indexed vector `e ↦ u(e) ∈ ℝ^ι` when it is square
  integrable (and almost everywhere strongly measurable), and `0` otherwise, a junk value that a
  tuple of finite marked energy meets only on a `dt ⊗ dP`-null set of `(s, ω)`.
<!-- def-review: MVFBSDEJ.WellPosedness.System.uLift 20342aeccd26489f2122117451a2a160 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.uLift--claude-auditor--2026-10-19T03_46_17Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.uLift 20342aeccd26489f2122117451a2a160 by=claude-auditor -->
* `System.tupleAt ν X Y Z U s ω = (X_s(ω), Y_s(ω), Z_s(ω), U_s(ω, ·))`: `Θ_s(ω)` read from the
  coordinate processes, the rows `Z_{k,s}(ω)` forming the `m × d` channel and the jump channel the
  class `uLift` of `e ↦ (U_{k,s}(ω, e))_k`.
<!-- def-review: MVFBSDEJ.WellPosedness.System.tupleAt 5c7223a86c8e2dcd94922741f04aaf78 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.tupleAt--claude-auditor--2026-10-19T03_52_31Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.tupleAt 5c7223a86c8e2dcd94922741f04aaf78 by=claude-auditor -->
* `System.leftLimProc X i s ω = Function.leftLim (r ↦ X_i(r, ω)) s`: the left limit `X_{s−}(ω)`.
  Where the path has no left limit, Mathlib's `leftLim` returns `X_s(ω)`, a value the statements
  reach only on the null set of paths without left limits, the solution notions asking left limits
  almost surely. With it, `tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s` is `Θ⁻_s`.
<!-- def-review: MVFBSDEJ.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.leftLimProc--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-auditor -->
* `System.diagonalInputs ν n m d ℱ P t`: the pairs `(Θ, μ)` with `Θ : Ω → H` strongly
  `ℱ_t`-measurable and square integrable and `μ = lawP2 P Θ`: `𝒟_t` of Definition 2.1, an element of
  `L²(Ω, ℱ_t; H)` being represented by a function in its class, which loses no class.
<!-- def-review: MVFBSDEJ.WellPosedness.System.diagonalInputs fcf89264f7b3c575afbaf0b8c6eade06 by=claude-author source=B:def:diag@fd07c69583cd5d9d981a16630c5c5edf5a6877c9b9a6bf69acc0c5632c5e0c3a -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.diagonalInputs--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.diagonalInputs fcf89264f7b3c575afbaf0b8c6eade06 by=claude-auditor source=B:def:diag@fd07c69583cd5d9d981a16630c5c5edf5a6877c9b9a6bf69acc0c5632c5e0c3a -->
* `System.GX G`: `x ↦ G x`, `ℝⁿ → ℝᵐ`, as a continuous linear map; `GX Gᵀ` is the adjoint, the
  paper's `G*` (`adjoint_GX`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.GX 63e2a9453a1500d8567ae4e516472ab8 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.GX--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.GX 63e2a9453a1500d8567ae4e516472ab8 by=claude-auditor -->
* `System.GZ G`: `σ ↦ G σ` column by column, `ℝ^{n×d} → ℝ^{m×d}`, the Kronecker product `G ⊗ I_d` in
  the coordinates `(i, j)`: the action of `G` on the matrix channel.
<!-- def-review: MVFBSDEJ.WellPosedness.System.GZ c2eb31a2cb944229321c531fa6d8a32a by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.GZ--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.GZ c2eb31a2cb944229321c531fa6d8a32a by=claude-auditor -->
* `System.GU G ν`: `u ↦ (e ↦ G u(e))`, `L²(ν; ℝⁿ) → L²(ν; ℝᵐ)` (`compLpL`): the action of `G` on the
  jump channel, mark by mark almost everywhere (`coeFn_GU`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.GU af77e6209c5a6f021476723ff9b94c95 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.GU--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.GU af77e6209c5a6f021476723ff9b94c95 by=claude-auditor -->
* `System.sMin G`: the square root of the least eigenvalue of `Gᵀ G` when `n ≤ m` and of `G Gᵀ` when
  `m < n`: the smallest singular value `s_min(G)` of Assumption 2.4, whose
  `c_G = s_min(G)⁻²` the statements write `(sMin G ^ 2)⁻¹`. When the matrix whose eigenvalues are
  taken is empty (`n = 0`, or `m = 0 < n`) the infimum is Lean's `0`, outside the paper's
  `n, m ≥ 1`; for a rank-deficient `G` it is `0` and `c_G` is Lean's `0⁻¹ = 0`, outside the full
  rank that Assumption 2.4 asks and the statements assume (`G.rank = min m n`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.sMin 42b2e53d2f710588e25de988c32456ea by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.sMin--claude-auditor--2026-10-19T03_43_29Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.sMin 42b2e53d2f710588e25de988c32456ea by=claude-auditor -->

Verdict: faithful with representation choices.

## Coefficient processes and sizes

Manuscript ((1.1), §2.1–§2.2): along a tuple the interior coefficients are read at
`(s, Θ_s, μ_s)`, the jump coefficient at `(s, Θ⁻_s, μ⁻_s)`, and the terminal value is
`g(X_T, Law(X_T))`; the law flows are read through Borel representatives (Lemma A.1 of the
well-posedness paper, body.tex:156–162).

* `System.driftProc P T C X Y Z U i ω s`: coordinate `i` of `b(s, Θ_s(ω), μ_s)` for `s ∈ [0, T]` and
  `0` off `[0, T]`, with `Θ_s = tupleAt ν X Y Z U s` and `μ_s = lawP2 P Θ_s`. Choices: the cut-off
  to `[0, T]`, outside of which (1.1) uses no value; `μ_s` is the law at every time, where the paper
  takes the Borel representative of the law flow, which agrees with it for almost every `s`; where
  `Θ_s ∉ L²` the law is the junk `δ₀` of `lawP2`, on a `ds`-null set for the tuples of the
  statements.
<!-- def-review: MVFBSDEJ.WellPosedness.System.driftProc fb883e117d3ab2fe2788affb6a069047 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.driftProc--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.driftProc fb883e117d3ab2fe2788affb6a069047 by=claude-auditor -->
* `System.diffusionProc P T C X Y Z U i s ω j`: entry `(i, j)` of `σ(s, Θ_s(ω), μ_s)`, with the same
  choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.diffusionProc 2b164a230bfa865bab8693203c4b1ee8 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.diffusionProc--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.diffusionProc 2b164a230bfa865bab8693203c4b1ee8 by=claude-auditor -->
* `System.driverProc P T C X Y Z U k ω s`: coordinate `k` of `f(s, Θ_s(ω), μ_s)`, with the same
  choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.driverProc 73a119504de32e3e6e17c4225604f734 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.driverProc--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.driverProc 73a119504de32e3e6e17c4225604f734 by=claude-auditor -->
* `System.terminalVal P T C X k ω`: coordinate `k` of `g(X_T(ω), lawP2 P X_T)`, the paper's
  `g(X_T, Law(X_T))` for `X_T ∈ L²`, which the solution class `𝒮` gives (`sup_t 𝔼|X_t|² < ∞`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.terminalVal 0c1ad34f7c8c5cdbe0cc1f1dfea8adf8 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.terminalVal--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.terminalVal 0c1ad34f7c8c5cdbe0cc1f1dfea8adf8 by=claude-auditor -->
* `System.jumpProc T γ i s ω e = 1_{[0, T]}(s) γ_i(s, ω, e)`: a representative `γ` of the jump
  coefficient, cut to `[0, T]`; that `γ` represents `h` at `(s, Θ⁻_s, μ⁻_s)` is a field of the
  solution notion (`PaperAdmissible.jump_rep`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.jumpProc bfa4317d32adaf7b2cab0921e18838d1 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.jumpProc--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.jumpProc bfa4317d32adaf7b2cab0921e18838d1 by=claude-auditor -->
* `Stability.esq x = ∑_i x_i²` in `[0, ∞]`: the squared Euclidean norm of a coordinate vector.
<!-- def-review: MVFBSDEJ.WellPosedness.Stability.esq 6cf496fa6f75fac11490c95295dbf617 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Stability.esq--claude-auditor--2026-10-19T04_00_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Stability.esq 6cf496fa6f75fac11490c95295dbf617 by=claude-auditor -->

Verdict: faithful with representation choices.

## Assumptions 2.2–2.5 and (2.3) (`APosteriori/WellPosedness/Spec/Assumptions.lean`)

Manuscript (§2.3–§2.4, body.tex:180–181, 245–308): the coefficients are jointly Borel, `h` as an
`L²(ν)`-valued map; Assumption 2.2 (`ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)` and the origin values in `L²(0, T)`),
Assumption 2.3 (the interior bound along `𝒟_t` for `dt`-a.e. `t` and the terminal bound) and
Assumption 2.5 (the terminal inequality, the interior inequality and the conditions on
`α, β₁, β₂`). The paper numbers none of these displays; "(2.3)" in this heading and the names
`pairing27`, `Mono27At` keep the numbers of the same displays in the well-posedness paper, (2.3)
the measurability of `h` and (2.7) the interior inequality, whose statements this paper repeats.

* `Spec.JointBorel T C`, with constructor `.mk`: each `(t, θ, μ) ↦ ψ(t, θ, μ)`, `ψ ∈ {b, σ, h, f}`,
  is measurable from the Borel σ-algebra of the product topology on `[0, T] × H × P₂(H)`, `P₂(H)`
  with the Hilbert-norm `W₂` (`TupleP2WH`), to the Borel σ-algebra of its value space (`L²(ν; ℝⁿ)`
  for `h`), and `(x, ρ) ↦ g(x, ρ)` is Borel on `ℝⁿ × P₂(ℝⁿ)` with `W₂` (`P2W`): the joint Borel
  measurability of §2.3 (body.tex:180–181). The maximum norm and the Hilbert norm give `H` the same
  topology.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel 6f73c7a1734b55b30000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.JointBorel--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel 6f73c7a1734b55b30000000000000000 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel.mk 02ba655dbb053b0b0000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.JointBorel.mk--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel.mk 02ba655dbb053b0b0000000000000000 by=claude-auditor -->
* `Spec.OriginValues T C`, with constructor `.mk`: `b(·, 0, δ₀)`, `σ(·, 0, δ₀)`, `h(·, 0, δ₀)` and
  `f(·, 0, δ₀)` lie in `L²` of Lebesgue measure on `(0, T)` (Bochner, with values in `L²(ν; ℝⁿ)` for
  `h`), `δ₀ = P2.dirac 0`: the origin values of Assumption 2.2. The open interval differs from
  `[0, T]` by a null set.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.OriginValues 6f73c7a1734b55b30000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.OriginValues--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.OriginValues 6f73c7a1734b55b30000000000000000 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.OriginValues.mk 5ccb5872806ad4950000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.OriginValues.mk--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.OriginValues.mk 5ccb5872806ad4950000000000000000 by=claude-auditor -->
* `Spec.Assumption22 ℱ P T C ξ₀`, with constructor `.mk`: `ξ₀` strongly `ℱ_0`-measurable and square
  integrable, and `OriginValues T C`: Assumption 2.2, the element `ξ₀` of `L²(Ω, ℱ₀; ℝⁿ)`
  represented by a function in its class.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption22 4d16dbea7ba49fec0000000000000000 by=claude-author source=B:ass:integ@620004bb45c9de38ffbb405a6295e80a8aff61dc88a42a54c5a0bfb6d715ceed -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.Assumption22--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption22 4d16dbea7ba49fec0000000000000000 by=claude-auditor source=B:ass:integ@620004bb45c9de38ffbb405a6295e80a8aff61dc88a42a54c5a0bfb6d715ceed -->
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption22.mk 3cfe22ea044c06020000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.Assumption22.mk--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption22.mk 3cfe22ea044c06020000000000000000 by=claude-auditor -->
* `Spec.LipInteriorAt ℱ P t L C`: for all `(Θ, μ), (Θ', μ') ∈ 𝒟_t`, almost surely `|δb| + |δσ|_F +
  ‖δh‖ + |δf| ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖ + W₂(μ, μ'))`, the coefficients at `t` and `W₂` the
  Hilbert-norm `w2H`: the interior bound of Assumption 2.3 at one time.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInteriorAt 5ad9199da021d476f2be26fbc20e44ad by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.LipInteriorAt--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInteriorAt 5ad9199da021d476f2be26fbc20e44ad by=claude-auditor -->
* `Spec.LipInterior ℱ P T L C`: `LipInteriorAt ℱ P t L C` for almost every `t ∈ [0, T]`.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInterior 5ad9199da021d4764670fe9b35f8c1e4 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.LipInterior--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInterior 5ad9199da021d4764670fe9b35f8c1e4 by=claude-auditor -->
* `Spec.LipTerminal ℱ P T L g`: for strongly `ℱ_T`-measurable square-integrable `X_T, X'_T`, almost
  surely `|g(X_T, ρ) − g(X'_T, ρ')| ≤ L (|X_T − X'_T| + W₂(ρ, ρ'))`, `ρ, ρ'` their laws on `ℝⁿ`
  (`lawP2`, `w2P`): the terminal bound of Assumption 2.3.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipTerminal ba56bc4929aee90fc20042d257c95726 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.LipTerminal--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipTerminal ba56bc4929aee90fc20042d257c95726 by=claude-auditor -->
* `Spec.Assumption23 ℱ P T L C`, with constructor `.mk`: `L ≥ 0`, `LipInterior` and `LipTerminal`
  with `L`: Assumption 2.3.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23 5ad9199da021d4760000000000000000 by=claude-author source=B:ass:lip@b8f8011d64ebc530c32dbccf91a17ab0a565b6b0fd7c12eda5bada97aff51ffd -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Spec.Assumption23--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23 5ad9199da021d4760000000000000000 by=claude-auditor source=B:ass:lip@b8f8011d64ebc530c32dbccf91a17ab0a565b6b0fd7c12eda5bada97aff51ffd -->
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23.mk e6fadc3dde19b05c0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Spec.Assumption23.mk--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23.mk e6fadc3dde19b05c0000000000000000 by=claude-auditor -->
* `Constants n m α β₁ β₂`, with constructor `.mk`: `α, β₁, β₂ ≥ 0`, `α + β₁ > 0`, `β₁ + β₂ > 0`,
  `β₁ > 0` if `m < n`, and `α, β₂ > 0` if `m > n`: the conditions on the constants in Assumption
  2.5.
<!-- def-review: MVFBSDEJ.WellPosedness.Constants 523a9f9cc9be2abd0000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Constants--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Constants 523a9f9cc9be2abd0000000000000000 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.Constants.mk a0377c08c7c65e970000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Constants.mk--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Constants.mk a0377c08c7c65e970000000000000000 by=claude-auditor -->
* `Spec.pairing27 G C t θ θ' μ μ'`: `⟨δb, Gᵀ δy⟩ + ⟨δσ, Gᵀ δz⟩_F + ⟨−δf, G δx⟩ + ∫_E ⟨δh(e), Gᵀ
  δu(e)⟩ ν(de)` at two points and two laws: the integrand of the left side of the interior
  inequality of Assumption 2.5. The mark integral is the Bochner integral of the product of two
  `L²(ν)` representatives, which is integrable and does not depend on the representatives.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.pairing27 3951ca541ad316db35cf5a08ab3dce91 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.pairing27--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.pairing27 3951ca541ad316db35cf5a08ab3dce91 by=claude-auditor -->
* `Spec.Mono27At ℱ P t G β₁ β₂ C`: for all `(Θ, μ), (Θ', μ') ∈ 𝒟_t`, `pairing27` along them is
  integrable and its expectation is at most `−β₁ 𝔼[|Gᵀ δY|² + |Gᵀ δZ|²_F + ‖Gᵀ δU‖²] − β₂ 𝔼|G δX|²`
  (Bochner integrals): the interior inequality of Assumption 2.5 at one time. Choice: the existence
  of the expectation of the pairing is asked, which the printed display presupposes; under the
  joint measurability and Assumption 2.3 it holds at almost every time for all square-integrable
  inputs, the coefficient differences being then measurable and square integrable.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Mono27At f8eb12ff2eed71b8d19f4b54d2691948 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Spec.Mono27At--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Mono27At f8eb12ff2eed71b8d19f4b54d2691948 by=claude-auditor -->
* `Spec.Assumption25 ℱ P T G α β₁ β₂ C`, with constructor `.mk`: the terminal inequality
  `𝔼⟨δg_T, G δX_T⟩ ≥ α 𝔼|G δX_T|²` for strongly `ℱ_T`-measurable square-integrable `X_T, X'_T`, its
  pairing integrable; `Mono27At` for almost every `t ∈ [0, T]`; and `Constants`: Assumption 2.5,
  with the same choice for the terminal pairing.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25 a0fc1ba9071e126c0000000000000000 by=claude-author source=B:ass:mono@458c704c50984b796906ae68737de457547bce62e9f2e88ec0a742d4f7b0d280 -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Spec.Assumption25--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25 a0fc1ba9071e126c0000000000000000 by=claude-auditor source=B:ass:mono@458c704c50984b796906ae68737de457547bce62e9f2e88ec0a742d4f7b0d280 -->
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25.mk 8e9681ce0d5f98640000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Spec.Assumption25.mk--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25.mk 8e9681ce0d5f98640000000000000000 by=claude-auditor -->

Verdict: faithful with representation choices.

## The tuple class `ℍ_weak` of the well-posedness paper (`System/PaperWeakSolution.lean`)

Manuscript (§2.3, body.tex:193–204): `𝒮 = S²_c(ℝⁿ) × S²_c(ℝᵐ) × H²_W × H²_N`, with `S²_c` the
càdlàg adapted processes with `sup_{t ≤ T} 𝔼|V_t|² < ∞` and `H²_W`, `H²_N` the predictable `Z`, `U`
with `𝔼 ∫_0^T |Z_t|²_F dt < ∞`, `𝔼 ∫_0^T ‖U_t‖²_{L²(ν)} dt < ∞`. The well-posedness paper's
`ℍ_weak` asks `𝔼 ∫_0^T |V_t|² dt < ∞` of the state components in place of the bound on `sup_t`.

* `System.PaperWeakTuple ℱ P ν T X Y Z U`, with constructor `.mk`: coordinates `X_i`, `Y_k` adapted
  at every `t ∈ [0, T]`, every path right-continuous on `[0, T)`, almost every path with left
  limits on `(0, T]`, finite `𝔼 ∫_0^T |·|² dt` (`energy`); `Z_{k,j}` predictable, `U_k` marked
  predictable (a jointly measurable function of `(ω, s, e)`), each of finite energy and vanishing
  off `[0, T]`. This is `ℍ_weak` coordinate by coordinate. Here it is the measurability and
  integrability part of `𝒮`: `SolutionS` adds `sup_{t ≤ T} 𝔼|X_t|² < ∞`, `sup_{t ≤ T} 𝔼|Y_t|² < ∞`,
  and the paths are càdlàg up to the left limits holding almost surely, which identifies processes
  up to indistinguishability as the paper's càdlàg does. The vanishing off `[0, T]` is a
  normalisation (the values off the horizon do not enter (1.1)); the marked-predictable σ-algebra
  has no time-`0` sets, so `U_0 = 0`, a `dt`-null time.
<!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakTuple f8659178ce7276550000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperWeakTuple--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakTuple f8659178ce7276550000000000000000 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakTuple.mk 84e84b13114cd1940000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperWeakTuple.mk--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakTuple.mk 84e84b13114cd1940000000000000000 by=claude-auditor -->

Verdict: faithful with representation choices.

## The solution notion of the well-posedness paper (`PaperSpec/A/Setting.lean`, `System/PaperWeakSolutionInt.lean`, `Spec/Thm33.lean`)

Manuscript: this paper uses the solution of (1.1) of the companion well-posedness paper without
restating it: "Under Assumptions 2.2–2.5 the continuous system (1.1) admits a unique solution
`Θ ∈ 𝒮` on the standing Brownian–Poisson basis [CWPpaper, Theorems 3.3 and 3.5]"
(`paper/body.tex:820–824`), and the continuous exact solution of the inventory benchmark
(`paper/body.tex:1694–1699`) is read as such a solution (`sec8_inventory_continuous`,
`sec8_inventory_continuous_wellposed`). The companion's §3 sets `S²(ℝʲ)` (càdlàg adapted,
`𝔼 sup_{t ≤ T} |V_t|² < ∞`), `L²_ad(ℝʲ)` (càdlàg adapted, `𝔼 ∫_0^T |V_t|² dt < ∞`),
`ℍ = S²(ℝⁿ) × S²(ℝᵐ) × H²_W × H²_N ⊂ ℍ_weak = L²_ad(ℝⁿ) × L²_ad(ℝᵐ) × H²_W × H²_N`, and calls a
tuple a solution when both identities of (1.1) hold almost surely for every `t ∈ [0, T]`, with `h`
at the predictable tuple `(Θ⁻_t, μ⁻_t)`. The declarations below have the hashes of the companion
paper's formalisation, whose readings these follow, adapted to this paper.

* `System.PaperAdmissibleInt ℱ P T C X Y Z U γ`, with constructor `.mk`: the integrals of (1.1)
  along `Θ` exist. The drift and driver processes `b(s, Θ_s, μ_s)`, `f(s, Θ_s, μ_s)` (`driftProc`,
  `driverProc`: cut to `[0, T]`, `μ_s` the law of `Θ_s`) are jointly and progressively measurable
  with almost every path integrable on `[0, T]`, so the `ds`-integrals of (1.1) are pathwise
  Lebesgue integrals; the diffusion process is jointly and progressively measurable with finite
  energy, and `γ` cut to `[0, T]` is jointly measurable in `(ω, s, e)` and marked progressively
  measurable with finite marked energy, so the library's `L²` stochastic integrals exist; and for
  almost every `s ∈ [0, T]`, almost surely, `γ(s, ω, ·)` represents `h(s, Θ⁻_s(ω), ·, μ⁻_s)` in
  `L²(ν)`, with `Θ⁻_s = (X_{s−}, Y_{s−}, Z_s, U_s)` and `μ⁻_s` its law (`jump_rep`). Choices: the
  stochastic integrals are `L²` ones, which lose no tuple of `ℍ_weak` under Assumptions 2.2–2.3
  (the Lipschitz bounds about the origin values give the coefficient processes along it finite
  energy; without the origin values the stochastic integrals of (1.1) need not exist at all);
  `γ` is asked to be marked progressive, not
  `𝒫 ⊗ ℰ`-measurable, and it agrees `ds ⊗ dP ⊗ ν`-almost everywhere with the jump coefficient at
  the predictable tuple, so its compensated integral is the paper's, by the isometry; the drift
  and driver need no square integrability, so the notion does not presuppose Assumption 2.2. It
  differs from `PaperAdmissible` (in the section on the class `𝒮`) only there: almost surely
  integrable paths of the drift and driver in place of their finite energy.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperAdmissibleInt 920b75f0f6cfc8ef0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperAdmissibleInt--claude-auditor--2026-10-19T09_31_05Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperAdmissibleInt 920b75f0f6cfc8ef0000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperAdmissibleInt.mk 8c7c2b1a226bff7a0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperAdmissibleInt.mk--claude-auditor--2026-10-19T09_31_12Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperAdmissibleInt.mk 8c7c2b1a226bff7a0000000000000000 by=claude-auditor -->
* `System.PaperWeakSolutionInt D ℱ hℱW hℱN T C ξ₀ X Y Z U γ`, with constructor `.mk`: over a
  filtration `ℱ` for which the driver's `W` is Brownian and its `N` Poisson, `Θ` lies in `ℍ_weak`
  (`PaperWeakTuple`, above), meets `PaperAdmissibleInt`, has `X_T ∈ L²` (so that
  `Law(X_T) ∈ P₂(ℝⁿ)` and `g(X_T, Law(X_T))` is the paper's terminal value), and satisfies
  `X_t = ξ₀ + ∫_{[0, t]} b ds + ∫_0^t σ dW + ∫_0^t ∫ γ dÑ` and
  `Y_t = g(X_T, Law(X_T)) + ∫_{[t, T]} f ds − ∫_t^T Z dW − ∫_t^T ∫ U dÑ` for every `t ∈ [0, T]`
  off one null set, each Brownian integral read through a version with almost surely càdlàg paths
  on `[0, T]`. For càdlàg processes "almost surely for every `t`" and "off one null set for every
  `t`" agree. `ξ₀` is any family of coordinate maps; its square integrability is Assumption 2.2,
  not part of the notion.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolutionInt 327523dba68d2a760000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperWeakSolutionInt--claude-auditor--2026-10-19T09_31_25Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolutionInt 327523dba68d2a760000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolutionInt.mk d799dadbb45890ae0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperWeakSolutionInt.mk--claude-auditor--2026-10-19T09_31_36Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolutionInt.mk d799dadbb45890ae0000000000000000 by=claude-auditor -->
* `Spec.PaperWeakSolutionIntEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ`: `PaperWeakSolutionInt` over
  `enlJoint 𝒢₀ D h𝒢₀`, the usual augmentation of the filtration of `W, N` enlarged at time `0` by
  a σ-algebra `𝒢₀` independent of the driver (`hind₀`), on which `W` stays Brownian and `N`
  Poisson: the standing basis of `paper/body.tex:131–143`.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.PaperWeakSolutionIntEnl fee486406b67239ed77b642b59569585 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Spec.PaperWeakSolutionIntEnl--claude-auditor--2026-10-19T08_07_21Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.PaperWeakSolutionIntEnl fee486406b67239ed77b642b59569585 by=claude-auditor -->
* `PaperSpec.A.WeakSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U`: for some `γ`, `PaperWeakSolutionIntEnl`
  with the coordinates of `ξ₀`, and every path of `X` and of `Y` has left limits on `(0, T]`, so
  that with the right-continuity of `PaperWeakTuple` every path is càdlàg on `[0, T]`: the
  companion's "`Θ ∈ ℍ_weak` satisfying (1.1)". The existential absorbs the representative of the
  jump coefficient.
  <!-- def-review: MVFBSDEJ.PaperSpec.WeakSolution 3220c6ff72b9eb82a9071b16fb195fd0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.A.WeakSolution--claude-auditor--2026-10-19T09_30_42Z.md`).
  <!-- def-review: MVFBSDEJ.PaperSpec.WeakSolution 3220c6ff72b9eb82a9071b16fb195fd0 by=claude-auditor -->
* `PaperSpec.A.Solution D h𝒢₀ hind₀ T C ξ₀ X Y Z U`: `WeakSolution` with
  `𝔼 sup_{t ∈ [0, T]} |X_t|² < ∞` and `𝔼 sup_{t ∈ [0, T]} |Y_t|² < ∞` (`esq`, the supremum inside
  the lower integral): a solution in `ℍ`. As `ℍ ⊂ 𝒮 ⊂ ℍ_weak` (`𝔼 sup ≥ sup 𝔼` and
  `𝔼 ∫_0^T ≤ T sup 𝔼`), the solution in `ℍ` of the companion's Theorem 3.5 is the solution in `𝒮`
  of `paper/body.tex:820–824`, unique already in `ℍ_weak` by its Theorem 3.3. The drift and driver
  integrals are pathwise, so no square integrability of `b` and `f` along `Θ` is asked; that
  matters only outside Assumptions 2.2–2.3.
  <!-- def-review: MVFBSDEJ.PaperSpec.Solution 3220c6ff72b9eb8278fda8b917b2b13b by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.A.Solution--claude-auditor--2026-10-19T08_07_08Z.md`).
  <!-- def-review: MVFBSDEJ.PaperSpec.Solution 3220c6ff72b9eb8278fda8b917b2b13b by=claude-auditor -->

Verdict: faithful with representation choices.

## A perturbation of the coefficients (`Robustness/Perturb.lean`)

Manuscript (Remark 3.2, body.tex:396–399): the linear benchmark with `b` replaced at the single
time `T/2` by `b(T/2, θ, μ) + y|y|`.

* `System.Coeffs.perturb C p = (b + p_b, σ + p_σ, h + p_h, f + p_f, g)`: the coefficients `C` with
  the interior coefficients of `p` added and the terminal function of `C`; the perturbation is
  recorded as a coefficient system whose terminal function is not used. Here it adds the drift
  `1_{t = T/2} y|y|` of Remark 3.2 to the linear benchmark (`benchYAbsYCoeffs`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.perturb cf8326886c388246c2a105556e30345a by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.Coeffs.perturb--claude-auditor--2026-10-19T03_52_46Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.perturb cf8326886c388246c2a105556e30345a by=claude-auditor -->

Verdict: faithful.

## Image laws (`APosteriori/Law/P2.lean`)

Manuscript (§2.3, body.tex:189–191): "The state-law case is recovered by restricting the interior
law argument to `Law(X_s)`", the image of the tuple law under the projection onto the state.

* `Law.P2.map μ hP hlip`: the image law `P_# μ` along a measurable `P` with `‖P x‖ ≤ ‖x‖`, an
  element of `P₂(F)`, its second moment being at most that of `μ`; with the projection onto the
  state channel it is the `X`-marginal `margX` of the state-law case.
<!-- def-review: MVFBSDEJ.Law.P2.map c2ab784ca43e0741f94705fcffdd5e14 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Law.P2.map--claude-auditor--2026-10-19T04_00_01Z.md`).
<!-- def-review: MVFBSDEJ.Law.P2.map c2ab784ca43e0741f94705fcffdd5e14 by=claude-auditor -->

Verdict: faithful.

## The means of a law (`Examples/MeanField.lean`)

Manuscript (§8.1.1, §8.2.2, §8.2.4): the mean-field benchmarks depend on the law through the means
`m_X(μ) = 𝔼X`, `m_Y(μ) = 𝔼Y` of the tuple law and the barycentre `𝔟(ρ) = ∫ x ρ(dx)` of the
terminal law.

* `System.barycentre ρ = ∫ x ρ(dx)` (Bochner) for `ρ ∈ P₂(ℝⁿ)`: `𝔟(ρ)`; the identity is integrable
  under a law of finite second moment.
<!-- def-review: MVFBSDEJ.WellPosedness.System.barycentre d95f5f6816c664c9d2b2466a9a20df79 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.barycentre--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.barycentre d95f5f6816c664c9d2b2466a9a20df79 by=claude-auditor -->
* `System.tupleMean μ = ∫_H θ μ(dθ)` (Bochner): the vector `(m_X, m_Y, m_Z, m_U)(μ)` of the marginal
  means. When `L²(ν)` is separable (`E` countably generated and `ν` σ-finite, the paper's setting)
  the identity is integrable under `μ ∈ P₂(H)` and this is the mean. Without separability the
  identity need not be almost everywhere strongly measurable, and the integral can take Lean's junk
  value `0`; the statements that use `tupleMean` assume the paper's setting.
<!-- def-review: MVFBSDEJ.WellPosedness.System.tupleMean 0f984890fededa2abc6a565b493b6a39 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.tupleMean--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.tupleMean 0f984890fededa2abc6a565b493b6a39 by=claude-auditor -->

Verdict: faithful with representation choices.

## A representation of a martingale (`PaperSpec/A/Sec2Basics.lean`)

Manuscript (§2.1, body.tex:140–143): "The filtration generated by `W` and `N` has the
Brownian–Poisson predictable representation property ...; independence of `ℱ₀` preserves this
property under the initial enlargement": every square-integrable martingale of the filtration is
`M_t = M_0 + ∫_0^t Z dW + ∫_0^t ∫_E U Ñ` with a predictable square-integrable pair `(Z, U)`.

* `PaperSpec.A.RepresentsMart D h𝒢₀ hind₀ T M Z U`: the coordinates of `Z` predictable for
  `enlJoint 𝒢₀ D h𝒢₀` and `U` marked predictable, both vanishing off `[0, T]` and of finite energy
  there, and for every `t ∈ [0, T]`, almost surely `M_t = M_0 + ∫_0^t Z dW + ∫_0^t ∫_E U Ñ`, with
  the library's integrals: `(Z, U)` represents `M` on `[0, T]`. Choices: the identity holds almost
  surely at each time, the Brownian integral being a version at each time; the vanishing off
  `[0, T]` is a normalisation, with which the marked predictability makes `U_0 = 0`, a `dt`-null
  time.
<!-- def-review: MVFBSDEJ.PaperSpec.RepresentsMart 596b7f79cacb7e8081c7e3deb62ddc0b by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.A.RepresentsMart--claude-auditor--2026-10-19T03_55_19Z.md`).
<!-- def-review: MVFBSDEJ.PaperSpec.RepresentsMart 596b7f79cacb7e8081c7e3deb62ddc0b by=claude-auditor -->

Verdict: faithful with representation choices.

## Paper B: the one-step increment and the grid drivers (`APosteriori/OneStep/`, `APosteriori/CoupledFBSDEJ/`)

* `L2IncrementStep μ H m m' τ`, with constructor and field `I`: a continuous linear map `I` from
  the square-integrable `m`-measurable `H`-valued integrands to `L²(μ)` with `‖I U‖² = τ ‖U‖²`,
  values orthogonal to `L²(m)` and `m'`-measurable. This is broader than the one-step stochastic
  integral `U ↦ ∫_{t_i}^{t_{i+1}} U dL` of a constant-in-time `ℱ_{t_i}`-measurable integrand: an
  abstract isometric step, asked neither to be local (`I(1_B U) = 1_B I U` for `B ∈ m`) nor to meet
  the conditional identities of Definition 3.3, only their unconditional forms: centred values (the
  constants lie in `L²(m)`) and the isometry in expectation. The paper's steps are those of the
  instance `levyL2GridDriversEnl` below, which are local (`isLocal_levyL2GridDriversEnl_step`) and
  satisfy Definition 3.3 (`Aposteriori/Def33.lean`).
  <!-- def-review: APosteriori.OneStep.L2IncrementStep cc140e07ff0ea2250000000000000000 by=claude-author -->
  Review by claude-auditor: broader (report `reports/Dissertation.OneStep.L2IncrementStep--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: APosteriori.OneStep.L2IncrementStep cc140e07ff0ea2250000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.mk d4476b074baf93540000000000000000 by=claude-author -->
  Review by claude-auditor: broader (report `reports/Dissertation.OneStep.L2IncrementStep.mk--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.mk d4476b074baf93540000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.I f5a03ad46537453b4c848c1c09597ec5 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.OneStep.L2IncrementStep.I--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.I f5a03ad46537453b4c848c1c09597ec5 by=claude-auditor -->
* `L2IncrementStep.incrFun S U`: an `m'`-strongly measurable representative of `I U` (a choice
  of representative; statements use it up to null sets).
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.incrFun 9daf4261d2286a32b5055fe611d1e5af by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.OneStep.L2IncrementStep.incrFun--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.incrFun 9daf4261d2286a32b5055fe611d1e5af by=claude-auditor -->
* `toLpMeas m hU hUm`: the class of an `m`-strongly measurable square-integrable `U` in
  `lpMeas` (the closed subspace of `L²` of `m`-measurable classes).
  <!-- def-review: APosteriori.OneStep.toLpMeas d772b0c82ed193a85e302df2939e7fcd by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.toLpMeas--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: APosteriori.OneStep.toLpMeas d772b0c82ed193a85e302df2939e7fcd by=claude-auditor -->
* `IsonormalFamily μ H m m' τ`, with constructor and field `j`: variables `j h`, `h ∈ H`, linear up
  to null sets, centred, square integrable with `E|j h|² = τ ‖h‖²`, `m'`-measurable up to null
  sets and independent of `m`: the increments `h ↦ ∫_{(s,t]} h dL` of a driver with independent
  increments on deterministic integrands.
  <!-- def-review: APosteriori.OneStep.IsonormalFamily cc140e07ff0ea2250000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.OneStep.IsonormalFamily--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: APosteriori.OneStep.IsonormalFamily cc140e07ff0ea2250000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.mk a8662a199ec8040b0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.OneStep.IsonormalFamily.mk--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.mk a8662a199ec8040b0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.j 19c0b679f3fd1d4a7d49a1eeb82236a0 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.IsonormalFamily.j--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.j 19c0b679f3fd1d4a7d49a1eeb82236a0 by=claude-auditor -->
* `setToL2 B h = 1_B · j h` (`0` for a non-measurable `B`), `setOp B` the same as a continuous
  linear map of `h`, `setToL2S T f = ∑ₓ T(f⁻¹{x}) x` and `setToL2Sₗ` its linear form on simple
  `L²` functions, `simpleOpₗ`/`simpleOp` the map `∑ₖ 1_{Bₖ} hₖ ↦ ∑ₖ 1_{Bₖ} j hₖ` on the
  `m`-measurable simple integrands (of the trimmed measure), `simpleToLpMeas` their inclusion
  into `lpMeas`, `extOp` the continuous extension of `simpleOp` to all of `lpMeas`, and
  `L2IncrementStep.ofIsonormal` the increment step it defines: the standard construction of the
  one-step integral as the isometric extension from simple integrands.
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.setToL2 851a154cb9f74f5a4731ec29e1898b03 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.OneStep.IsonormalFamily.setToL2--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.setToL2 851a154cb9f74f5a4731ec29e1898b03 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.setOp 98aba32329abf30d05a1b549665d6f12 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.IsonormalFamily.setOp--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.setOp 98aba32329abf30d05a1b549665d6f12 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.setToL2S f7446eb269a9cbe465cfcacbf89a0aa7 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.setToL2S--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: APosteriori.OneStep.setToL2S f7446eb269a9cbe465cfcacbf89a0aa7 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.setToL2Sₗ 8906ca6caeca8143ccf4927bc6dbe536 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.setToL2Sₗ--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: APosteriori.OneStep.setToL2Sₗ 8906ca6caeca8143ccf4927bc6dbe536 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.simpleOpₗ 58f91245053c597142b342884f40c883 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.IsonormalFamily.simpleOpₗ--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.simpleOpₗ 58f91245053c597142b342884f40c883 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.simpleOp 1ce96302fdbee83277a4ffcb47ab411f by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.IsonormalFamily.simpleOp--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.simpleOp 1ce96302fdbee83277a4ffcb47ab411f by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.simpleToLpMeas 1f67191297ae97a45841bd6b2d61e9b2 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.simpleToLpMeas--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: APosteriori.OneStep.simpleToLpMeas 1f67191297ae97a45841bd6b2d61e9b2 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.extOp dbf2349cfa844399ce675a3d7525b1cf by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.IsonormalFamily.extOp--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.extOp dbf2349cfa844399ce675a3d7525b1cf by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.ofIsonormal fe081c41328a3ffbeb13fb931de6812c by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.L2IncrementStep.ofIsonormal--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.ofIsonormal fe081c41328a3ffbeb13fb931de6812c by=claude-auditor -->
* `HGridDrivers μ N H`, with constructor and fields `ℱ`, `τ`, `step`: node σ-algebras
  `ℱ₀ ≤ … ≤ ℱ_N` below the ambient one, a step size `τ > 0` and an increment step from `ℱᵢ` to
  `ℱᵢ₊₁` with step size `τ` at each node: a uniform grid with its filtration and one-step
  integrals, broader than the paper's drivers as `L2IncrementStep` is (abstract steps, neither local
  nor with the conditional identities of Definition 3.3), and with `τ` not tied to a horizon. The
  paper's drivers are the instance `levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N` with `τ = T/N`: the
  cell increments `(ΔWᵢ, ΔÑᵢ)` of the Lévy driver over `enlJoint`, local and satisfying
  Definition 3.3. A statement over arbitrary `HGridDrivers` is broader than the printed claim, which
  is its instance at these drivers.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers 7c9504389d37cf6f0000000000000000 by=claude-author -->
  Review by claude-auditor: broader (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers--claude-auditor--2026-10-19T03_43_10Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers 7c9504389d37cf6f0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.mk 33f3f6be029b05800000000000000000 by=claude-author -->
  Review by claude-auditor: broader (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers.mk--claude-auditor--2026-10-19T03_43_18Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.mk 33f3f6be029b05800000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.ℱ 43e1304ab4adc40064d18830a6f31420 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers.ℱ--claude-auditor--2026-10-19T03_43_19Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.ℱ 43e1304ab4adc40064d18830a6f31420 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.τ 41e756f7059eeccfbe98ab7487f09658 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers.τ--claude-auditor--2026-10-19T03_43_18Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.τ 41e756f7059eeccfbe98ab7487f09658 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.step 236bbb3cf8e70683d1031ddf80253f9a by=claude-author -->
  Review by claude-auditor: broader (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers.step--claude-auditor--2026-10-19T03_43_18Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.step 236bbb3cf8e70683d1031ddf80253f9a by=claude-auditor -->
* `HGridDrivers.LeFiltration D ℱ T`: `D.ℱ k ≤ ℱ (k T / N)` at every node `k ≤ N`, the node
  σ-algebras of the drivers inside the filtration `ℱ` at the nodes of the uniform grid of horizon
  `T`. It ties the drivers to the grid at which the scheme reads the coefficients
  (`HVecTuple.Follows`, at `gridPt T N i`); with `D.τ = T / N` it is the uniform grid of §3. For
  the grid drivers of the enlarged filtration it holds with equality
  (`levyL2GridDriversEnl_leFiltration`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.LeFiltration fbb7cb3f97cf1ade9fa5a614721c33b2 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers.LeFiltration--claude-auditor--2026-10-19T04_08_46Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.LeFiltration fbb7cb3f97cf1ade9fa5a614721c33b2 by=claude-auditor -->
* `HGridDrivers.incr D i U`: the representative `incrFun` of `Iᵢ U` when `U` is square integrable
  and `ℱᵢ`-measurable, and `0` otherwise. The value off that class is a convention: in the
  estimator it is applied to the integrands `Zᵢ` of a candidate, which are in the class, and to the
  coefficient values `(σ, h)(tᵢ, Θᵢ, Law Θᵢ)` along it, which are in the class when the interior
  bound of Assumption 2.3 holds at the node (Convention 3.1) and the coefficients are jointly Borel
  (§2.3): against the input `(0, δ₀)`, whose coefficient value at the node is a fixed vector, the
  bound gives linear growth in `Θᵢ` (`HVecTuple.memLp_evalS`). The general theorems assume both
  (`thm_eff`, `thm_rel`), so there the convention is not reached.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.incr a4667538766d074dac6485f6e5f51a3b by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers.incr--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.incr a4667538766d074dac6485f6e5f51a3b by=claude-auditor -->
* `cum F i = ∑_{j < i} F j`: the cumulative sums along the nodes.
  <!-- def-review: APosteriori.CoupledFBSDEJ.cum 52351550d1d19d110105408a6c44efdc by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.cum--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.cum 52351550d1d19d110105408a6c44efdc by=claude-auditor -->
* `gridNode τ i = i τ`: the `i`-th node of the grid of step `τ`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.gridNode a8a80bf6aa8d49c580405fc49e2fa862 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.gridNode--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.gridNode a8a80bf6aa8d49c580405fc49e2fa862 by=claude-auditor -->
* `LevyL2Integrand d ν = ℝᵈ ⊕₂ L²(ν)`: the integrand `(z, u)` of one real coordinate, with
  `‖(z, u)‖² = |z|² + ‖u‖²_{L²(ν)}`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.LevyL2Integrand 1c1d1e03a7e1cb129a6f4e2a28250988 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.LevyL2Integrand--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.LevyL2Integrand 1c1d1e03a7e1cb129a6f4e2a28250988 by=claude-auditor -->
* `levyCellMap D s t (z, u) = ∑ⱼ zⱼ (Wʲ_t − Wʲ_s) + ∫_{(s,t]} ∫_E u dÑ`, the jump term the
  representative `compensatedProfileRepr` for the joint filtration at `t`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyCellMap 78e16d1caa7f3652b3dd51695af5120a by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.levyCellMap--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyCellMap 78e16d1caa7f3652b3dd51695af5120a by=claude-auditor -->
* `levyCellIsonormalOver`, `levyL2StepOver`, `levyL2GridStepOver`, `levyL2GridDriversOver`: the
  cell map over `(s, t]` as an isonormal family from `𝔽_s` to `𝔽_t` (for a filtration `𝔽`
  containing the joint one and independent of the cell maps), its increment step, the step over
  the grid cell `(iτ, (i+1)τ]`, and the grid drivers with node σ-algebras `𝔽_{iτ}`: the
  discrete drivers `(ΔWᵢ, ΔÑᵢ)` of the scheme over `𝔽`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyCellIsonormalOver f4a4b07217ffed2bcdc5c4d774b9119d by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.levyCellIsonormalOver--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyCellIsonormalOver f4a4b07217ffed2bcdc5c4d774b9119d by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyL2StepOver 91925704eeda59d1306061a7cb357493 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.levyL2StepOver--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyL2StepOver 91925704eeda59d1306061a7cb357493 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyL2GridStepOver 6acdcd0e68c4cb92887b1e3065eb3440 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.levyL2GridStepOver--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyL2GridStepOver 6acdcd0e68c4cb92887b1e3065eb3440 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyL2GridDriversOver 75563fc13b7e8b7fe06c6c3ae2a5c5b0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.levyL2GridDriversOver--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyL2GridDriversOver 75563fc13b7e8b7fe06c6c3ae2a5c5b0 by=claude-auditor -->
* `levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N`: those drivers over the initially enlarged
  filtration `enlJoint 𝒢₀ D h𝒢₀` (joint filtration of the driver with an independent initial
  σ-algebra), the filtration of the paper's §2.1, on the grid `tᵢ = iτ`: the discrete drivers
  `(ΔWᵢ, ΔÑᵢ)` of Definition 3.3. Their steps are local and satisfy its increment identities
  (`def_incr_identities`); the statements take `τ = T/N`.
  <!-- def-review: APosteriori.levyL2GridDriversEnl 2b04e66632c6e5f83ef800d8a28fdb63 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.levyL2GridDriversEnl--claude-auditor--2026-10-19T03_42_07Z.md`).
  <!-- def-review: APosteriori.levyL2GridDriversEnl 2b04e66632c6e5f83ef800d8a28fdb63 by=claude-auditor -->
* `gridDW D τ i j = Wʲ_{(i+1)τ} − Wʲ_{iτ}`: the increment `ΔWᵢʲ` of the driver's Brownian motion
  over the grid cell `(iτ, (i+1)τ]`, the paper's `ΔWᵢ` coordinatewise.
  <!-- def-review: APosteriori.gridDW 58e686f20f263f72b85bd6affb403ff9 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.gridDW--claude-auditor--2026-10-19T03_51_38Z.md`).
  <!-- def-review: APosteriori.gridDW 58e686f20f263f72b85bd6affb403ff9 by=claude-auditor -->
* `jumpIntegrand d ν u = (0, u)`: the embedding of a mark profile `u ∈ L²(ν)` into the integrands
  `ℝᵈ ⊕₂ L²(ν)`, a linear isometry.
  <!-- def-review: APosteriori.CoupledFBSDEJ.jumpIntegrand df1d0a87a435093728d2d412319af9a6 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.jumpIntegrand--claude-auditor--2026-10-19T03_51_55Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.jumpIntegrand df1d0a87a435093728d2d412319af9a6 by=claude-auditor -->
* `lpMeasCompL μ m e`, `L2IncrementStep.restrict S e`: composition with a linear isometry
  `e : H' → H` on the square-integrable `m`-measurable integrands, and the increment step
  `U ↦ Iᵢ (e ∘ U)` it induces; no new probabilistic content.
  <!-- def-review: APosteriori.OneStep.lpMeasCompL ac0e5df7599627f2f0e38ec509995362 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.lpMeasCompL--claude-auditor--2026-10-19T03_51_55Z.md`).
  <!-- def-review: APosteriori.OneStep.lpMeasCompL ac0e5df7599627f2f0e38ec509995362 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.restrict 254404ca65a21dc74b9f823f422fe428 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.L2IncrementStep.restrict--claude-auditor--2026-10-19T03_51_55Z.md`).
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.restrict 254404ca65a21dc74b9f823f422fe428 by=claude-auditor -->
* `gridJump D h𝒢₀ hind₀ hτ i ha ham = Iᵢ (0, a)`: for a square-integrable random mark profile `a`
  measurable at `tᵢ`, the compensated integral `∫ a ΔÑᵢ` over the cell `(tᵢ, tᵢ₊₁]`, the jump
  component of the increment step of `levyL2GridDriversEnl`. For a deterministic profile `u` and
  `a = 1_s u` it is `1_s ∫_{(tᵢ,tᵢ₊₁]} ∫ u dÑ` (`gridJump_indicator_ae_eq`), the paper's `∫ a ΔÑᵢ`.
  <!-- def-review: APosteriori.gridJump 1c23eed8ed7d2cc3b8eff7a23f2f4913 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.gridJump--claude-auditor--2026-10-19T03_51_38Z.md`).
  <!-- def-review: APosteriori.gridJump 1c23eed8ed7d2cc3b8eff7a23f2f4913 by=claude-auditor -->
* `SimpleProfile E ν` (constructor, fields `K`, `B`, `c`) with `toFun = ∑ₖ cₖ 1_{Bₖ}`: a simple
  mark function on finitely many disjoint mark sets of finite intensity; `stepIntegral` its
  compensated integral `∑ₖ cₖ Ñ((a, b] × Bₖ)`.
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile db8abd248df007070000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.SimpleProfile--claude-auditor--2026-10-19T03_41_36Z.md`).
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile db8abd248df007070000000000000000 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.mk 7ffbe0fa1e9bfea20000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.SimpleProfile.mk--claude-auditor--2026-10-19T03_41_36Z.md`).
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.mk 7ffbe0fa1e9bfea20000000000000000 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.K 9b4a61383e0ec0dfd8b81da79be51aca by=claude-author -->
  Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.SimpleProfile.K--claude-auditor--2026-10-19T03_41_36Z.md`).
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.K 9b4a61383e0ec0dfd8b81da79be51aca by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.B a9783b721bb4b3c6417437f7afd3c436 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.SimpleProfile.B--claude-auditor--2026-10-19T03_41_36Z.md`).
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.B a9783b721bb4b3c6417437f7afd3c436 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.c 915f21eb2584394276af85b7fe38ed48 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.SimpleProfile.c--claude-auditor--2026-10-19T03_41_36Z.md`).
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.c 915f21eb2584394276af85b7fe38ed48 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.toFun 9fbaf9a86f4a4d8c4573d7561f7205fb by=claude-author -->
  Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.SimpleProfile.toFun--claude-auditor--2026-10-19T03_41_36Z.md`).
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.toFun 9fbaf9a86f4a4d8c4573d7561f7205fb by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.stepIntegral b3a2369982d5c4d3d39ab43903aa4b49 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.SimpleProfile.stepIntegral--claude-auditor--2026-10-19T03_41_36Z.md`).
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.stepIntegral b3a2369982d5c4d3d39ab43903aa4b49 by=claude-auditor -->
* `IsCompensatedProfile N f a b J`, `compensatedProfile N f a b`, `compensatedProfileRepr`: `J` is
  strongly measurable, square integrable and the `L²(P)` limit of the compensated step integrals
  over `(a, b]` of every sequence of simple profiles converging to `f` in `L²(ν)`; the compensated
  integral `∫_{(a,b]} ∫_E f dÑ` is a chosen such `J` (the branch `0` of the definition is taken
  only when there is none); the representative is a chosen `m`-strongly measurable version of it
  when one exists, and the compensated integral itself otherwise. For `f ∈ L²(ν)` simple
  approximants exist and the limit exists by the isometry and is unique up to null sets, so the
  value is the paper's integral. For a profile with no simple `L²(ν)` approximants the condition
  on `J` is vacuous: every strongly measurable square-integrable `J` satisfies the predicate, and
  the value is an unspecified chosen function of that kind, not `0`. The statements apply these to
  `L²(ν)` profiles over the filtration at `b`, where neither fallback is reached.
  <!-- def-review: LevyStochCalc.Poisson.IsCompensatedProfile 9612c1f8e6218bbc03021679f3cc3e42 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.IsCompensatedProfile--claude-auditor--2026-10-19T03_42_27Z.md`).
  <!-- def-review: LevyStochCalc.Poisson.IsCompensatedProfile 9612c1f8e6218bbc03021679f3cc3e42 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.compensatedProfile cff0d85731cf9f38b3f8b9aed2cb42f0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.compensatedProfile--claude-auditor--2026-10-19T03_41_36Z.md`).
  <!-- def-review: LevyStochCalc.Poisson.compensatedProfile cff0d85731cf9f38b3f8b9aed2cb42f0 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.compensatedProfileRepr 9bd6b74f67bde571dc0620a02937a90c by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/LevyStochCalc.Poisson.compensatedProfileRepr--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: LevyStochCalc.Poisson.compensatedProfileRepr 9bd6b74f67bde571dc0620a02937a90c by=claude-auditor -->

Verdict: faithful with representation choices; `L2IncrementStep` (with `.mk`, `I`) and
`HGridDrivers` (with `.mk`, `ℱ`, `τ`, `step`) broader, the paper's drivers being their instance
`levyL2GridDriversEnl`.

## Paper B: discrete tuples, candidates, the estimator and the true error (`APosteriori/CoupledFBSDEJ/`, `APosteriori/`)

* `HForwardData D` (constructor, fields `X`, `b`, `s`): a forward coordinate, square-integrable
  adapted states `Xₖ` and square-integrable `ℱᵢ`-measurable drift and integrand values `bᵢ`,
  `sᵢ ∈ H`; `HForwardData.sv` the integrand as an element of `lpMeas`; `HForwardData.IsScheme`
  the forward Euler step `X_{i+1} = Xᵢ + τ bᵢ + Iᵢ sᵢ` almost surely.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData c888562a397aee0c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData--claude-auditor--2026-10-19T03_43_02Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData c888562a397aee0c0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.mk 74cfc2b81bda768d0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.mk--claude-auditor--2026-10-19T03_43_03Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.mk 74cfc2b81bda768d0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.X bfe15ae43c1b84b635d9dc4662cd44a8 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.X--claude-auditor--2026-10-19T03_43_02Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.X bfe15ae43c1b84b635d9dc4662cd44a8 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.b a678ef0fb312b446c6e6fb786c5cddca by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.b--claude-auditor--2026-10-19T03_43_02Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.b a678ef0fb312b446c6e6fb786c5cddca by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.s a95e3bcc0d7752107439104044c050bd by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.s--claude-auditor--2026-10-19T03_43_03Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.s a95e3bcc0d7752107439104044c050bd by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.sv f1e8180fb970a6ccdff09389ebad743c by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.sv--claude-auditor--2026-10-19T03_43_03Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.sv f1e8180fb970a6ccdff09389ebad743c by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.IsScheme a815df85d0ab1024f847705548cb84f8 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.IsScheme--claude-auditor--2026-10-19T03_43_02Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.IsScheme a815df85d0ab1024f847705548cb84f8 by=claude-auditor -->
* `HBackwardData D` (constructor, fields `Y`, `Z`, `M`, `f`, `g`): a backward coordinate,
  square-integrable adapted `Yₖ`, `ℱᵢ`-measurable integrands `Zᵢ ∈ H`, a square-integrable
  adapted `M` with `M₀ = 0`, martingale increments orthogonal to every `Iᵢ U`, and driver and
  terminal values; `HBackwardData.Zv` the integrand in `lpMeas`; `HBackwardData.IsScheme`
  (constructor) `Y_{i+1} = Yᵢ − τ fᵢ + Iᵢ Zᵢ + (M_{i+1} − Mᵢ)` and `Y_N = g` almost surely:
  the backward Euler step with the Kunita–Watanabe remainder `ΔMᵢ`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData c888562a397aee0c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData--claude-auditor--2026-10-19T03_42_30Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData c888562a397aee0c0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.mk e41c7ef8681a048d0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.mk--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.mk e41c7ef8681a048d0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.Y cbc759904ff8198da8a4d2ce90259188 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.Y--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.Y cbc759904ff8198da8a4d2ce90259188 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.Z f9448ecd451a2107b62b82b1627717ae by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.Z--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.Z f9448ecd451a2107b62b82b1627717ae by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.M cbc759904ff8198d45805691a2a9f5c5 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.M--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.M cbc759904ff8198d45805691a2a9f5c5 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.f 3be598a5e42948aad5789d272f74f670 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.f--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.f 3be598a5e42948aad5789d272f74f670 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.g a52fe4902d11aa838851e9a1c90ce541 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.g--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.g a52fe4902d11aa838851e9a1c90ce541 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.Zv 47b8b3d10a43c069ef739b291d7d048c by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.Zv--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.Zv 47b8b3d10a43c069ef739b291d7d048c by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsScheme 8e5fad78835f274b0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsScheme 8e5fad78835f274b0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsScheme.mk 912f842a2fd422630000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme.mk--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsScheme.mk 912f842a2fd422630000000000000000 by=claude-auditor -->
* `HVecTuple D n m` (constructor, fields `fwd`, `bwd`): `n` forward and `m` backward coordinates
  over the same drivers; `HVecTuple.IsScheme` (constructor): every coordinate satisfies its Euler
  relation. Choices: at the drivers `levyL2GridDriversEnl` the integrand of the backward
  coordinate `c` is the pair `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)` of row `c` of `Z` and coordinate `c` of
  `U`, and the forward integrand of the coordinate `a` the pair (row `a` of `σ`, coordinate `a` of
  `h`): an isometric repackaging of `ℝ^{m×d} ⊕₂ L²(ν; ℝᵐ)` (`integrandCoordEquiv`). The martingale
  of a backward coordinate has `M₀ = 0`, `E[ΔMᵢ | ℱᵢ] = 0` and `E[ΔMᵢ · Iᵢ U] = 0` for every
  square-integrable `ℱᵢ`-measurable `U` (`HBackwardData`); over `levyL2GridDriversEnl` this is the
  admissibility of Definition 3.3 (`isAdmissible_iff`), since the step is local and the
  unconditional orthogonality to every `Iᵢ U` is then the conditional orthogonality to `ΔWᵢ` and to
  every `∫ a ΔÑᵢ`. The step `D.τ` is a field of the drivers; the statements take the drivers of
  step `T/N`, that of the grid `tᵢ = iT/N` at which `Follows` reads the coefficients.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple 02853f9d3b6e75680000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple--claude-auditor--2026-10-19T03_43_32Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple 02853f9d3b6e75680000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.mk cfc9856da4b508e60000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.mk--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.mk cfc9856da4b508e60000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.fwd d2491f42c948b59fdd1e46ec5dcf9f72 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.fwd--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.fwd d2491f42c948b59fdd1e46ec5dcf9f72 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.bwd 10794e8a64bd149a804047014ae28ee0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.bwd--claude-auditor--2026-10-19T03_43_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.bwd 10794e8a64bd149a804047014ae28ee0 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme 87fe96b42e7ea1640000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.IsScheme--claude-auditor--2026-10-19T03_43_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme 87fe96b42e7ea1640000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme.mk 45c88b14efddd3200000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.IsScheme.mk--claude-auditor--2026-10-19T03_43_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme.mk 45c88b14efddd3200000000000000000 by=claude-auditor -->
* `xAt`, `yAt`: the states `Xₖ ∈ ℝⁿ`, `Yₖ ∈ ℝᵐ`; `zuAt`: the integrand state
  `(Zᵢ, Uᵢ) ∈ ℝ^{m×d} ⊕₂ L²(ν; ℝᵐ)` whose coordinate `c` is the integrand of the backward
  coordinate `c`; `nodeState i = (Xᵢ, Yᵢ, Zᵢ, Uᵢ) ∈ H`, a point of `TupleH`, whose norm is the
  maximum of the channel norms. The norm enters through the laws: `Law Θᵢ ∈ P₂(TupleH)`, on which
  `w2P` is within a factor `2` of the paper's Hilbert-norm `W₂`; the statements with an exact
  constant use `w2H`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.xAt 15d9cbb6ae2f671a6bd6845b0038b32a by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.xAt--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.xAt 15d9cbb6ae2f671a6bd6845b0038b32a by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.yAt abb7b3e427222187451bd8ad184658d1 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.yAt--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.yAt abb7b3e427222187451bd8ad184658d1 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.zuAt dad172e49c1f5ea2e640886c317170f8 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.zuAt--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.zuAt dad172e49c1f5ea2e640886c317170f8 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.nodeState 075d5169acd54249fffff1b9062fe3a7 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.nodeState--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.nodeState 075d5169acd54249fffff1b9062fe3a7 by=claude-auditor -->
* `evalB`, `evalS`, `evalF`, `evalG`: `b`, `(σ_{a·}, h_a)`, `f` at `(tᵢ, Θᵢ, Law Θᵢ)` and
  `g(X_N, Law X_N)`, with `tᵢ = gridPt T N i` and the laws `lawP2` (of square-integrable node
  states, so never the junk `δ₀`); `HVecTuple.Follows` (constructor): the tuple's coefficient
  values are these. A tuple that solves the scheme and follows `C` satisfies the Euler steps
  (3.1)–(3.2) for `C` except their initial condition: an exact discrete solution also needs
  `X₀ = ξ₀`, and the step of the drivers to be that of the coefficient times, `τ = T/N`; the
  propositions add both (`DiscreteSolution`, or `X₀ = ξ₀` over `levyL2GridDriversEnl … hτ N`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalB ef6fb23f8deb1e5a04f0e0554bdba48f by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalB--claude-auditor--2026-10-19T03_43_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalB ef6fb23f8deb1e5a04f0e0554bdba48f by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalS faf457932757e4d6d21c05aaa963ad9d by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalS--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalS faf457932757e4d6d21c05aaa963ad9d by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalF ebc4dc6ceb82f33ab6785977b1edff47 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalF--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalF ebc4dc6ceb82f33ab6785977b1edff47 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalG 44bcf908d0638f28294b7ef4ae437b60 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalG--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalG 44bcf908d0638f28294b7ef4ae437b60 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Follows f3cf380e467350bf0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.Follows--claude-auditor--2026-10-19T03_43_32Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Follows f3cf380e467350bf0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Follows.mk 403190eda41353a60000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.Follows.mk--claude-auditor--2026-10-19T03_43_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Follows.mk 403190eda41353a60000000000000000 by=claude-auditor -->
* `HVecTuple.EvalMemLp` (constructor, fields `b`, `s`, `f`): `evalB i a`, `evalS i a` and
  `evalF i c` are square integrable at every node and coordinate, the coefficients along the node
  states in `L²`. For the grid sampling of a solution it is what makes the auxiliary tuple of
  (B:eq:auxcont) a candidate (`auxSampled`); `lem_freezing_error` asserts it under `ω(τ) < ∞`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.EvalMemLp f3cf380e467350bf0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.EvalMemLp--claude-auditor--2026-10-19T23_45_18Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.EvalMemLp f3cf380e467350bf0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.EvalMemLp.mk c98d1bdbc75377a80000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.EvalMemLp.mk--claude-auditor--2026-10-19T23_45_21Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.EvalMemLp.mk c98d1bdbc75377a80000000000000000 by=claude-auditor -->
* `gridPt T N i = i T / N`: the node `tᵢ` of the uniform grid.
  <!-- def-review: APosteriori.gridPt ec0979baedac5e59e16cf05cacc9e0f7 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.gridPt--claude-auditor--2026-10-19T03_41_41Z.md`).
  <!-- def-review: APosteriori.gridPt ec0979baedac5e59e16cf05cacc9e0f7 by=claude-auditor -->
* `HVecCand D n m` (constructor, fields `X`, `Y`, `Z`, `M`): a candidate of the estimator `Eπ`:
  adapted square-integrable states, square-integrable `ℱᵢ`-measurable integrands, and on every
  backward coordinate a square-integrable adapted `M` with `M₀ = 0`, `E[ΔMᵢ | ℱᵢ] = 0` and
  `E[ΔMᵢ · Iᵢ U] = 0` for every square-integrable `ℱᵢ`-measurable `U`: the class `𝒮_π`. As for
  `HVecTuple`, at the drivers `levyL2GridDriversEnl` the integrand of the coordinate `c` is
  `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)`, an isometric repackaging of `(Zᵢ, Uᵢ)`, and the conditions on `M`
  are the admissibility of Definition 3.3 (`isAdmissible_iff`, through the locality of the step).
  `HVecTuple.cand` is the candidate of a tuple, `HVecCand.toTuple` the tuple of a candidate with
  zero coefficient values (used only to read the coefficients along the candidate's node states).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand 02853f9d3b6e75680000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand 02853f9d3b6e75680000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.mk f864c3b06c4303f10000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.mk--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.mk f864c3b06c4303f10000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.X a576a6a6d4f0fcbf1aeb8cd1d1206fcd by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.X--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.X a576a6a6d4f0fcbf1aeb8cd1d1206fcd by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Y 0c800876d85cbd991c061749d41d9738 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.Y--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Y 0c800876d85cbd991c061749d41d9738 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Z 25fb4d37400a3066c71500cd0a83b8fb by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.Z--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Z 25fb4d37400a3066c71500cd0a83b8fb by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.M 0c800876d85cbd99c3ce79b385062211 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.M--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.M 0c800876d85cbd99c3ce79b385062211 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.cand 65c8b82ab27a9260841786692b24b694 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.cand--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.cand 65c8b82ab27a9260841786692b24b694 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.toTuple 525c8cb32cec566a3653a96cb3fb17e0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.toTuple--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.toTuple 525c8cb32cec566a3653a96cb3fb17e0 by=claude-auditor -->
* `HVecCand.resX`, `HVecCand.resY`: the cumulative residual paths of Definition 3.9,
  `Cˣᵢ = X_{i+1} − X₀ − ∑_{j≤i} (b_j τ + I_j (σ, h)_j)` and
  `Cʸᵢ = Y_{i+1} − Y₀ + ∑_{j≤i} (f_j τ − I_j (Z_j, U_j)) − M_{i+1}`, the coefficients read at
  the candidate's node states and laws.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resX 7bfc442b11258b5fefb1e554f1ccef9d by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.resX--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resX 7bfc442b11258b5fefb1e554f1ccef9d by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resY a63f5516ec921c61ddaa6afbffb0eba8 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.resY--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resY a63f5516ec921c61ddaa6afbffb0eba8 by=claude-auditor -->
* `HVecCand.Epi C T ξ₀ = E|X₀ − ξ₀|² + E|Y_N − g(X_N, Law X_N)|² + maxᵢ E|Cˣᵢ|² + maxᵢ E|Cʸᵢ|²`
  (Definition 3.9) and `HVecCand.Dpi Θ Θ' = maxₖ E|δXₖ|² + maxₖ E|δYₖ|²
  + ∑ᵢ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|²` (Definition 3.10), each squared Euclidean norm the sum over
  the coordinates and `‖·‖` on `ℝᵈ ⊕₂ L²(ν)` giving `|δZᵢ|²_F + ‖δUᵢ‖²_{L²(ν)}`. The maxima of `Eπ`
  run over `i < N`, those of `Dπ` over the nodes `k ≤ N`, as printed. Choices: `τ` is the step
  `D.τ` of the drivers and the coefficients are read at `tᵢ = iT/N`, the same grid for the drivers
  of step `T/N` that the statements take; the laws are `lawP2` of square-integrable node states and
  of `X_N`, so the junk `δ₀` of `lawP2` is not reached; the increments of the coefficient values
  are `HGridDrivers.incr`, whose `0` branch the hypotheses of the general theorems (the joint
  measurability and the node bound of Assumption 2.3) exclude.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi a7f7ee61e5ea851a63d6b8aed4cc89c4 by=claude-author source=B:def:Epi@e11b8fe2d2979a9d09203fbdd6de9c0403120bfaa1df43bc483beeb135ad6790 source=B:eq:intro-epi@10c9dd5914fe8814a48cc8b899a1f229137650fc79cd4b0a35260240f7fe9802 -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.Epi--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi a7f7ee61e5ea851a63d6b8aed4cc89c4 by=claude-auditor source=B:def:Epi@e11b8fe2d2979a9d09203fbdd6de9c0403120bfaa1df43bc483beeb135ad6790 source=B:eq:intro-epi@10c9dd5914fe8814a48cc8b899a1f229137650fc79cd4b0a35260240f7fe9802 -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Dpi 6bf4d69a3da6b15ac324193278c37387 by=claude-author source=B:eq:Dpi@586d9834f92e22a5edf4779a533f43e1abef92f907ab216c7cd262ac7f813505 -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.Dpi--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Dpi 6bf4d69a3da6b15ac324193278c37387 by=claude-auditor source=B:eq:Dpi@586d9834f92e22a5edf4779a533f43e1abef92f907ab216c7cd262ac7f813505 -->

Verdict: faithful with representation choices (the integrands as pairs in `ℝᵈ ⊕₂ L²(ν)`, the
admissibility of `M` as orthogonality to the steps, the step `D.τ`, the conventions of `lawP2` and
`incr`).

## Paper B: the coordinates of the integrand space (`APosteriori/TupleCoords.lean`)

* `lpCoord ν k u = (e ↦ u(e)_k)`; `lpPiIsometry`/`lpPiEquiv`: `u ↦ (u_k)_k`,
  `L²(ν; ℝ^ι) ≃ₗᵢ (L²(ν))^{⊕₂ ι}`; `rowsEquiv`: `z ↦ (z_{k·})_k`, `ℝ^{ι×κ} ≃ₗᵢ (ℝ^κ)^{⊕₂ ι}` for
  the Frobenius norm; `piLpZip`: `(a, b) ↦ (aᵢ, bᵢ)ᵢ`; `integrandCoordEquiv`:
  `(z, u) ↦ (z_{k·}, u_k)_k`, the integrand of the whole tuple split into the integrands of its
  coordinates. All are the canonical coordinate isometries.
  <!-- def-review: APosteriori.lpCoord 0d22b3b9ab737a32be296243ffb78dcd by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.lpCoord--claude-auditor--2026-10-19T03_42_13Z.md`).
  <!-- def-review: APosteriori.lpCoord 0d22b3b9ab737a32be296243ffb78dcd by=claude-auditor -->
  <!-- def-review: APosteriori.lpPiIsometry 39214b8521a916e09688a31a4ec6be13 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.lpPiIsometry--claude-auditor--2026-10-19T03_42_13Z.md`).
  <!-- def-review: APosteriori.lpPiIsometry 39214b8521a916e09688a31a4ec6be13 by=claude-auditor -->
  <!-- def-review: APosteriori.lpPiEquiv cea84981548e82b0dcef5d5d9ce63c27 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.lpPiEquiv--claude-auditor--2026-10-19T03_42_13Z.md`).
  <!-- def-review: APosteriori.lpPiEquiv cea84981548e82b0dcef5d5d9ce63c27 by=claude-auditor -->
  <!-- def-review: APosteriori.rowsEquiv b18f5cd8bce4b702ccda6baa3c81b781 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.rowsEquiv--claude-auditor--2026-10-19T03_42_13Z.md`).
  <!-- def-review: APosteriori.rowsEquiv b18f5cd8bce4b702ccda6baa3c81b781 by=claude-auditor -->
  <!-- def-review: APosteriori.piLpZip 7a1a4aff50813c8ebac9f17f46a585df by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.piLpZip--claude-auditor--2026-10-19T03_42_13Z.md`).
  <!-- def-review: APosteriori.piLpZip 7a1a4aff50813c8ebac9f17f46a585df by=claude-auditor -->
  <!-- def-review: APosteriori.integrandCoordEquiv e350ef2c46abe1619a407bdee371b136 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.integrandCoordEquiv--claude-auditor--2026-10-19T03_41_47Z.md`).
  <!-- def-review: APosteriori.integrandCoordEquiv e350ef2c46abe1619a407bdee371b136 by=claude-auditor -->

## Paper B: the linear benchmark of §8.1.1 (`APosteriori/Benchmark.lean`)

* `kerPerpProj G`: the orthogonal projection of `ℝⁿ` onto `(ker G)^⊥`, which is `G⁺G` for the
  Moore–Penrose pseudoinverse `G⁺`.
  <!-- def-review: APosteriori.kerPerpProj f9a7e6341a9f116bcc874ba864a96399 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.kerPerpProj--claude-auditor--2026-10-19T03_41_54Z.md`).
  <!-- def-review: APosteriori.kerPerpProj f9a7e6341a9f116bcc874ba864a96399 by=claude-auditor -->
* `benchCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀`: `b = ā G⁺G m_X(μ) − β₁ Gᵀ y`, `σ = σ₀ − β₁ Gᵀ z`,
  `h = h₀ − β₁ Gᵀ u`, `f = β₂ G x + c̄ G m_X(μ)`, `g(x, ρ) = G x + Ḡ G 𝔟(ρ)`, with `m_X(μ)` the
  state mean of the tuple law (`tupleMean`) and `𝔟(ρ)` the barycentre; `Gᵀ` is the adjoint of
  `GX`, `GZ`, `GU`. This is the benchmark of §8.1.1 entry by entry, with `G*` read as `Gᵀ`.
  <!-- def-review: APosteriori.benchCoeffs b488f235b1b4b5d3609884ab063da8cf by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.benchCoeffs--claude-auditor--2026-10-19T03_41_35Z.md`).
  <!-- def-review: APosteriori.benchCoeffs b488f235b1b4b5d3609884ab063da8cf by=claude-auditor -->

## Paper B: the inventory benchmark of §8.2.4 (`APosteriori/BenchmarkInventory.lean`)

* `inventoryCoeffs ν κ ā R Q Q̄ Q_T Q̄_T σ₀ h₀`: on `H = ℝⁿ × ℝⁿ × ℝ^{n×d} × L²(ν; ℝⁿ)`,
  `b = −κ x − ā m_X(μ) − R⁻¹ y`, `σ = σ₀`, `h = h₀`,
  `f = −κ y − ā m_Y(μ) + Q (x − m_X(μ)) + Q̄ m_X(μ)`, `g(x, ρ) = Q_T (x − 𝔟(ρ)) + Q̄_T 𝔟(ρ)`,
  with `m_X`, `m_Y` the state and value means of the tuple law and `𝔟` the barycentre. With
  `−dY = f dt − Z dW − U dÑ` this is the printed Hamiltonian system of §8.2.4 coordinate by
  coordinate (`m_t = 𝔼X_t`, the backward mean term `−ā 𝔼Y_t`); the
  paper's benchmark is `n = d = 1`. The scalars act on every coordinate alike.
  <!-- def-review: APosteriori.inventoryCoeffs 7a75e8b453f437b1fbc35733654f1151 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.inventoryCoeffs--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: APosteriori.inventoryCoeffs 7a75e8b453f437b1fbc35733654f1151 by=claude-auditor -->

## Paper B: training batches and empirical laws (`APosteriori/Law/Empirical.lean`, `APosteriori/TrainingBatch.lean`)

* `empiricalMeasure x = (1/B) ∑_b δ_{x_b}`; `P2.empirical x`: the same as an element of `P₂(E)`
  (for `B ≥ 1`).
  <!-- def-review: APosteriori.Law.empiricalMeasure 9aa984bd2a26c30a5397c48a2bf328b4 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.empiricalMeasure--claude-auditor--2026-10-19T04_00_02Z.md`).
  <!-- def-review: APosteriori.Law.empiricalMeasure 9aa984bd2a26c30a5397c48a2bf328b4 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.Law.P2.empirical 5b2e21012646f2a698c43ffe2f0cf008 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2.empirical--claude-auditor--2026-10-19T04_00_02Z.md`).
  <!-- def-review: MVFBSDEJ.Law.P2.empirical 5b2e21012646f2a698c43ffe2f0cf008 by=claude-auditor -->
* `TrainBatch Ω ν B N n m d` (constructor, fields `X`, `Y`, `Z`, `incr`): `B` particles with states,
  integrands `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)` and realised increments `w ↦ I^{(b)}_i w`, all
  functions of the sample point. No law, linearity or measurability is imposed on the
  increments, so statements over `TrainBatch` are pathwise and hold in particular for the
  simulated Brownian and compensated Poisson increments of §8.2.1.
  <!-- def-review: APosteriori.TrainBatch 20bde4b5641d2b320000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch--claude-auditor--2026-10-19T04_02_33Z.md`).
  <!-- def-review: APosteriori.TrainBatch 20bde4b5641d2b320000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.mk 7f2be96687ba043c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.mk--claude-auditor--2026-10-19T04_05_15Z.md`).
  <!-- def-review: APosteriori.TrainBatch.mk 7f2be96687ba043c0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.X 3b6d25f497b5bdda88556175375f3d22 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.X--claude-auditor--2026-10-19T04_03_06Z.md`).
  <!-- def-review: APosteriori.TrainBatch.X 3b6d25f497b5bdda88556175375f3d22 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.Y 8d6ab93069fa32a0b4c43cd957d5f9c9 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.Y--claude-auditor--2026-10-19T04_03_20Z.md`).
  <!-- def-review: APosteriori.TrainBatch.Y 8d6ab93069fa32a0b4c43cd957d5f9c9 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.Z f6a1393b9b284744b699fc32525c4e0b by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.Z--claude-auditor--2026-10-19T04_03_25Z.md`).
  <!-- def-review: APosteriori.TrainBatch.Z f6a1393b9b284744b699fc32525c4e0b by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.incr 111ba1076d66485104dc82685b3a47fe by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.incr--claude-auditor--2026-10-19T04_04_21Z.md`).
  <!-- def-review: APosteriori.TrainBatch.incr 111ba1076d66485104dc82685b3a47fe by=claude-auditor -->
* `xAt`, `nodeState`: the particle's forward state and node state `Θ^{(b)}_i ∈ H`; `lawHat i`:
  the same-batch empirical tuple law `μ̂ᵢ = (1/B) ∑_b δ_{Θ^{(b)}_i}`; `lawHatT`: the empirical
  terminal law `ρ̂_N = (1/B) ∑_b δ_{X^{(b)}_N}`.
  <!-- def-review: APosteriori.TrainBatch.xAt a3c03fc41743133c03f4a9c511ea9366 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.xAt--claude-auditor--2026-10-19T04_05_53Z.md`).
  <!-- def-review: APosteriori.TrainBatch.xAt a3c03fc41743133c03f4a9c511ea9366 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.nodeState 5a4bfb6723ec99ee376ca73b677c0266 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.nodeState--claude-auditor--2026-10-19T04_05_20Z.md`).
  <!-- def-review: APosteriori.TrainBatch.nodeState 5a4bfb6723ec99ee376ca73b677c0266 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.lawHat b5f0b6b6fd4b1279ad2fdab6345e84e1 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.lawHat--claude-auditor--2026-10-19T04_04_25Z.md`).
  <!-- def-review: APosteriori.TrainBatch.lawHat b5f0b6b6fd4b1279ad2fdab6345e84e1 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.lawHatT b345bbfb2528c7c6633d13c91d75aa86 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.lawHatT--claude-auditor--2026-10-19T04_04_37Z.md`).
  <!-- def-review: APosteriori.TrainBatch.lawHatT b345bbfb2528c7c6633d13c91d75aa86 by=claude-auditor -->
* `drift`, `fwdIntegrand`, `driver`, `terminal`: `b`, `(σ_{a·}, h_a)`, `f` at
  `(tᵢ, Θ^{(b)}_i, μ̂ᵢ)` and `g(X^{(b)}_N, ρ̂_N)`.
  <!-- def-review: APosteriori.TrainBatch.drift 231f6d3ae9d4107a11ed81a8f6a781e4 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.drift--claude-auditor--2026-10-19T04_03_40Z.md`).
  <!-- def-review: APosteriori.TrainBatch.drift 231f6d3ae9d4107a11ed81a8f6a781e4 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.fwdIntegrand cb41d99394a158833d964cdae061b899 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.fwdIntegrand--claude-auditor--2026-10-19T04_04_17Z.md`).
  <!-- def-review: APosteriori.TrainBatch.fwdIntegrand cb41d99394a158833d964cdae061b899 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.driver 1275ab6da93c29cdf4ec31f53db21539 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.driver--claude-auditor--2026-10-19T04_03_52Z.md`).
  <!-- def-review: APosteriori.TrainBatch.driver 1275ab6da93c29cdf4ec31f53db21539 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.terminal 152b9dc6b9b5868a1bce1479be0393a0 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.terminal--claude-auditor--2026-10-19T04_05_42Z.md`).
  <!-- def-review: APosteriori.TrainBatch.terminal 152b9dc6b9b5868a1bce1479be0393a0 by=claude-auditor -->
* `defect`: `ρ^{(b)}_{c,i} = Y_{c,i+1} − Y_{c,i} + f_c τ − Iᵢ (Z_{c·,i}, U_{c,i})`; `mismatch`:
  `e^{(b)}_c = Y_{c,N} − g_c`; `resX`, `resY`: the cumulative residual paths of Definition 3.9 at
  the same-batch laws, with no orthogonal martingale.
  <!-- def-review: APosteriori.TrainBatch.defect 1275ab6da93c29cd9ad5437a651e1a51 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.defect--claude-auditor--2026-10-19T04_03_35Z.md`).
  <!-- def-review: APosteriori.TrainBatch.defect 1275ab6da93c29cd9ad5437a651e1a51 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.mismatch 152b9dc6b9b5868a0b9c1720e7252efd by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.mismatch--claude-auditor--2026-10-19T04_05_06Z.md`).
  <!-- def-review: APosteriori.TrainBatch.mismatch 152b9dc6b9b5868a0b9c1720e7252efd by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.resX 231f6d3ae9d4107ac70711b78b2ef1a7 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.resX--claude-auditor--2026-10-19T04_05_25Z.md`).
  <!-- def-review: APosteriori.TrainBatch.resX 231f6d3ae9d4107ac70711b78b2ef1a7 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.resY 1275ab6da93c29cd925ccd0771570010 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.resY--claude-auditor--2026-10-19T04_05_31Z.md`).
  <!-- def-review: APosteriori.TrainBatch.resY 1275ab6da93c29cd925ccd0771570010 by=claude-auditor -->
* `loss = (1/B) ∑_b (E|e^{(b)}|² + τ⁻¹ ∑ᵢ E|ρ^{(b)}_i|²)`; `estimator = (1/B) ∑_b (E|X^{(b)}_0 −
  ξ^{(b)}_0|² + E|e^{(b)}|²) + maxᵢ (1/B) ∑_b E|Cˣᵢ|² + maxᵢ (1/B) ∑_b E|Cʸᵢ|²`, expectations as
  `[0, ∞]`-valued integrals; `IsForwardSimulated` (constructor): `X^{(b)}_0 = ξ^{(b)}_0` and the
  forward step at the same-batch laws, pointwise. The loss and the estimator are those of
  §8.2.1, the batch average over the particles standing for the expectation.
  <!-- def-review: APosteriori.TrainBatch.loss f1f8942aed68ab2e5f2013ce06cc5524 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.loss--claude-auditor--2026-10-19T04_04_52Z.md`).
  <!-- def-review: APosteriori.TrainBatch.loss f1f8942aed68ab2e5f2013ce06cc5524 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.estimator 3e960ac35210e4e305c01fea95192647 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.estimator--claude-auditor--2026-10-19T04_04_07Z.md`).
  <!-- def-review: APosteriori.TrainBatch.estimator 3e960ac35210e4e305c01fea95192647 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.IsForwardSimulated 7eac267cadc62ede0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.IsForwardSimulated--claude-auditor--2026-10-19T04_02_48Z.md`).
  <!-- def-review: APosteriori.TrainBatch.IsForwardSimulated 7eac267cadc62ede0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.IsForwardSimulated.mk 5a9f872969009d920000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.IsForwardSimulated.mk--claude-auditor--2026-10-19T04_02_53Z.md`).
  <!-- def-review: APosteriori.TrainBatch.IsForwardSimulated.mk 5a9f872969009d920000000000000000 by=claude-auditor -->

## Paper B: the dissipation matrix of Remark D.3 (`PaperSpec/B/AppD.lean`)

* `fulllawDissipation β₁ β₂ ν(E) c_G λ_X λ_Y λ_Z λ_U`: the printed `4 × 4` matrix entry by entry,
  rows and columns ordered `(δX̄, δȲ, δZ̄, δŪ)`, `√c_G` the real square root.
  <!-- def-review: APosteriori.PaperSpec.fulllawDissipation f49a0a0ee8d31503b11ee67b5d04a5ca by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.fulllawDissipation--claude-auditor--2026-10-19T03_44_03Z.md`).
  <!-- def-review: APosteriori.PaperSpec.fulllawDissipation f49a0a0ee8d31503b11ee67b5d04a5ca by=claude-auditor -->

## Paper B: the infinite-activity mark space of §8.1.5 (`APosteriori/BenchmarkInfActivity.lean`, `APosteriori/CutoffCompletion.lean`)

* `nuInf Λ`: Lebesgue measure on `(0, 1]` with density `Λ / e²` (as `ENNReal.ofReal`), a measure on
  `ℝ` carried by `(0, 1]`: the paper's `ν(de) = Λ e⁻² de` on `E = (0, 1]`. For `Λ ≥ 0` the density
  is the printed one.
  <!-- def-review: APosteriori.nuInf be495e9c036cce7ad36de0d0a32c6f47 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.nuInf--claude-auditor--2026-10-19T03_51_38Z.md`).
  <!-- def-review: APosteriori.nuInf be495e9c036cce7ad36de0d0a32c6f47 by=claude-auditor -->
* `cosBasis j e`: `1` for `j = 0`, `√2 cos(jπe)` otherwise: the orthonormal cosine basis `φⱼ` of
  `L²([0, 1], de)` of §8.1.4.
  <!-- def-review: APosteriori.cosBasis d8a1e1d3a7fab713676e78c941d8a7db by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.cosBasis--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: APosteriori.cosBasis d8a1e1d3a7fab713676e78c941d8a7db by=claude-auditor -->
* `weightedFeature j e = e φⱼ(e)`: the weighted features `qⱼ` of §8.1.5.
  <!-- def-review: APosteriori.weightedFeature d8a1e1d3a7fab713e931fe0acb2b2211 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.weightedFeature--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: APosteriori.weightedFeature d8a1e1d3a7fab713e931fe0acb2b2211 by=claude-auditor -->
* `markGram ν s J = (∫_s qⱼ qₖ dν)_{j,k<J}`: the Gram matrix of the first `J` features on the
  mark set `s`. At `s = (0, η]` it is the small-jump covariance `Σ(η)` of §8.1.5 ("the small-jump
  channel `(0, η]` contributes the closed-form covariance `Σ(η)` on `V_J`"), at `s = (η, ∞)` the
  large-jump Gram, at `s = ℝ` the Gram of the full measure.
  <!-- def-review: APosteriori.markGram 9027336d937ccd124a5b32a607aa86c1 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.markGram--claude-auditor--2026-10-19T04_00_02Z.md`).
  <!-- def-review: APosteriori.markGram 9027336d937ccd124a5b32a607aa86c1 by=claude-auditor -->

## Paper B: the full-tuple-law variant of §8.1.2 (`APosteriori/BenchmarkFullTuple.lean`)

* `markIntegral ν u = ∫_E u dν` on `L²(ν; F)` for a finite `ν`, a continuous linear map.
  <!-- def-review: APosteriori.markIntegral 1c33f283069e517ef354a63a87746899 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.markIntegral--claude-auditor--2026-10-19T03_43_53Z.md`).
  <!-- def-review: APosteriori.markIntegral 1c33f283069e517ef354a63a87746899 by=claude-auditor -->
* `matOneEquiv`: the identification of `ℝ^{1×1}` with `ℝ¹`, a `1 × 1` matrix sent to its entry.
  <!-- def-review: APosteriori.matOneEquiv b2dca3f3b88d14b3c08017224fc88cdd by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.matOneEquiv--claude-auditor--2026-10-19T03_43_59Z.md`).
  <!-- def-review: APosteriori.matOneEquiv b2dca3f3b88d14b3c08017224fc88cdd by=claude-auditor -->
* `correctedFullTupleStat ν λ_X λ_Y λ_Z λ_U (x, y, z, u) = λ_X x + λ_Y y + λ_Z z + λ_U ∫_E u dν`: the
  printed linear statistic, so that `𝔪(μ) = correctedFullTupleStat (mean of μ)` is
  `λ_X 𝔼X + λ_Y 𝔼Y + λ_Z 𝔼Z + λ_U 𝔼∫_E U dν` along `μ = Law(Θ)`.
  <!-- def-review: APosteriori.correctedFullTupleStat d3e7acf94eaaf88163c608c3fa3d1c45 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.correctedFullTupleStat--claude-auditor--2026-10-19T03_43_47Z.md`).
  <!-- def-review: APosteriori.correctedFullTupleStat d3e7acf94eaaf88163c608c3fa3d1c45 by=claude-auditor -->
* `correctedFullTupleCoeffs ν β₁ β₂ λ_X λ_Y λ_Z λ_U σ₀ h₀`: `b = 𝔪(μ) − β₁ y`, `σ = σ₀ − β₁ z`,
  `h = h₀ − β₁ u`, `f = β₂ x`, `g(x, ρ) = x`, the scalar system `n = m = d = 1`, `G = 1`, of
  §8.1.2 with every coefficient as printed; the statistic enters the drift only. The mark space is
  any finite measure space; the paper's single mark is `ν = δ` with `ν(E) = 1`, where
  `∫_E u dν = ν(E) u`. The word "corrected" in this name and in `correctedFullTupleStat` has no
  meaning in the paper: this is the printed §8.1.2 system.
  <!-- def-review: APosteriori.correctedFullTupleCoeffs 06241a8c6675b17a884f80267f2ff131 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.correctedFullTupleCoeffs--claude-auditor--2026-10-19T03_43_42Z.md`).
  <!-- def-review: APosteriori.correctedFullTupleCoeffs 06241a8c6675b17a884f80267f2ff131 by=claude-auditor -->

Verdict: faithful.

## Paper B: the plug-in estimator of Proposition C.2 (`APosteriori/HVecPlugIn.lean`, `APosteriori/HVecPlugInBridge.lean`)

* `HVecTuple.evalAtB`, `evalAtS`, `evalAtF`: the coefficients `b`, `(σ_{a·}, h_a)`, `f` at the
  node `tᵢ = iT/N`, read along the node state `Θᵢ = (Xᵢ, Yᵢ, Zᵢ, Uᵢ)` at the law `ϱᵢ` in place
  of `Law Θᵢ`, coordinatewise; `evalAtG`: `g(X_N, ρ)` with `ρ` in place of `Law X_N`. At
  `ϱ = Law Θ`, `ρ = Law X_N` they are `evalB`, `evalS`, `evalF`, `evalG` (definitionally:
  `Θ.evalB C T = Θ.evalAtB C T Θ.lawFlow` holds by `rfl`, and likewise for the other three).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtB 5285b2e2872a826aff6ee342315ba49b by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalAtB--claude-auditor--2026-10-19T03_45_06Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtB 5285b2e2872a826aff6ee342315ba49b by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtS 166b20c712a3f90265ee11592a2b3c62 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalAtS--claude-auditor--2026-10-19T03_45_22Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtS 166b20c712a3f90265ee11592a2b3c62 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtF 5252c761f90c6a91af4750fafc810a92 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalAtF--claude-auditor--2026-10-19T03_45_11Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtF 5252c761f90c6a91af4750fafc810a92 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtG 6025bc6dd2413f88fd05f477801544fb by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalAtG--claude-auditor--2026-10-19T03_45_16Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtG 6025bc6dd2413f88fd05f477801544fb by=claude-auditor -->
* `HVecCand.resXAt`, `HVecCand.resYAt`: the cumulative residual paths of Definition 3.9 with the
  coefficients read at `ϱ`, `Cˣᵢ(ϱ) = X_{i+1} − X₀ − ∑_{j≤i} (b(t_j, Θ_j, ϱ_j) τ + I_j (σ, h)(t_j,
  Θ_j, ϱ_j))` and `Cʸᵢ(ϱ) = Y_{i+1} − Y₀ + ∑_{j≤i} (f(t_j, Θ_j, ϱ_j) τ − I_j (Z_j, U_j)) −
  M_{i+1}`; the same expressions as `resX`, `resY` with `evalAt*` for `eval*`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resXAt f33f370d28f17442026cb5e086218849 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.resXAt--claude-auditor--2026-10-19T03_44_55Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resXAt f33f370d28f17442026cb5e086218849 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resYAt 968a215001062602e91339b3a09bd556 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.resYAt--claude-auditor--2026-10-19T03_45_01Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resYAt 968a215001062602e91339b3a09bd556 by=claude-auditor -->
* `HVecCand.EpiPlug C T ξ₀ ϱ ρ = E|X₀ − ξ₀|² + E|Y_N − g(X_N, ρ)|² + maxᵢ E|Cˣᵢ(ϱ)|²
  + maxᵢ E|Cʸᵢ(ϱ)|²`: the estimator of Definition 3.9 with the law flow replaced as printed; at the
  candidate's laws it is `Epi` (`EpiPlug_lawFlow`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.EpiPlug bc771bf150222c6d03d370f8249cef71 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.EpiPlug--claude-auditor--2026-10-19T03_44_42Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.EpiPlug bc771bf150222c6d03d370f8249cef71 by=claude-auditor -->

## Paper B: the standing assumptions and the discrete objects (Definition 2.1, Assumptions 2.2–2.5, Convention 3.1, Definitions 3.3, 3.9, 3.10)

* `Convention31 ℱ P T N G L β₁ β₂ C`, with constructor and fields `lipschitz`, `monotone`: at
  every node `t_i = i T / N`, `i < N`, the interior bound of Assumption 2.3 (`LipInteriorAt`, with
  the constant `L`) and the interior inequality of Assumption 2.5 (`Mono27At`, with `G`, `β₁`,
  `β₂`) hold. The `dt`-a.e. conditions of Assumptions 2.3 and 2.5 constrain no single time; the
  convention imposes their interior parts at the grid nodes. That the hypotheses hold at every `t`
  for concrete coefficients is a property of examples, not part of the definition. The convention
  (`body.tex:361–370`) requires "the relevant inequalities at every grid node, with constants
  uniform in the grid": the relevant inequalities are the interior bounds of Assumptions 2.3 and
  2.5, and the constants at the nodes are theirs (`L`, and `G, β₁, β₂`). As a definition
  `Convention31` takes these constants as parameters; every statement that assumes it passes the
  `L` of its `Assumption23` and the `G, β₁, β₂` of its `Assumption25`, fixed before the grid, so
  one set serves every `N`. Remark 3.2 reads the convention the same way (its nodewise
  representative keeps `β₁, β₂` and meets the interior inequality with equality, and
  `L̂ = max{L, β₁‖G‖, β₂‖G‖}` replaces `L` in "all subsequent constants and mesh restrictions", so
  one `L̂` serves the `dt`-a.e. bound and the nodes); and the discrete theorems list their
  constants as depending on `L, T, ‖G‖, c_G, α, β₁, β₂` and the rank case only, a list that a
  reading with separate node constants would have to extend. A model whose node bound holds with
  another constant `L'` satisfies the convention with `max(L, L')`, as both Lipschitz bounds are
  monotone in the constant. Separate node coercivities `β₁', β₂'` are not covered: they are not the
  printed reading, and their coordinatewise minimum with `β₁, β₂` need not be admissible.
  <!-- def-review: APosteriori.Spec.Convention31 87d0979b1fd4e9510000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.Spec.Convention31--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: APosteriori.Spec.Convention31 87d0979b1fd4e9510000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.Spec.Convention31.mk ee8644dc6f0848af0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.Spec.Convention31.mk--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: APosteriori.Spec.Convention31.mk ee8644dc6f0848af0000000000000000 by=claude-auditor -->

Verdict: faithful, with the reading of the node constants recorded above.

## Paper B: the perturbed scheme of Proposition 3.5 (`CoupledFBSDEJ/HGridPertHalves.lean`, `CoupledFBSDEJ/HGridVectorStabilityPert.lean`)

* `HFwdPert D`, with constructor and fields `χ`, `γ`: the forward defects of one forward
  coordinate, a real drift defect `χᵢ` and an `H`-valued integrand defect `γᵢ`, square
  integrable and `ℱ_{tᵢ}`-measurable. For the coordinate `a` at a Lévy driver `γᵢ` is the pair
  (row `a` of the paper's `γᵢ`, coordinate `a` of `ηᵢ`), so `∑ₐ E‖γ_{a,i}‖² = E|γᵢ|²_F + E‖ηᵢ‖²`.
  `HFwdPert.γv i`: `γᵢ` as an element of `L²(Ω, ℱ_{tᵢ}; H)`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert c888562a397aee0c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert c888562a397aee0c0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.mk f4f1162b941e29520000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert.mk--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.mk f4f1162b941e29520000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.χ e832532f4a18614649d06d0fffd812ac by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert.χ--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.χ e832532f4a18614649d06d0fffd812ac by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.γ 09e3adae16f84d86bf193a5e86d0be75 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert.γ--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.γ 09e3adae16f84d86bf193a5e86d0be75 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.γv f908524404a96b94c2e3650b3cefd64b by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert.γv--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.γv f908524404a96b94c2e3650b3cefd64b by=claude-auditor -->
* `HBwdPert D`, with constructor and fields `φ`, `ζ`: the backward defects of one backward
  coordinate, a real driver defect `φᵢ`, square integrable and `ℱ_{tᵢ}`-measurable, and a real
  terminal defect `ζ`, square integrable and measurable at the last node, `ℱ_T`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert fe50821f42db3fce0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBwdPert--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert fe50821f42db3fce0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.mk d9d04b88af2ef6e00000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HBwdPert.mk--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.mk d9d04b88af2ef6e00000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.φ ad5ff9df284ed0aac1cb87b8df3dd256 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HBwdPert.φ--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.φ ad5ff9df284ed0aac1cb87b8df3dd256 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.ζ 7c14415b270d9e19697a9a7562f17a90 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HBwdPert.ζ--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.ζ 7c14415b270d9e19697a9a7562f17a90 by=claude-auditor -->
* `HVecPert D n m`, with constructor and fields `fwd`, `bwd`: forward defects for each of the
  `n` forward coordinates and backward defects for each of the `m` backward coordinates, the
  paper's data `(χ, γ, η, φ, ζ)` coordinatewise. (Its inductive hash is that of `HVecTuple`, a
  structure of the same shape; the field types are in the hashes of `fwd`, `bwd`.)
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert 02853f9d3b6e75680000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecPert--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert 02853f9d3b6e75680000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.mk 5aa39724ad51f12c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.mk--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.mk 5aa39724ad51f12c0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.fwd 44075707cb358c65fe90da7e2cceca16 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.fwd--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.fwd 44075707cb358c65fe90da7e2cceca16 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.bwd e607267b7e21aaf58808cf38d4c63bbb by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.bwd--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.bwd e607267b7e21aaf58808cf38d4c63bbb by=claude-auditor -->
* `HForwardData.IsPerturbed F P`: almost surely at every step,
  `X_{i+1} = Xᵢ + τ (bᵢ + χᵢ) + Iᵢ(sᵢ + γᵢ)`, with `Iᵢ` the increment of the step (`incrFun`,
  reviewed with the drivers). At a Lévy driver, with `sᵢ = (σ_{a·}, h_a)ᵢ`, the increment is
  `(σᵢ + γᵢ) ΔWᵢ + ∫ (hᵢ + ηᵢ) dÑᵢ` by linearity, so this is (3.3) for the coordinate.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.IsPerturbed 9a73af708ff2b486ebeece690e77e504 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.IsPerturbed--claude-auditor--2026-10-19T04_09_22Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.IsPerturbed 9a73af708ff2b486ebeece690e77e504 by=claude-auditor -->
* `HBackwardData.IsPerturbed B Q`, with constructor: almost surely at every step,
  `Y_{i+1} = Yᵢ − τ (fᵢ − φᵢ) + Iᵢ(Zᵢ) + (M_{i+1} − Mᵢ)`, and `Y_N = g + ζ` almost surely: (3.4)
  for the coordinate, `ΔY'ᵢ = −f'ᵢ τ + Z'ᵢ ΔWᵢ + ∫ U'ᵢ dÑᵢ + ΔM'ᵢ + φᵢ τ`,
  `Y'_N = g(X'_N, Law X'_N) + ζ`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsPerturbed 6ba418cd15ebcd550000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.IsPerturbed--claude-auditor--2026-10-19T04_09_22Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsPerturbed 6ba418cd15ebcd550000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsPerturbed.mk d130a21aa69443910000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.IsPerturbed.mk--claude-auditor--2026-10-19T04_09_22Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsPerturbed.mk d130a21aa69443910000000000000000 by=claude-auditor -->
* `HVecTuple.IsPerturbedScheme Θ' pert`, with constructor: every forward coordinate satisfies
  `HForwardData.IsPerturbed` with its forward defects and every backward coordinate
  `HBackwardData.IsPerturbed` with its backward defects. With `Θ'.Follows C T` (the coefficient
  values `bᵢ, sᵢ, fᵢ, g` are those of `C` along `Θ'` at its own laws) this is (3.3)–(3.4), and
  `Θ'` is in `𝒮_π` as an `HVecTuple`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme 27273a8711f3bddb0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme--claude-auditor--2026-10-19T04_09_22Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme 27273a8711f3bddb0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme.mk 224871f97a0404570000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme.mk--claude-auditor--2026-10-19T04_09_22Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme.mk 224871f97a0404570000000000000000 by=claude-auditor -->

## Paper B: propositions of the well-posedness paper used as statements of Paper B

* `PaperSpec.A.eq_coupling`, `PaperSpec.A.eq_couplingT`: the coupling bounds (2.8), (2.9).
  <!-- def-review: MVFBSDEJ.PaperSpec.eq_coupling ed839d34f480cba1bace4ab391e97c18 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.A.eq_coupling--claude-auditor--2026-10-19T04_00_01Z.md`).
  <!-- def-review: MVFBSDEJ.PaperSpec.eq_coupling ed839d34f480cba1bace4ab391e97c18 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.PaperSpec.eq_couplingT ed839d34f480cba14bc932fc31ff5e46 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.A.eq_couplingT--claude-auditor--2026-10-19T04_00_01Z.md`).
  <!-- def-review: MVFBSDEJ.PaperSpec.eq_couplingT ed839d34f480cba14bc932fc31ff5e46 by=claude-auditor -->
* `PaperSpec.A.sec2_separable`, `PaperSpec.A.sec2_prp`: separability of `L²(ν; ℝʲ)` for `ν`
  σ-finite on a countably generated space, and the predictable representation on the initially
  enlarged filtration: for `d ≥ 1` and `T > 0`, every real martingale of `enlJoint 𝒢₀ D h𝒢₀` with
  `M_t ∈ L²` for every `t` has a representing pair `(Z, U)` on `[0, T]` (`RepresentsMart`), and any
  two representing pairs have differences of zero energy (`Z = Z'` `dt ⊗ dP`-a.e., `U = U'`
  `dt ⊗ dP ⊗ ν`-a.e.). The second clause is the uniqueness part of the representation property
  that §2.1 invokes.
  <!-- def-review: MVFBSDEJ.PaperSpec.sec2_separable ed839d34f480cba1673cfd9d331f5aa6 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.A.sec2_separable--claude-auditor--2026-10-19T03_55_31Z.md`).
  <!-- def-review: MVFBSDEJ.PaperSpec.sec2_separable ed839d34f480cba1673cfd9d331f5aa6 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.PaperSpec.sec2_prp ed839d34f480cba188dfff65b0dcd4e4 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.A.sec2_prp--claude-auditor--2026-10-19T03_55_25Z.md`).
  <!-- def-review: MVFBSDEJ.PaperSpec.sec2_prp ed839d34f480cba188dfff65b0dcd4e4 by=claude-auditor -->
* `PaperSpec.A.rem_beta1_dich`: the `β₁` dichotomy of Remark 2.10 for `ν ≠ 0`.
  <!-- def-review: MVFBSDEJ.PaperSpec.rem_beta1_dich ed839d34f480cba15923d378afdb7162 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.A.rem_beta1_dich--claude-auditor--2026-10-19T04_00_03Z.md`).
  <!-- def-review: MVFBSDEJ.PaperSpec.rem_beta1_dich ed839d34f480cba15923d378afdb7162 by=claude-auditor -->

Verdict: faithful (the propositions themselves are reviewed in `A.md`).

## Paper B: the sine-terminal benchmark, the linear generator, the inventory model without its adjoint term, and the state space of the continuation

* `Aposteriori.sineCoeffs ν β₂ a ε k σ₀ h₀`: the sine-terminal benchmark of §8.1.3 on
  `n = m = d = 1`: `b = 0`, `σ = σ₀`, `h = h₀`, `f(θ) = β₂ x`, `g(x, ρ) = a x + ε sin(k x)`, none
  depending on the law. This is the printed system (body.tex:1323–1326):
  `X_{i+1} = X_i + σ₀ΔW_i + h₀ΔÑ_i`, `f(x) = β₂x`, `g(x) = ax + ε sin(kx)`.
  <!-- def-review: APosteriori.sineCoeffs 3e836cd50ccbfe3377c363b6d941bfc8 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.sineCoeffs--claude-auditor--2026-10-19T03_54_08Z.md`).
  <!-- def-review: APosteriori.sineCoeffs 3e836cd50ccbfe3377c363b6d941bfc8 by=claude-auditor -->
* `Aposteriori.linearGenerator G β₁ β₂`: the linear monotone generator of Appendix A.3,
  `(−β₁GᵀY, −β₁GᵀZ, −β₁GᵀU, β₂GX, GX)` (appendices.tex:389–390), which is also the replacement
  of Remark 3.2 (body.tex:381–385); `Gᵀ` acts on each channel as the adjoint of the coupling
  operator `GX G`, `GZ G`, `GU G ν`, and no coefficient depends on time or the law.
  <!-- def-review: APosteriori.linearGenerator ec4f21e18788fd95171628b98eafcf59 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.linearGenerator--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: APosteriori.linearGenerator ec4f21e18788fd95171628b98eafcf59 by=claude-auditor -->
* `Aposteriori.inventoryCoeffsNoAdjoint ν κ ā R Q Q̄ Q_T Q̄_T σ₀ h₀`: the coefficients of
  `inventoryCoeffs` (reviewed with §8.2.4) with the driver `f = −κy + Q(x − m_X) + Q̄ m_X`, that
  is, without the mean-field adjoint term `−ā m_Y`; the variant appendices.tex:1102–1104 refers to
  ("without it").
  <!-- def-review: APosteriori.inventoryCoeffsNoAdjoint 7a75e8b453f437b1741ab4d0e1abad1b by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.inventoryCoeffsNoAdjoint--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: APosteriori.inventoryCoeffsNoAdjoint 7a75e8b453f437b1741ab4d0e1abad1b by=claude-auditor -->
* `CoupledFBSDEJ.HVecStateSpace D n m`: the states of the continuation of Appendix A.3: the
  forward and backward values at every node in `L²(ℱₖ)` (sup over the nodes of the `L²` product
  over the coordinates) and the integrands at every step scaled by `√τ` in `L²(ℱᵢ; H)` (`L²`
  product over the steps and the coordinates), the three channels combined in `L²`. It is the
  `(X, Y, Z, U)` part of `𝒮_π`, without the martingale channel `M`, and its squared norm
  `maxₖ E|Xₖ|² + maxₖ E|Yₖ|² + ∑ᵢ τ ∑_c E‖Z_{c,i}‖²` is equal, not merely equivalent, to the
  printed `‖·‖²_{𝒮_π}` (appendices.tex:382–386) without its `M` term, `∑_c E‖Z_{c,i}‖²` being
  `E|Zᵢ|²_F + E‖Uᵢ‖²_{L²(ν)}` at the Lévy drivers.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecStateSpace 60d246051987b42c76e86557e4da8e9a by=claude-author -->

Verdict: faithful.

## Paper B: the state marginal of §2.3 and the dissipation floor of Remark D.2 (`APosteriori/StateLaw.lean`, `APosteriori/Spec/RemD4Printed.lean`)

* `Aposteriori.projXH`: the projection `θ = (x, y, z, u) ↦ x` of the tuple space onto its forward
  channel, as a continuous linear map.
  <!-- def-review: APosteriori.projXH 26fc55b03045a0a8b1ed527d4b2ae091 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.projXH--claude-auditor--2026-10-19T04_00_01Z.md`).
  <!-- def-review: APosteriori.projXH 26fc55b03045a0a8b1ed527d4b2ae091 by=claude-auditor -->
* `Aposteriori.margX μ`: the image law `μ ∘ projXH⁻¹` of a law of finite second moment on the
  tuple space, as a law of finite second moment on `ℝⁿ`; the `X`-marginal `Law(X_s)` of the
  state-law case (body.tex:189–191).
  <!-- def-review: APosteriori.margX 83ce71baff005c430018df702ecbc867 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.margX--claude-auditor--2026-10-19T04_00_01Z.md`).
  <!-- def-review: APosteriori.margX 83ce71baff005c430018df702ecbc867 by=claude-auditor -->
* `Aposteriori.Spec.lambdaMin2 p q r = ((p + r) − √((p − r)² + 4q²))/2`: the smaller eigenvalue of
  the symmetric matrix `[[p, q], [q, r]]` (the smaller root of `μ² − (p + r)μ + pr − q²`).
  <!-- def-review: APosteriori.Spec.lambdaMin2 b36ac5132ab71a9c5696e031cd885c28 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.Spec.lambdaMin2--claude-auditor--2026-10-19T03_43_20Z.md`).
  <!-- def-review: APosteriori.Spec.lambdaMin2 b36ac5132ab71a9c5696e031cd885c28 by=claude-auditor -->
* `Aposteriori.Spec.benchLambdaMin G ā c̄ β₁ β₂ = lambdaMin2 (β₂ + c̄) (−ā√c_G/2) β₁` with
  `c_G = s_min(G)⁻²`: the least eigenvalue of the dissipation matrix
  `[[β₂ + c̄, −ā√c_G/2], [−ā√c_G/2, β₁]]` of Remark D.2 (appendices.tex:1120–1123).
  <!-- def-review: APosteriori.Spec.benchLambdaMin 5b98393aa2daa99bf3d36184338579dd by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.Spec.benchLambdaMin--claude-auditor--2026-10-19T03_43_15Z.md`).
  <!-- def-review: APosteriori.Spec.benchLambdaMin 5b98393aa2daa99bf3d36184338579dd by=claude-auditor -->

## Paper B: the cell average of Definition 6.2 and the counterexample of Remark 3.2 (`APosteriori/CellAverage.lean`, `APosteriori/Spec/Rem32YAbsY.lean`)

* `Aposteriori.cellAvg ℱ P V a b = (b − a)⁻¹ • E[∫_{[a, b]} V_s ds | ℱ_a]`: the conditional
  time-average of the process `V` over the cell `[a, b]`, the `Z̃ᵢ, Ũᵢ` of Definition 6.2
  (body.tex:844–847) at `a = tᵢ`, `b = tᵢ₊₁`, `τ = b − a`.
  <!-- def-review: APosteriori.cellAvg c7d6411829cd852b128e503c0c1a608b by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.cellAvg--claude-auditor--2026-10-19T03_51_26Z.md`).
  <!-- def-review: APosteriori.cellAvg c7d6411829cd852b128e503c0c1a608b by=claude-auditor -->
* `Aposteriori.Spec.yAbsYPerturbAt T`: the coefficient perturbation with drift
  `1_{t = T/2} y|y|` and all other components zero, on `n = m = 1`.
  <!-- def-review: APosteriori.Spec.yAbsYPerturbAt 76d65be687906db7ff971a0af511aec2 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.Spec.yAbsYPerturbAt--claude-auditor--2026-10-19T03_52_30Z.md`).
  <!-- def-review: APosteriori.Spec.yAbsYPerturbAt 76d65be687906db7ff971a0af511aec2 by=claude-auditor -->
* `Aposteriori.Spec.benchYAbsYCoeffs T ā c̄ Ḡ β₁ β₂ σ₀ h₀`: the linear benchmark at `G = 1` with
  that perturbation added (`Coeffs.perturb`): the drift is `b(t, θ, μ) + 1_{t = T/2} y|y|`, the
  replacement of Remark 3.2 (body.tex:398–399).
  <!-- def-review: APosteriori.Spec.benchYAbsYCoeffs 87139634b57dc3d6f75de60b8b58fe4d by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.Spec.benchYAbsYCoeffs--claude-auditor--2026-10-19T03_52_26Z.md`).
  <!-- def-review: APosteriori.Spec.benchYAbsYCoeffs 87139634b57dc3d6f75de60b8b58fe4d by=claude-auditor -->

## Paper B: admissible increments and the decomposition of Lemma 3.4 (`APosteriori/Def33.lean`, `APosteriori/Lemma34.lean`)

* `Aposteriori.IsAdmissibleIncr D h𝒢₀ hind₀ hτ i ΔM`, with constructor: `Eᵢ[ΔM] = 0`,
  `Eᵢ[ΔM ΔWᵢʲ] = 0` for every Brownian coordinate `j`, and `Eᵢ[ΔM ∫ a ΔÑᵢ] = 0` for every
  square-integrable random mark profile `a` measurable at `tᵢ`, with `Eᵢ` the conditional
  expectation given the enlarged σ-algebra at `tᵢ = iτ`. These are the three conditions of
  Definition 3.3 (body.tex:430–434) for one coordinate. The structure does not ask that `ΔM` be
  square integrable and `ℱ_{tᵢ₊₁}`-measurable; Lean's conditional expectation of a non-integrable
  function is `0`, so outside that domain the conditions can hold vacuously. The definitions and
  statements that use it add the domain: `IsKWDecomp` asks `ΔM ∈ L²(ℱ_{tᵢ₊₁})`,
  `isAdmissibleIncr_iff` and `isAdmissible_iff` assume `ΔM ∈ L²`, the martingales of `HVecCand`
  and `HVecTuple` are square integrable and adapted, and `sec3_orthogonal_witness` applies it to
  `(ΔWᵢʲ)² − τ`, which is in the domain.
  <!-- def-review: APosteriori.IsAdmissibleIncr 58d7444b5c5e20bf0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.IsAdmissibleIncr--claude-auditor--2026-10-19T03_51_02Z.md`).
  <!-- def-review: APosteriori.IsAdmissibleIncr 58d7444b5c5e20bf0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.IsAdmissibleIncr.mk cd4f015cc578df240000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.IsAdmissibleIncr.mk--claude-auditor--2026-10-19T03_51_02Z.md`).
  <!-- def-review: APosteriori.IsAdmissibleIncr.mk cd4f015cc578df240000000000000000 by=claude-auditor -->
* `Aposteriori.IsKWDecomp D h𝒢₀ hind₀ hτ i R Z U ΔM`, with constructor: `Z ∈ L²(ℱ_{tᵢ}; ℝᵈ)`,
  `U ∈ L²(ℱ_{tᵢ}; L²(ν))`, `ΔM ∈ L²(ℱ_{t_{i+1}})` admissible, and
  `R = ∑ⱼ Zⱼ ΔWᵢʲ + ∫ U ΔÑᵢ + ΔM` almost surely: the decomposition of Lemma 3.4
  (body.tex:466–473) for one coordinate.
  <!-- def-review: APosteriori.IsKWDecomp 86241fb8a107ba010000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.IsKWDecomp--claude-auditor--2026-10-19T03_51_02Z.md`).
  <!-- def-review: APosteriori.IsKWDecomp 86241fb8a107ba010000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.IsKWDecomp.mk eb47d1f86e5b3b340000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.IsKWDecomp.mk--claude-auditor--2026-10-19T03_51_02Z.md`).
  <!-- def-review: APosteriori.IsKWDecomp.mk eb47d1f86e5b3b340000000000000000 by=claude-auditor -->
* `LevyStochCalc.Brownian.Ito.energyMeasure P T = P ⊗ (Lebesgue on [0, T])` on `Ω × ℝ`, and
  `LevyStochCalc.Poisson.Compensated.markedEnergyMeasure P ν T = P ⊗ ((Lebesgue on [0, T]) ⊗ ν)`
  on `Ω × ℝ × E`: the measures `dP ⊗ dt` and `dP ⊗ dt ⊗ ν` of the `L²` classes of the integrands
  (body.tex:157–158).
  <!-- def-review: LevyStochCalc.Brownian.Ito.energyMeasure 8bb90a671c0f63eba6329d346b422bc3 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/LevyStochCalc.Brownian.Ito.energyMeasure--claude-auditor--2026-10-19T04_07_50Z.md`).
  <!-- def-review: LevyStochCalc.Brownian.Ito.energyMeasure 8bb90a671c0f63eba6329d346b422bc3 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.Compensated.markedEnergyMeasure 6a70d753259c930a27f458a6e2a44d87 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.Compensated.markedEnergyMeasure--claude-auditor--2026-10-19T04_07_55Z.md`).
  <!-- def-review: LevyStochCalc.Poisson.Compensated.markedEnergyMeasure 6a70d753259c930a27f458a6e2a44d87 by=claude-auditor -->

Verdict: faithful with representation choices (`IsAdmissibleIncr` without its domain, which its
uses add).

## Paper B: the coefficient time modulus of Assumption 6.4 (`APosteriori/TimeModulus.lean`, `APosteriori/TimeModulusExamples.lean`)

* `Aposteriori.growthWeight θ μ = 1 + |θ|_H + W₂(μ, δ₀)`: the growth weight of the time modulus,
  with `|θ|_H` the Hilbert norm of the tuple space.
  <!-- def-review: APosteriori.growthWeight b04dcef776d4c25ba6b956978f79f8bb by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.growthWeight--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: APosteriori.growthWeight b04dcef776d4c25ba6b956978f79f8bb by=claude-auditor -->
* `Aposteriori.coeffModulus T ψ τ`: the supremum over `s, t ∈ [0, T]` with `|t − s| ≤ τ`, `θ` and
  `μ` of `‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ / growthWeight θ μ`, in `[0, ∞]`.
  <!-- def-review: APosteriori.coeffModulus 83842cf2a1f2a0a66fb4b51b50dabc6a by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.coeffModulus--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: APosteriori.coeffModulus 83842cf2a1f2a0a66fb4b51b50dabc6a by=claude-auditor -->
* `Aposteriori.timeModulus T C τ`: the maximum of `coeffModulus` over `b, σ, h, f`, each in its own
  norm: the time modulus `ω(τ)` of the coefficients, with the times restricted to `[0, T]`.
  <!-- def-review: APosteriori.timeModulus fa573250bc01eba8de289b13f8d7408f by=claude-author source=B:ass:reg@cba300fb2967f973827f1d4faa8eb123ee81c40dbd8c3c9c28c1f976d78ede3f -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.timeModulus--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: APosteriori.timeModulus fa573250bc01eba8de289b13f8d7408f by=claude-auditor source=B:ass:reg@cba300fb2967f973827f1d4faa8eb123ee81c40dbd8c3c9c28c1f976d78ede3f -->
* `Aposteriori.CoeffTimeRegular T C`: `ω(τ) → 0` as `τ → 0⁺`; Assumption 6.4.
  <!-- def-review: APosteriori.CoeffTimeRegular df2048a86e88b77049f462a01ba2c7c8 by=claude-author source=B:ass:reg@cba300fb2967f973827f1d4faa8eb123ee81c40dbd8c3c9c28c1f976d78ede3f -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.CoeffTimeRegular--claude-auditor--2026-10-19T03_44_57Z.md`).
  <!-- def-review: APosteriori.CoeffTimeRegular df2048a86e88b77049f462a01ba2c7c8 by=claude-auditor source=B:ass:reg@cba300fb2967f973827f1d4faa8eb123ee81c40dbd8c3c9c28c1f976d78ede3f -->
* `Aposteriori.TimeIndependent T C`: `ψ(t, θ, μ) = ψ(s, θ, μ)` for `s, t ∈ [0, T]` and
  `ψ ∈ {b, σ, h, f}`; "time-independent" of Remark 6.5.
  <!-- def-review: APosteriori.TimeIndependent 8772cec9ea52261a9ef0fa586a483f24 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TimeIndependent--claude-auditor--2026-10-19T03_55_05Z.md`).
  <!-- def-review: APosteriori.TimeIndependent 8772cec9ea52261a9ef0fa586a483f24 by=claude-auditor -->
* `Aposteriori.GrowthHolder T a K ψ`: `‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ ≤ K |t − s|^a growthWeight θ μ`
  for `s, t ∈ [0, T]` and all `θ, μ`; growth-weighted `a`-Hölder continuity of Remark 6.5
  (body.tex:891–894).
  <!-- def-review: APosteriori.GrowthHolder 9b0b25ee0adb564b12e77cb283197794 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.GrowthHolder--claude-auditor--2026-10-19T03_54_58Z.md`).
  <!-- def-review: APosteriori.GrowthHolder 9b0b25ee0adb564b12e77cb283197794 by=claude-auditor -->

## Paper B: Assumption C.1 and the law discrepancy of Appendix C (`APosteriori/OffDiagonalLaw.lean`, `APosteriori/Spec/AssumptionC1.lean`, `APosteriori/HVecPlugIn.lean`, `APosteriori/HVecPlugInBridge.lean`)

* `Aposteriori.OffDiagonalLawLipschitz C T L_μ`, with constructor `.mk`: for `t ∈ [0, T]`, `θ ∈ H`
  and `μ, ϱ ∈ P₂(H)`, `‖ψ(t, θ, μ) − ψ(t, θ, ϱ)‖ ≤ L_μ W₂(μ, ϱ)` for `ψ ∈ {b, σ, h, f}`, each in
  the norm of its value space (`|·|`, the Frobenius norm, `‖·‖_{L²(ν)}`, `|·|`, the coefficient
  norms of Assumption 2.3), with `W₂` the Hilbert-norm Wasserstein distance on `P₂(H)`; the
  interior display of Assumption C.1 (appendices.tex:852–861).
  <!-- def-review: APosteriori.OffDiagonalLawLipschitz 3dd0dd56abbb44ce0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.OffDiagonalLawLipschitz--claude-auditor--2026-10-19T03_44_57Z.md`).
  <!-- def-review: APosteriori.OffDiagonalLawLipschitz 3dd0dd56abbb44ce0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.OffDiagonalLawLipschitz.mk 2b7bc329b2482c500000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.OffDiagonalLawLipschitz.mk--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: APosteriori.OffDiagonalLawLipschitz.mk 2b7bc329b2482c500000000000000000 by=claude-auditor -->
* `Aposteriori.TerminalOffDiagonalLawLipschitz g L_μ`: `|g(x, ρ) − g(x, ρ')| ≤ L_μ W₂(ρ, ρ')` for
  `x ∈ ℝⁿ` and `ρ, ρ' ∈ P₂(ℝⁿ)`, with the Euclidean `W₂`; "the analogous bound for `g`" of
  Assumption C.1.
  <!-- def-review: APosteriori.TerminalOffDiagonalLawLipschitz e412c68a4f6689541b804f78f914578d by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TerminalOffDiagonalLawLipschitz--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: APosteriori.TerminalOffDiagonalLawLipschitz e412c68a4f6689541b804f78f914578d by=claude-auditor -->
* `Aposteriori.Spec.AssumptionC1 T L_μ C`, with constructor `.mk`: the conjunction of the two
  bounds above with one constant `L_μ`; Assumption C.1. The manuscript's "`L_μ < ∞`" is the
  existence of such a real.
  <!-- def-review: APosteriori.Spec.AssumptionC1 484b81c8f73a64320000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.Spec.AssumptionC1--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: APosteriori.Spec.AssumptionC1 484b81c8f73a64320000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.Spec.AssumptionC1.mk 5563bba1d902a74c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.Spec.AssumptionC1.mk--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: APosteriori.Spec.AssumptionC1.mk 5563bba1d902a74c0000000000000000 by=claude-auditor -->
* `CoupledFBSDEJ.HVecTuple.lawFlow Θ i = Law(Θᵢ) ∈ P₂(H)`, `i < N`, the law of the node state
  `(Xᵢ, Yᵢ, Zᵢ, Uᵢ)`: the interior-tuple law `μᵢ` of Proposition C.2, defined only for `i < N`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.lawFlow a07c5c09cf0bbf9f6006bad47ebd2bd6 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.lawFlow--claude-auditor--2026-10-19T03_45_28Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.lawFlow a07c5c09cf0bbf9f6006bad47ebd2bd6 by=claude-auditor -->
* `CoupledFBSDEJ.HVecTuple.lawTerm Θ = Law(X_N) ∈ P₂(ℝⁿ)`: the terminal law argument of `g`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.lawTerm f943b72568d3eae9a8615880e929ff8d by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.lawTerm--claude-auditor--2026-10-19T03_45_33Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.lawTerm f943b72568d3eae9a8615880e929ff8d by=claude-auditor -->
* `CoupledFBSDEJ.HVecCand.lawGap Θ ϱ ρ = max(maxᵢ<N W₂(μᵢ, ϱᵢ), W₂(Law X_N, ρ))` for `N ≥ 1`: the
  law discrepancy `𝒲(ϱ)` of Proposition C.2 (appendices.tex:874–877), with `ρ` the terminal law
  `ϱ_N` of the flow.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.lawGap ad1d1f67244a88fd3261dc1f3dec460d by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.lawGap--claude-auditor--2026-10-19T03_44_49Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.lawGap ad1d1f67244a88fd3261dc1f3dec460d by=claude-auditor -->

Verdict: faithful.

## Paper B: the Lipschitz constants of the inventory benchmark (`APosteriori/BenchmarkInventoryLip.lean`)

* `Aposteriori.inventoryLip κ ā R Q Q̄ = |κ| + |R|⁻¹ + |Q| + 2|ā| + |Q̄ − Q|`: the interior
  Lipschitz constant supplied for the inventory benchmark of Appendix D.2; the manuscript prints no
  `L` for this benchmark. The differences are `δb = −κ δx − R⁻¹ δy − ā δm_X` and
  `δf = −κ δy + Q δx − ā δm_Y + (Q̄ − Q) δm_X`, `σ` and `h` being constant, with
  `|δm_X|, |δm_Y| ≤ W₂(μ, μ')`; their sum is at most `(|κ| + |Q|)|δx| + (|κ| + |R|⁻¹)|δy|
  + (2|ā| + |Q̄ − Q|) W₂(μ, μ')`, and each bracket is at most the constant. So the constant counts
  `κ` once although it enters both `b` and `f`, and it is not the sum of the moduli of the
  coefficients. `|R|⁻¹ = |R⁻¹|`, with Lean's `0⁻¹ = 0` at `R = 0` matching `R⁻¹ y = 0` there; the
  paper has `R > 0`.
  <!-- def-review: APosteriori.inventoryLip c579c5bd5ca0bcd297cc2d72bcfdac1c by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.inventoryLip--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: APosteriori.inventoryLip c579c5bd5ca0bcd297cc2d72bcfdac1c by=claude-auditor -->
* `Aposteriori.inventoryLipT Q_T Q̄_T = |Q_T| + |Q̄_T − Q_T|`: the terminal Lipschitz constant of
  `g(x, ρ) = Q_T (x − m_ρ) + Q̄_T m_ρ`.
  <!-- def-review: APosteriori.inventoryLipT 879ebe19d78cd27cc9af9099b5c898ea by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.inventoryLipT--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: APosteriori.inventoryLipT 879ebe19d78cd27cc9af9099b5c898ea by=claude-auditor -->

Verdict: faithful (constants the paper does not print, supplied and described exactly).

## Paper B: the solution class `𝒮` and the null-set representative of Remark 3.2 (`APosteriori/WellPosedness/System/PaperWeakSolution.lean`, `APosteriori/Preamble.lean`, `APosteriori/PaperSpec/Setting.lean`, `APosteriori/LinearGenerator.lean`, `APosteriori/RedefineInvariant.lean`, `APosteriori/Channels.lean`)

* `WellPosedness.System.PaperAdmissible ℱ P T C X Y Z U γ`, with constructor `.mk`: along the
  tuple, the drift, diffusion and driver processes are jointly and progressively measurable with
  finite energy on `[0, T]`, the jump integrand `γ` cut to `[0, T]` is jointly and marked
  progressively measurable (not asked to be predictable) with finite marked energy, and `γ`
  represents `h(s, Θ⁻_s, ·, μ⁻_s)` in `L²(ν)` for a.e. `s` a.s., with
  `Θ⁻_s = (X_{s−}, Y_{s−}, Z_s, U_s)` and `μ⁻_s` its law. These conditions are beyond the paper's
  class `𝒮`: they make the integrals of the MV-FBSDEJ exist as the library's `L²` integrals. For
  every tuple of `ℍ_weak` some `γ` meets them under the joint Borel measurability of §2.3 and
  Assumptions 2.2–2.3 (`PaperWeakTuple.exists_paperAdmissible_of_coeffBorelW2`), so under the
  standing assumptions they restrict nothing; a marked progressive `γ` equal `dt ⊗ dP ⊗ ν`-a.e. to a
  predictable representative of `h(s, Θ⁻_s, ·, μ⁻_s)` has the same compensated integral, by the
  isometry.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperAdmissible 920b75f0f6cfc8ef0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperAdmissible--claude-auditor--2026-10-19T03_52_29Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperAdmissible 920b75f0f6cfc8ef0000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperAdmissible.mk 6b18602787c207dd0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperAdmissible.mk--claude-auditor--2026-10-19T03_52_30Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperAdmissible.mk 6b18602787c207dd0000000000000000 by=claude-auditor -->
* `WellPosedness.System.PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ`, with constructor `.mk`:
  the tuple lies in `ℍ²_weak` (`PaperWeakTuple`: `X, Y` adapted with right-continuous paths and
  a.s. left limits and finite energy, `Z, U` predictable with finite energy and vanishing off
  `[0, T]`), meets `PaperAdmissible`, and both identities of the MV-FBSDEJ,
  `X_t = ξ₀ + ∫₀ᵗ b ds + ∫₀ᵗ σ dW + ∫₀ᵗ∫ h Ñ` and `Y_t = g(X_T, Law X_T) + ∫ₜᵀ f ds − ∫ₜᵀ Z dW −
  ∫ₜᵀ∫ U Ñ`, hold for every `t ∈ [0, T]` on one set of full measure, with a càdlàg version of the
  Brownian integral. The jump integral uses `h` at `Θ⁻_s` and `μ⁻_s` through `γ`.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolution 327523dba68d2a760000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperWeakSolution--claude-auditor--2026-10-19T03_52_30Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolution 327523dba68d2a760000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolution.mk 24333c64b05c34290000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperWeakSolution.mk--claude-auditor--2026-10-19T03_52_30Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolution.mk 24333c64b05c34290000000000000000 by=claude-auditor -->
* `Aposteriori.stateVec X t ω = (X_{i,t}(ω))ᵢ ∈ ℝⁿ`: the state vector of coordinate processes.
  <!-- def-review: APosteriori.stateVec 0efd54d2363a02ffc93a28a56346c14c by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.stateVec--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: APosteriori.stateVec 0efd54d2363a02ffc93a28a56346c14c by=claude-auditor -->
* `Aposteriori.SolutionS`, with constructor `.mk`: `PaperWeakSolution` together with
  `sup_{t ≤ T} E|X_t|² < ∞` and `sup_{t ≤ T} E|Y_t|² < ∞`: a solution in the class
  `𝒮 = S²_c(ℝⁿ) × S²_c(ℝᵐ) × H²_W × H²_N` of body.tex:193–204, whose `S²_c` is càdlàg adapted with
  `sup_t E|V_t|² < ∞`. Paths are right-continuous everywhere with left limits almost surely, which
  identifies processes up to indistinguishability as the manuscript's càdlàg does. It also carries
  the conditions of `PaperAdmissible`, beyond `𝒮`: measurability and finite energy of the
  coefficient processes along the tuple, and a representative `γ` of the jump coefficient, only
  marked progressively measurable. Under the standing assumptions every tuple of `𝒮` has such a
  `γ` (`exists_paperAdmissible_of_coeffBorelW2`), so `SolutionS` for some `γ` is the paper's
  square-integrable solution.
  <!-- def-review: APosteriori.SolutionS 327523dba68d2a760000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.SolutionS--claude-auditor--2026-10-19T03_51_26Z.md`).
  <!-- def-review: APosteriori.SolutionS 327523dba68d2a760000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.SolutionS.mk 9474765a4463f5150000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.SolutionS.mk--claude-auditor--2026-10-19T03_51_26Z.md`).
  <!-- def-review: APosteriori.SolutionS.mk 9474765a4463f5150000000000000000 by=claude-auditor -->
* `Aposteriori.SolutionSEnl D h𝒢₀ hind₀`: `SolutionS` over `enlJoint 𝒢₀ D h𝒢₀`, the usual
  augmentation of the filtration of `W, N` enlarged at time `0` by an independent `𝒢₀`: the
  standing basis of body.tex:131–143, with the conditions of `SolutionS` beyond `𝒮` as there.
  <!-- def-review: APosteriori.SolutionSEnl fee486406b67239e72ff65534864243f by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.SolutionSEnl--claude-auditor--2026-10-19T03_51_26Z.md`).
  <!-- def-review: APosteriori.SolutionSEnl fee486406b67239e72ff65534864243f by=claude-auditor -->
* `PaperSpec.B.ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U`: some representative `γ` makes the
  tuple a `SolutionSEnl` with initial datum `ξ₀`: a square-integrable solution of the MV-FBSDEJ
  on the standing basis. The existential absorbs the representative; the conditions of
  `PaperAdmissible` beyond `𝒮` hold for some `γ` along every tuple of `𝒮` under the joint Borel
  measurability of §2.3 and Assumptions 2.2–2.3, which the statements using it assume, so there it
  is the paper's notion.
  <!-- def-review: APosteriori.PaperSpec.ContinuousSolution 3220c6ff72b9eb824e24c66c984ccbe2 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.ContinuousSolution--claude-auditor--2026-10-19T03_51_56Z.md`).
  <!-- def-review: APosteriori.PaperSpec.ContinuousSolution 3220c6ff72b9eb824e24c66c984ccbe2 by=claude-auditor -->
* `PaperSpec.B.DiscreteSolution D h𝒢₀ hind₀ T N hτ C ξ₀ Θ`: on the `N`-step grid drivers of `D`
  over the enlarged basis (`levyL2GridDriversEnl`, step `T/N`, `hτ : 0 < T / N`), `Θ` satisfies
  the Euler relations (`HVecTuple.IsScheme`), its coefficient values are those of `C` at
  `(tᵢ, Θᵢ, Law Θᵢ)`, `tᵢ = iT/N`, with the terminal value `g(X_N, Law X_N)`
  (`HVecTuple.Follows C T`), and `X₀ = ξ₀` almost surely, coordinatewise: an exact discrete
  solution of the forward and backward Euler steps with the initial condition `X₀ = ξ₀`, which
  `IsScheme` and `Follows` do not fix. Its martingale channel is admissible in the sense of
  Definition 3.3: the backward coordinates carry `M₀ = 0`, `E[ΔMᵢ | ℱᵢ] = 0` and the orthogonality
  to every `Iᵢ U`, which over these drivers is that admissibility (`isAdmissible_of_hGridTuple`).
  <!-- def-review: APosteriori.PaperSpec.DiscreteSolution 519db5cc57109103c5cbb4ad21be4b05 by=claude-author source=B:eq:dbwd@521e95e9ba9ec341d3fb81e36c13554140892641bf96d079c9405c6c20bd7995 source=B:eq:dfwd@521e95e9ba9ec341d3fb81e36c13554140892641bf96d079c9405c6c20bd7995 -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.DiscreteSolution--claude-auditor--2026-10-19T04_01_53Z.md`).
  <!-- def-review: APosteriori.PaperSpec.DiscreteSolution 519db5cc57109103c5cbb4ad21be4b05 by=claude-auditor source=B:eq:dbwd@521e95e9ba9ec341d3fb81e36c13554140892641bf96d079c9405c6c20bd7995 source=B:eq:dfwd@521e95e9ba9ec341d3fb81e36c13554140892641bf96d079c9405c6c20bd7995 -->
* `PaperSpec.B.inventoryCost P T R Q Q̄ Q_T Q̄_T X u`: the objective of §8.2.4,
  `∫₀ᵀ 𝔼[Q (Xₜ − mₜ)² + Q̄ mₜ² + R uₜ²] dt + 𝔼[Q_T (X_T − m_T)² + Q̄_T m_T²]`, `mₜ = 𝔼 Xₜ`, with
  Bochner integrals: the printed `J(u)` (body.tex:1676–1677), the expectation and the time
  integral exchanged, which Fubini allows for the integrable integrands the propositions use.
  <!-- def-review: APosteriori.PaperSpec.inventoryCost 62ee1de0a01634fd2f6452798f12a9f2 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.inventoryCost--claude-auditor--2026-10-19T04_00_00Z.md`).
  <!-- def-review: APosteriori.PaperSpec.inventoryCost 62ee1de0a01634fd2f6452798f12a9f2 by=claude-auditor -->
* `Aposteriori.redefineOn C S G β₁ β₂`: the interior coefficients of the linear generator
  `(−β₁Gᵀy, −β₁Gᵀz, −β₁Gᵀu, β₂Gx)` at `t ∈ S` and those of `C` at `t ∉ S`, with the terminal
  function of `C`: the nodewise representative of Remark 3.2 (body.tex:381–386).
  <!-- def-review: APosteriori.redefineOn 72b5cf9137f29719c6224de697e2a878 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.redefineOn--claude-auditor--2026-10-19T03_52_35Z.md`).
  <!-- def-review: APosteriori.redefineOn 72b5cf9137f29719c6224de697e2a878 by=claude-auditor -->
* `Aposteriori.AgreeOff S C C'`, with constructor `.mk`: `b, σ, h, f` of `C` and `C'` agree at
  every `t ∉ S`, tuple and law, and the terminal functions agree.
  <!-- def-review: APosteriori.AgreeOff b1f7f10c6bd755470000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.AgreeOff--claude-auditor--2026-10-19T03_52_13Z.md`).
  <!-- def-review: APosteriori.AgreeOff b1f7f10c6bd755470000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.AgreeOff.mk f1c8719a48a6159e0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.AgreeOff.mk--claude-auditor--2026-10-19T03_52_19Z.md`).
  <!-- def-review: APosteriori.AgreeOff.mk f1c8719a48a6159e0000000000000000 by=claude-auditor -->

Verdict: faithful with representation choices (the conditions of `PaperAdmissible` beyond `𝒮`,
implied under the standing assumptions).

## Paper B: the path-regularity modulus of Definition 6.2 (`APosteriori/Reg.lean`, `APosteriori/Sampling.lean`, `APosteriori/Channels.lean`)

* `Aposteriori.zMat Z ω s = (Z_{k,s}(ω)_j)_{k,j} ∈ ℝ^{m×d}`, with the Frobenius norm.
  <!-- def-review: APosteriori.zMat 99d0b85bedb5d9539874e43f091a6c78 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.zMat--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: APosteriori.zMat 99d0b85bedb5d9539874e43f091a6c78 by=claude-auditor -->
* `Aposteriori.uFib ν U ω s ∈ L²(ν; ℝᵐ)`: the class of `e ↦ (U_{k,s}(ω, e))_k`, and `0` when it is
  not square integrable (which, for `U ∈ H²_N`, happens only on a `dt ⊗ dP`-null set).
  <!-- def-review: APosteriori.uFib 88ff24e87dd13b32b47f2b6cae458094 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.uFib--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: APosteriori.uFib 88ff24e87dd13b32b47f2b6cae458094 by=claude-auditor -->
* `Aposteriori.zCell ℱ P T N Z i = Ž_i = τ⁻¹ E[∫_{t_i}^{t_{i+1}} Z_s ds | ℱ_{t_i}]` and
  `Aposteriori.uCell ℱ P ν T N U i = Ǔ_i`, the same for `U` in `L²(ν; ℝᵐ)`: the conditional cell
  averages of Definition 6.2 (body.tex:840–848) on the uniform grid `t_i = iT/N`.
  <!-- def-review: APosteriori.zCell 0810fd30db6c30df9b5e5b2e65936fa4 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.zCell--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: APosteriori.zCell 0810fd30db6c30df9b5e5b2e65936fa4 by=claude-auditor -->
  <!-- def-review: APosteriori.uCell fd1e9993689f0a666d54a7162389d391 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.uCell--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: APosteriori.uCell fd1e9993689f0a666d54a7162389d391 by=claude-auditor -->
* `Aposteriori.regState P T N X Y = max_{i<N} sup_{t ∈ [t_i, t_{i+1}]} (E|X_t − X_{t_i}|² +
  E|Y_t − Y_{t_i}|²)` and `Aposteriori.regIntegrand ℱ P ν T N Z U = ∑_{i<N} E ∫_{t_i}^{t_{i+1}}
  (|Z_s − Ž_i|²_F + ‖U_s − Ǔ_i‖²_{L²(ν)}) ds`, in `[0, ∞]`: the state and integrand parts of
  the path-regularity modulus.
  <!-- def-review: APosteriori.regState 9b90b4f0f77c14f0d52dac57611f50ba by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.regState--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: APosteriori.regState 9b90b4f0f77c14f0d52dac57611f50ba by=claude-auditor -->
  <!-- def-review: APosteriori.regIntegrand d14fe1f2041dbce81fa5c63ce4ca82cf by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.regIntegrand--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: APosteriori.regIntegrand d14fe1f2041dbce81fa5c63ce4ca82cf by=claude-auditor -->
* `Aposteriori.reg ℱ P ν T N X Y Z U = regState + regIntegrand`: the path-regularity modulus
  `Reg(τ)` at `τ = T/N`.
  <!-- def-review: APosteriori.reg 0a10238a60cdd9b0ced41e21a8e1bfcb by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.reg--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: APosteriori.reg 0a10238a60cdd9b0ced41e21a8e1bfcb by=claude-auditor -->

## Paper B: the continuous error, the discretisation error and the moment constant of §6 (`APosteriori/ContError.lean`, `APosteriori/Prop66.lean`, `APosteriori/FreezingDefect.lean`)

* `Aposteriori.contErr T X Y Z U Θ`: `maxᵢ sup_{t ∈ [tᵢ, tᵢ₊₁]} (E|X̂ᵢ − X_t|² + E|Ŷᵢ − Y_t|²) +
  E|X̂_N − X_T|² + E|Ŷ_N − Y_T|² + ∑ᵢ E ∫_{tᵢ}^{tᵢ₊₁} (|Ẑᵢ − Z_t|²_F + ‖Ûᵢ − U_t‖²_{L²(ν)}) dt +
  E|M̂_N|²` on the uniform grid, in `[0, ∞]`: the true continuous error `Dc` of Definition 6.1
  (body.tex:827–834); `E|M̂_N|²` sums over the coordinates of `M̂`.
  <!-- def-review: APosteriori.contErr 024df5d2d23de1e6bdee2f17fa8cabba by=claude-author source=B:def:Dc@3b95bea030968e3b713f1d3dc7918b8a9ae43f2ea03b988bc69642a72f7d53e9 -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.contErr--claude-auditor--2026-10-19T03_51_26Z.md`).
  <!-- def-review: APosteriori.contErr 024df5d2d23de1e6bdee2f17fa8cabba by=claude-auditor source=B:def:Dc@3b95bea030968e3b713f1d3dc7918b8a9ae43f2ea03b988bc69642a72f7d53e9 -->
* `Aposteriori.discErr ℱ T X Y Z U Θπ`: `max_{k ≤ N} (E|X_{t_k} − Xπ_k|² + E|Y_{t_k} − Yπ_k|²) +
  ∑ᵢ τ (E|Žᵢ − Zπᵢ|²_F + E‖Ǔᵢ − Uπᵢ‖²_{L²(ν)}) + E|Mπ_N|²`: the left side of Proposition 6.6
  (body.tex:915–919), with the maximum over all nodes `k ≤ N`.
  <!-- def-review: APosteriori.discErr 97f001d307a2d1014cdc20fa0fd13e12 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.discErr--claude-auditor--2026-10-19T04_01_12Z.md`).
  <!-- def-review: APosteriori.discErr 97f001d307a2d1014cdc20fa0fd13e12 by=claude-auditor -->
* `Aposteriori.freezeMoment P ν T X Y Z U = T (1 + 2(M_X + M_Y)) + 2(E_Z + E_U)` with
  `M_X = sup_{t ≤ T} E|X_t|²`, `M_Y` likewise, `E_Z = E ∫₀ᵀ |Z_s|²_F ds`, `E_U = E ∫₀ᵀ
  ‖U_s‖²_{L²(ν)} ds`: the solution's `L²`-moment bound on which the constants of Theorem 6.7
  depend (body.tex:940–941), finite for solutions in `𝒮`.
  <!-- def-review: APosteriori.freezeMoment e057858956be37013921512ea09dd506 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.freezeMoment--claude-auditor--2026-10-19T03_51_26Z.md`).
  <!-- def-review: APosteriori.freezeMoment e057858956be37013921512ea09dd506 by=claude-auditor -->

## Paper B: the grid sampling, the freezing defects and the auxiliary tuple of Appendix B (`APosteriori/SampledCand.lean`, `APosteriori/FreezingDefect.lean`, `APosteriori/DiscgapAux.lean`, `APosteriori/NodeHyps.lean`, `APosteriori/WellPosedness/Assumptions.lean`)

* `WellPosedness.tupleNorm θ = |x| + |y| + |z|_F + ‖u‖_{L²(ν)}`: the sum of the four channel norms
  of Assumption 2.3.
  <!-- def-review: MVFBSDEJ.WellPosedness.tupleNorm 9e6a9485ed012ce7eb01d59f8e1546c9 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.tupleNorm--claude-auditor--2026-10-19T03_56_56Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.tupleNorm 9e6a9485ed012ce7eb01d59f8e1546c9 by=claude-auditor -->
* `Aposteriori.DiagonalLipschitzHAt ℱ P t L C`: for strongly `ℱ_t`-measurable square-integrable
  `Θ, Θ'` with laws `μ, μ'`, a.s. `|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ L(tupleNorm(Θ − Θ') +
  W₂(μ, μ'))` at time `t`: the interior bound of Assumption 2.3 at `t` over `𝒟_t`.
  <!-- def-review: APosteriori.DiagonalLipschitzHAt 2a89830a5d5bc13dd477268cba699c28 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.DiagonalLipschitzHAt--claude-auditor--2026-10-19T03_59_31Z.md`).
  <!-- def-review: APosteriori.DiagonalLipschitzHAt 2a89830a5d5bc13dd477268cba699c28 by=claude-auditor -->
* `Aposteriori.sampledTuple ℱ P ν T N X Y Z U i = Θ̌ᵢ = (X_{tᵢ}, Y_{tᵢ}, Žᵢ, Ǔᵢ)`: the grid sampling
  of Definition 6.2 at the node `i`.
  <!-- def-review: APosteriori.sampledTuple 3663911781d8edaf2c7b9d0f0f70a40b by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sampledTuple--claude-auditor--2026-10-19T04_00_26Z.md`).
  <!-- def-review: APosteriori.sampledTuple 3663911781d8edaf2c7b9d0f0f70a40b by=claude-auditor -->
* `Aposteriori.sampledIntegrand ... c i`: the row `c` of `Žᵢ` and the coordinate `c` of `Ǔᵢ`, in
  `ℝᵈ ⊕₂ L²(ν)`.
  <!-- def-review: APosteriori.sampledIntegrand 66699bd5f64469ac7cc9e3604cfd920d by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.sampledIntegrand--claude-auditor--2026-10-19T04_00_22Z.md`).
  <!-- def-review: APosteriori.sampledIntegrand 66699bd5f64469ac7cc9e3604cfd920d by=claude-auditor -->
* `Aposteriori.sampledCand h hτ`: the grid sampling `(X̌, Y̌, Ž, Ǔ, 0)` as a candidate on the grid
  drivers: `X̌ᵢ = X_{tᵢ}`, `Y̌ᵢ = Y_{tᵢ}`, the integrands `(Žᵢ, Ǔᵢ)` and zero martingale.
  <!-- def-review: APosteriori.sampledCand e1caf3e223d1a1dc3eb835069423bf0a by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.sampledCand--claude-auditor--2026-10-19T04_00_11Z.md`).
  <!-- def-review: APosteriori.sampledCand e1caf3e223d1a1dc3eb835069423bf0a by=claude-auditor -->
* `Aposteriori.freezeSq ... i s ω = |δᵢb(s)|² + |δᵢσ(s)|²_F + |δᵢf(s)|² + ‖δᵢh(s, ·)‖²_{L²(ν)}`
  with `b, σ, f` at `(s, Θ_s, μ_s)`, `h` at `(s, Θ⁻_s, μ⁻_s)` and all four at `(tᵢ, Θ̌ᵢ, μ̌ᵢ)`,
  `μ̌ᵢ = Law(Θ̌ᵢ)`; and `Aposteriori.freezeSum = ∑_{i<N} ∫_{tᵢ}^{tᵢ₊₁} E[freezeSq] ds`: the
  defects and the left side of (B:eq:freezesum) (appendices.tex:784–793), in `[0, ∞]`. The tuple
  maps carry conventions: `uLift`'s `0` for a mark function outside `L²(ν)`, `leftLim`'s value
  `X_s` where a path has no left limit, and `lawP2`'s `δ₀` for a state outside `L²`. For a tuple of
  `𝒮` each is reached only on a `dt ⊗ dP`-null set of `(s, ω)` or at a `dt`-null set of times,
  which the integral of `freezeSum` does not see; the sampled tuple `Θ̌ᵢ` is square integrable.
  <!-- def-review: APosteriori.freezeSq 3c0bcba817eb117445f8474b5f7e3e7a by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.freezeSq--claude-auditor--2026-10-19T04_00_01Z.md`).
  <!-- def-review: APosteriori.freezeSq 3c0bcba817eb117445f8474b5f7e3e7a by=claude-auditor -->
  <!-- def-review: APosteriori.freezeSum 398005318447c080646b1e5b0c99911c by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.freezeSum--claude-auditor--2026-10-19T04_00_07Z.md`).
  <!-- def-review: APosteriori.freezeSum 398005318447c080646b1e5b0c99911c by=claude-auditor -->
* `Aposteriori.auxFwdStep a j = b̌_{a,j} τ + Iⱼ(σ̌, ȟ)_{a,j}` and `Aposteriori.auxBwdStep c j =
  f̌_{c,j} τ − Iⱼ(Ž_{c·,j}, Ǔ_{c,j})`, the coefficients read at `tⱼ` along the grid sampling at its
  own laws; `Aposteriori.auxSampled`: `X̄ₖ = X̌₀ + ∑_{j<k} auxFwdStep`, `Ȳₖ = Y̌₀ − ∑_{j<k}
  auxBwdStep`, `Z̄ = Ž`, `Ū = Ǔ`, `M̄ = 0`: the auxiliary tuple of (B:eq:auxcont)
  (body.tex:996–1008). The increments are `HGridDrivers.incr`, `0` off the square-integrable
  `ℱⱼ`-measurable integrands; `auxSampled` is formed under the joint measurability and the square
  integrability of the coefficients along the grid sampling (`HVecTuple.EvalMemLp`), which put
  `(σ̌, ȟ)ⱼ` in that class, and `(Žⱼ, Ǔⱼ)` is in it, so the `0` is not reached there.
  <!-- def-review: APosteriori.auxFwdStep ca93831a246dca8d14ef52c223df83b6 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.auxFwdStep--claude-auditor--2026-10-19T03_59_47Z.md`).
  <!-- def-review: APosteriori.auxFwdStep ca93831a246dca8d14ef52c223df83b6 by=claude-auditor -->
  <!-- def-review: APosteriori.auxBwdStep 8cdb2eed8b69cc96a9272a7405bc3de0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.auxBwdStep--claude-auditor--2026-10-19T03_59_39Z.md`).
  <!-- def-review: APosteriori.auxBwdStep 8cdb2eed8b69cc96a9272a7405bc3de0 by=claude-auditor -->
  <!-- def-review: APosteriori.auxSampled 99d8076223e5269d0720d603e2c97f64 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.auxSampled--claude-auditor--2026-10-19T23_45_11Z.md`).
  <!-- def-review: APosteriori.auxSampled 99d8076223e5269d0720d603e2c97f64 by=claude-auditor -->

Verdict: faithful with representation choices (the conventions of `incr`, `uLift`, `leftLim` and
`lawP2`, not reached for the tuples of the statements).

## Paper B: the closed forms of the sine-terminal benchmark of §8.1.3 (`APosteriori/BenchmarkSineValue.lean`, `APosteriori/BenchmarkSineIntegrand.lean`, `APosteriori/BenchmarkSineRemainder.lean`, `APosteriori/BenchmarkSineCell.lean`, `APosteriori/Def33.lean`, `APosteriori/CoupledFBSDEJ/SineTailConstants.lean`, `LevyStochCalc/Poisson/ProfileCharacter.lean`)

* `LevyStochCalc.Poisson.levyCharIntegrand u x = e^{iux} − 1 − iux`, and
  `CoupledFBSDEJ.sineLevyExponent ν h σ₀ u = −u²σ₀²/2 + ∫ (e^{iuh} − 1 − iuh) dν`: the
  Lévy–Khintchine exponent `ψ(u)` of `σ₀W + ∫ h Ñ`.
  <!-- def-review: LevyStochCalc.Poisson.levyCharIntegrand edbdcb89d293b0e94f883db36e7cce30 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.levyCharIntegrand--claude-auditor--2026-10-19T03_55_02Z.md`).
  <!-- def-review: LevyStochCalc.Poisson.levyCharIntegrand edbdcb89d293b0e94f883db36e7cce30 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.sineLevyExponent 9a52a1e327a70b179745b4d09781f2ea by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.sineLevyExponent--claude-auditor--2026-10-19T03_54_56Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.sineLevyExponent 9a52a1e327a70b179745b4d09781f2ea by=claude-auditor -->
* `Aposteriori.sineStepChar ν σ₀ h₀ τ u = exp(τ ψ(u))`: the one-step characteristic factor
  `φ = E[e^{iu(σ₀ΔW + h₀ΔÑ)}]` of body.tex:1340–1343 at `u = k`.
  <!-- def-review: APosteriori.sineStepChar 2b3f0128ec3a6e492360217079e79aae by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineStepChar--claude-auditor--2026-10-19T03_54_40Z.md`).
  <!-- def-review: APosteriori.sineStepChar 2b3f0128ec3a6e492360217079e79aae by=claude-auditor -->
* `Aposteriori.sineYbar ν β₂ a ε k σ₀ h₀ T X i = A_i X_i + ε Im(Ψ_i e^{ikX_i})`, `A_i = a +
  β₂(T − t_i)`, `Ψ_i = φ^{N−i}`: the printed exact value process (body.tex:1344–1347).
  <!-- def-review: APosteriori.sineYbar f53d2f2de8c4d9833a3fc7c95a417581 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineYbar--claude-auditor--2026-10-19T03_54_44Z.md`).
  <!-- def-review: APosteriori.sineYbar f53d2f2de8c4d9833a3fc7c95a417581 by=claude-auditor -->
* `Aposteriori.sineRot ... X i = Ψ_i e^{ikX_i}`: the rotated character.
  <!-- def-review: APosteriori.sineRot 7d2df9957c842bdb3cbae0ba2af23116 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineRot--claude-auditor--2026-10-19T03_54_34Z.md`).
  <!-- def-review: APosteriori.sineRot 7d2df9957c842bdb3cbae0ba2af23116 by=claude-auditor -->
* `Aposteriori.sineFwdIntegrand ν σ₀ h₀ = (σ₀, h₀) ∈ ℝ ⊕₂ L²(ν)` and
  `Aposteriori.brownianUnit ν j = (e_j, 0)`: the forward integrand and the Brownian unit.
  <!-- def-review: APosteriori.sineFwdIntegrand e373c3e0431d7344226190285f3b1d1c by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineFwdIntegrand--claude-auditor--2026-10-19T03_54_19Z.md`).
  <!-- def-review: APosteriori.sineFwdIntegrand e373c3e0431d7344226190285f3b1d1c by=claude-auditor -->
  <!-- def-review: APosteriori.brownianUnit 3707c2e198dfadfe8e2f0b6dedb4a50d by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.brownianUnit--claude-auditor--2026-10-19T03_53_54Z.md`).
  <!-- def-review: APosteriori.brownianUnit 3707c2e198dfadfe8e2f0b6dedb4a50d by=claude-auditor -->
* `Aposteriori.sineGammaRe ν h₀ k = cos(k h₀) − 1` and `Aposteriori.sineGammaIm ν h₀ k =
  sin(k h₀)` in `L²(ν)`: the real and imaginary parts of the jump profile `e^{ikh₀} − 1`.
  <!-- def-review: APosteriori.sineGammaRe 6e26181ad39d24ca17f7a9ceb2c36bff by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineGammaRe--claude-auditor--2026-10-19T03_54_30Z.md`).
  <!-- def-review: APosteriori.sineGammaRe 6e26181ad39d24ca17f7a9ceb2c36bff by=claude-auditor -->
  <!-- def-review: APosteriori.sineGammaIm 6e26181ad39d24ca1166ef0a94e05df6 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineGammaIm--claude-auditor--2026-10-19T03_54_24Z.md`).
  <!-- def-review: APosteriori.sineGammaIm 6e26181ad39d24ca1166ef0a94e05df6 by=claude-auditor -->
* `Aposteriori.sineZbar ... X i = A_{i+1}(σ₀, h₀) + εkσ₀ Re c (1, 0) + ε Im c (0, cos(kh₀) − 1) +
  ε Re c (0, sin(kh₀))`, `c = Ψ_i e^{ikX_i}`: the closed form of the integrand pair `(Z_i, U_i)`
  that the manuscript describes as "evaluated in closed form through the one-step characteristic
  function" (body.tex:1348–1349); that it is the integrand of every exact solution is
  `sec8_sine_reference`.
  <!-- def-review: APosteriori.sineZbar 0d2e0a84ec0db7bd891684d4725f03dc by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.sineZbar--claude-auditor--2026-10-19T03_54_49Z.md`).
  <!-- def-review: APosteriori.sineZbar 0d2e0a84ec0db7bd891684d4725f03dc by=claude-auditor -->
* `Aposteriori.sineCellRem D σ₀ h₀ k τ i = e^{ikξ_i} − φ − φ(ikσ₀ΔW_i + J(γ))`, `ξ_i` the cell
  increment of `(σ₀, h₀)`, `J(γ)` the cell integral of `e^{ikh₀} − 1`; and
  `Aposteriori.sineDMbar ... X i = ε Im(Ψ_{i+1} e^{ikX_i} R_i)`: the one-step remainder and the
  closed form of the martingale increment `M_{i+1} − M_i` of the exact solution.
  <!-- def-review: APosteriori.sineCellRem 8ce10bd6b71512a9e447a1831ecfbc86 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.sineCellRem--claude-auditor--2026-10-19T03_54_01Z.md`).
  <!-- def-review: APosteriori.sineCellRem 8ce10bd6b71512a9e447a1831ecfbc86 by=claude-auditor -->
  <!-- def-review: APosteriori.sineDMbar ae2a406273c04260caf23a9014d8545d by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineDMbar--claude-auditor--2026-10-19T03_54_14Z.md`).
  <!-- def-review: APosteriori.sineDMbar ae2a406273c04260caf23a9014d8545d by=claude-auditor -->

## Paper B: the state-law case of §2.3 (`APosteriori/StateLaw.lean`, `APosteriori/StateLawTransfer.lean`)

* `Aposteriori.ofStateLaw b σ h f g`: the coefficients `ψ(t, θ, μ) = ψ̃(t, θ, μ^X)`,
  `ψ ∈ {b, σ, h, f}`, with `μ^X = margX μ` the `X`-marginal, and terminal function `g`: "restricting
  the interior law argument to `Law(X_s)`" (body.tex:189–190).
  <!-- def-review: APosteriori.ofStateLaw 0385eb2a96adbe4e7f21ae4e593b0e27 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.ofStateLaw--claude-auditor--2026-10-19T03_56_30Z.md`).
  <!-- def-review: APosteriori.ofStateLaw 0385eb2a96adbe4e7f21ae4e593b0e27 by=claude-auditor -->
* `Aposteriori.StateLawBorel T b σ h f g`, with constructor `.mk`: each `(t, θ, ρ) ↦ ψ̃(t, θ, ρ)`
  Borel on `[0, T] × H × P₂(ℝⁿ)` (Euclidean `W₂`) and `(x, ρ) ↦ g(x, ρ)` Borel: the joint Borel
  measurability of §2.3 in the state-law case.
  <!-- def-review: APosteriori.StateLawBorel 27631ac09f0bbfd70000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawBorel--claude-auditor--2026-10-19T03_55_43Z.md`).
  <!-- def-review: APosteriori.StateLawBorel 27631ac09f0bbfd70000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.StateLawBorel.mk dadd9cd8219df8ee0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawBorel.mk--claude-auditor--2026-10-19T03_55_49Z.md`).
  <!-- def-review: APosteriori.StateLawBorel.mk dadd9cd8219df8ee0000000000000000 by=claude-auditor -->
* `Aposteriori.StateLawLipschitzAt ℱ P t L b σ h f` and `Aposteriori.StateLawLipschitz` (for a.e.
  `t ∈ [0, T]`): for strongly `ℱ_t`-measurable square-integrable `Θ, Θ'` with forward parts
  `X, X'`, a.s. `|δb̃| + |δσ̃|_F + ‖δh̃‖_{L²(ν)} + |δf̃| ≤ L(tupleNorm(Θ − Θ') + W₂(Law X, Law X'))`:
  the interior bound of Assumption 2.3 with the Wasserstein term on `P₂(ℝⁿ)`.
  <!-- def-review: APosteriori.StateLawLipschitzAt eb1c3bb4159d33f1eb79823ad7065aaa by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawLipschitzAt--claude-auditor--2026-10-19T03_56_01Z.md`).
  <!-- def-review: APosteriori.StateLawLipschitzAt eb1c3bb4159d33f1eb79823ad7065aaa by=claude-auditor -->
  <!-- def-review: APosteriori.StateLawLipschitz eb1c3bb4159d33f1e74ce58e5b392a6a by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawLipschitz--claude-auditor--2026-10-19T03_55_54Z.md`).
  <!-- def-review: APosteriori.StateLawLipschitz eb1c3bb4159d33f1e74ce58e5b392a6a by=claude-auditor -->
* `Aposteriori.StateLawOffDiagonal T L_μ b σ h f`, with constructor `.mk`:
  `‖ψ̃(t, θ, ρ) − ψ̃(t, θ, ρ')‖ ≤ L_μ W₂(ρ, ρ')` for `t ∈ [0, T]`, all `θ` and `ρ, ρ' ∈ P₂(ℝⁿ)`: the
  interior bound of Assumption C.1 in the state-law case.
  <!-- def-review: APosteriori.StateLawOffDiagonal 2e2271387018ef8e0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawOffDiagonal--claude-auditor--2026-10-19T03_56_07Z.md`).
  <!-- def-review: APosteriori.StateLawOffDiagonal 2e2271387018ef8e0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.StateLawOffDiagonal.mk 7b8db69c0482c94c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawOffDiagonal.mk--claude-auditor--2026-10-19T03_56_12Z.md`).
  <!-- def-review: APosteriori.StateLawOffDiagonal.mk 7b8db69c0482c94c0000000000000000 by=claude-auditor -->
* `Aposteriori.coeffModulusSL T ψ τ`: the growth-weighted time modulus of `ψ̃` with weight
  `1 + |θ|_H + W₂(ρ, δ₀)`, `ρ ∈ P₂(ℝⁿ)`; `Aposteriori.StateLawTimeRegular`: the maximum over the four
  coefficients tends to `0` as `τ → 0⁺`: Assumption 6.4 in the state-law case.
  <!-- def-review: APosteriori.coeffModulusSL 69504f77bd53202ba41e63fb1baad1e6 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.coeffModulusSL--claude-auditor--2026-10-19T03_56_24Z.md`).
  <!-- def-review: APosteriori.coeffModulusSL 69504f77bd53202ba41e63fb1baad1e6 by=claude-auditor -->
  <!-- def-review: APosteriori.StateLawTimeRegular 1b098935688371051c7a000dd44be0e3 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawTimeRegular--claude-auditor--2026-10-19T03_56_18Z.md`).
  <!-- def-review: APosteriori.StateLawTimeRegular 1b098935688371051c7a000dd44be0e3 by=claude-auditor -->

Verdict: faithful.

## Paper B: progressive tuples and cross-evaluation (`APosteriori/WellPosedness/Existence/WPZero.lean`, `APosteriori/WellPosedness/System/CrossEval.lean`, `APosteriori/WellPosedness/System/HilbertW2Space.lean`)

* `WellPosedness.Existence.ProgTuple ℱ P ν T X Y Z U`, with constructor `.mk`: `X, Y` adapted with
  right-continuous paths at every time, `Z` jointly and progressively measurable, `U` jointly and
  marked progressively measurable, both of finite energy on `[0, T]`: the progressive tuples along
  which `CoeffRegular` reads the coefficients.
  <!-- def-review: MVFBSDEJ.WellPosedness.Existence.ProgTuple f8659178ce7276550000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Existence.ProgTuple--claude-auditor--2026-10-19T03_53_16Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.Existence.ProgTuple f8659178ce7276550000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.Existence.ProgTuple.mk 91d4cf273bd63c2c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Existence.ProgTuple.mk--claude-auditor--2026-10-19T03_53_20Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.Existence.ProgTuple.mk 91d4cf273bd63c2c0000000000000000 by=claude-auditor -->
* `WellPosedness.System.CrossEval ℱ P T C X Y Z U γ`, with constructor `.mk`: along the tuple, the
  drift, diffusion and driver processes of `C` are jointly and progressively measurable, and `γ` is
  a jointly measurable, marked progressively measurable representative of `e ↦ h(s, Θ_s, e, μ_s)`
  in `L²(ν)` for a.e. `s ∈ [0, T]`, a.s. The first part is the progressive measurability of the
  coefficient evaluations of §2.4 (body.tex:223–224; the first line of (2.5) in the well-posedness
  paper). The jump part departs from the jump half of that sentence: it asks a marked progressive
  `L²(ν)` representative at `(Θ_s, μ_s)`, weaker than the predictability of the jump coefficient at
  `(Θ⁻_s, μ⁻_s)`, which is `sec2_predictable_jump`.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.CrossEval e1db0cc7db4708710000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.CrossEval--claude-auditor--2026-10-19T03_53_27Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.CrossEval e1db0cc7db4708710000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.System.CrossEval.mk d5755d6547b57eb60000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.CrossEval.mk--claude-auditor--2026-10-19T03_53_32Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.CrossEval.mk d5755d6547b57eb60000000000000000 by=claude-auditor -->
* `WellPosedness.Existence.CoeffRegular ℱ P T C`: every tuple of `ProgTuple` has some `γ` with
  `CrossEval`: the progressive measurability of the coefficient evaluations along those tuples, the
  law argument being the tuple's law at each time, with the jump half weakened as in `CrossEval`.
  A tuple of `𝒮`, extended off `[0, T]` by `0` before `0` and by its value at `T` after
  (`exists_adapted_rightCont_extension`), is a `ProgTuple`, and the coefficient processes see only
  `[0, T]`.
  <!-- def-review: MVFBSDEJ.WellPosedness.Existence.CoeffRegular 74bd12994c7599d5fefcbcb42ba10cbe by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Existence.CoeffRegular--claude-auditor--2026-10-19T03_53_08Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.Existence.CoeffRegular 74bd12994c7599d5fefcbcb42ba10cbe by=claude-auditor -->
* `WellPosedness.System.P2WH.instMeasurableSpace`: the Borel σ-algebra of the Hilbert-norm
  2-Wasserstein topology on `P₂(H)`, the σ-algebra of "Borel law flows".
  <!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH.instMeasurableSpace 80bb9d815e50f42553ee1291a5da7bae by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.P2WH.instMeasurableSpace--claude-auditor--2026-10-19T03_53_37Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH.instMeasurableSpace 80bb9d815e50f42553ee1291a5da7bae by=claude-auditor -->

Verdict: faithful with representation choices; the jump half of `CrossEval` and `CoeffRegular`
weaker than the printed predictability, which is `sec2_predictable_jump`.

## Paper B: the law-flow hypotheses of §2.2 (`APosteriori/WellPosedness/System/LawFlow.lean`, `APosteriori/WellPosedness/System/HilbertW2Space.lean`)

* `WellPosedness.System.CadlagPredTuple ℱ P ν T X Y Z U`, with constructor `.mk`: `X, Y` adapted
  with right-continuous paths having left limits everywhere, `Z, U` predictable (marked predictable
  for `U`), and every coordinate of finite energy on `[0, T]`: the hypotheses of Lemma A.1 of the
  well-posedness paper.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.CadlagPredTuple 36dfb143d7b151d50000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.CadlagPredTuple--claude-auditor--2026-10-19T04_07_29Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.CadlagPredTuple 36dfb143d7b151d50000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.System.CadlagPredTuple.mk 984b72f0b09f1f3b0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.CadlagPredTuple.mk--claude-auditor--2026-10-19T04_07_40Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.CadlagPredTuple.mk 984b72f0b09f1f3b0000000000000000 by=claude-auditor -->
* `Law.P2.toP2WH μ`: a law of finite second moment on the tuple space as a point of `P2WH`, the
  same laws with the Hilbert-norm 2-Wasserstein distance.
  <!-- def-review: MVFBSDEJ.Law.P2.toP2WH 9f66cfadccaf0b20fcfc2344d158d542 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2.toP2WH--claude-auditor--2026-10-19T04_07_17Z.md`).
  <!-- def-review: MVFBSDEJ.Law.P2.toP2WH 9f66cfadccaf0b20fcfc2344d158d542 by=claude-auditor -->

Verdict: faithful.

## Paper B: the scheme with a source and the homotopy (`APosteriori/CoupledFBSDEJ/HGridStability.lean`, `APosteriori/CoupledFBSDEJ/HGridPertHalves.lean`, `APosteriori/CoupledFBSDEJ/HGridVectorSources.lean`, `APosteriori/CoupledFBSDEJ/HGridVectorStabilityPert.lean`, `APosteriori/HVecSolves.lean`, `APosteriori/HVecHomotopy.lean`, `APosteriori/PaperSpec/AppA.lean`)

* `CoupledFBSDEJ.HPerturbation D`, with constructor and fields `χ, γ, φ, ζ`: square-integrable
  adapted perturbation data of one coordinate pair, the drift defects `χᵢ` and the
  `H`-valued forward-integrand defects `γᵢ` and the driver defects `φᵢ` (all `ℱᵢ`-measurable) and
  the `ℱ_N`-measurable terminal defect `ζ`: the source channels of (B:eq:pfwd)–(B:eq:pbwd).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation c888562a397aee0c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation c888562a397aee0c0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.mk 230686f9404cb7870000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.mk--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.mk 230686f9404cb7870000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.χ 12d6a8e7e5ea1749723a0ce1aef5d816 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.χ--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.χ 12d6a8e7e5ea1749723a0ce1aef5d816 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.γ 8ade62cd51c703a9a1c93ce2046cede7 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.γ--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.γ 8ade62cd51c703a9a1c93ce2046cede7 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.φ 12d6a8e7e5ea17496fb6ceae20f03551 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.φ--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.φ 12d6a8e7e5ea17496fb6ceae20f03551 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.ζ 7a321bc9a643b2e2cbb0aa81b48e67c1 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.ζ--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.ζ 7a321bc9a643b2e2cbb0aa81b48e67c1 by=claude-auditor -->
* `HPerturbation.χv, φv, ζv`: the classes of `χᵢ, φᵢ, ζ` in `L²(P)`; `HPerturbation.eγ i =
  E‖γᵢ‖²`: the energy of the integrand defect.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.χv bbbba86c11e27f2124a42704c6cde96b by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.χv--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.χv bbbba86c11e27f2124a42704c6cde96b by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.φv bbbba86c11e27f21751394ad5e9fcee2 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.φv--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.φv bbbba86c11e27f21751394ad5e9fcee2 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.ζv 1e0ed0ee73768862eacbc5ea2ba6e2c9 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.ζv--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.ζv 1e0ed0ee73768862eacbc5ea2ba6e2c9 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.eγ 1f6f311c899de39798ac20caab7e171e by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.eγ--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.eγ 1f6f311c899de39798ac20caab7e171e by=claude-auditor -->
* `HPerturbation.ofHalves P Q`: the perturbation data with the forward defects `(χ, γ)` of `P` and
  the backward defects `(φ, ζ)` of `Q`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.ofHalves fa25adcf1cf1689b2cc2ba2678339013 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.ofHalves--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.ofHalves fa25adcf1cf1689b2cc2ba2678339013 by=claude-auditor -->
* `HFwdPert.zero`, `HBwdPert.zero`: the zero forward and backward defects; the `Sub` instances of
  `HFwdPert`, `HBwdPert` and `HVecPert`: the componentwise differences `χ − χ'`, `γ − γ'`,
  `φ − φ'`, `ζ − ζ'` on every coordinate.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.zero 6a323baf13f96f5879a861fa4adf32b8 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert.zero--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.zero 6a323baf13f96f5879a861fa4adf32b8 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.zero 192dab4919a9608fbb3ff80bb79c6ab6 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HBwdPert.zero--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.zero 192dab4919a9608fbb3ff80bb79c6ab6 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.instSub 08a096391f2e803cabc5f43d192d0418 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert.instSub--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.instSub 08a096391f2e803cabc5f43d192d0418 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.instSub bf6bc499fafda2265b130fd328621803 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HBwdPert.instSub--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.instSub bf6bc499fafda2265b130fd328621803 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.instSub ea18187ea24c2a8d6e8f25637457d6d8 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.instSub--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.instSub ea18187ea24c2a8d6e8f25637457d6d8 by=claude-auditor -->
* `HVecPert.fwdPert a`, `HVecPert.bwdPert c`: the perturbation data of the forward coordinate `a`
  (zero backward defects) and of the backward coordinate `c` (zero forward defects).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.fwdPert 30e87bc571fc9fa333915807631e7323 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.fwdPert--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.fwdPert 30e87bc571fc9fa333915807631e7323 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.bwdPert 2d796222a09b029f09f5f106fd71d59c by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.bwdPert--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.bwdPert 2d796222a09b029f09f5f106fd71d59c by=claude-auditor -->
* `HVecPert.pχ i = ∑ₐ E|χ_{a,i}|²`, `pγ i = ∑ₐ E‖γ_{a,i}‖²`, `pφ i = ∑_c E|φ_{c,i}|²`,
  `pζ = ∑_c E|ζ_c|²`, `pnode i = pχ i + pγ i + pφ i`, `normSq = ∑ᵢ τ pnode i`: the energies of the
  source and the perturbation norm `𝒫 = ∑ᵢ τ (E|χᵢ|² + E‖γᵢ‖² + E|φᵢ|²)` of Proposition 3.5, with
  the terminal energy `E|ζ|²` kept separate.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pχ aade8124c824ad90f88f4b16b03ce3b4 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.pχ--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pχ aade8124c824ad90f88f4b16b03ce3b4 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pγ aade8124c824ad905a7b2991011d585b by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.pγ--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pγ aade8124c824ad905a7b2991011d585b by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pφ aade8124c824ad90136e5f74c9fae9bf by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.pφ--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pφ aade8124c824ad90136e5f74c9fae9bf by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pζ dc32d82213097543637b279d7f4e2671 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.pζ--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pζ dc32d82213097543637b279d7f4e2671 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pnode aade8124c824ad90df77ed83ef75e271 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.pnode--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pnode aade8124c824ad90df77ed83ef75e271 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.normSq dc32d8221309754395e6b68b800d9f68 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.normSq--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.normSq dc32d8221309754395e6b68b800d9f68 by=claude-auditor -->
* `HVecTuple.Solves C T s Θ`, with constructor: `Θ` satisfies, almost surely, the perturbed scheme
  (B:eq:pfwd)–(B:eq:pbwd) of the coefficients `C` evaluated at the nodes along `Θ` and its laws,
  with the source `s`: `X_{i+1} = X_i + τ(b_i + χ_i) + Iᵢ(σ_i + γ_i)`,
  `Y_{i+1} = Y_i − τ(f_i − φ_i) + Iᵢ Z_i + ΔM_i`, `Y_N = g(X_N, Law X_N) + ζ`, on every
  coordinate. The sign of `φ` is the printed convention ("`+φ_i τ` against `−f'_i τ`").
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Solves 197ee4997231ef480000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.Solves--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Solves 197ee4997231ef480000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Solves.mk 19fd45cbeabf86b80000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.Solves.mk--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Solves.mk 19fd45cbeabf86b80000000000000000 by=claude-auditor -->
* `PaperSpec.B.GridWP D C T`: for every adapted `L²` source and every `ℱ₀`-measurable `L²` initial
  datum the scheme of `C` with that source has a solution with that initial value almost surely,
  and every other such solution is at `Dπ`-distance `0` from it: "well-posed in `𝒮_π`". Choices:
  the datum ranges over every `ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)`, the form the continuation of Appendix A.3
  uses, of which the `ξ₀` of Assumption 2.2 is one instance; the drivers `D` are arbitrary
  `HGridDrivers` (broader), the paper's being `levyL2GridDriversEnl` of step `T/N`; uniqueness is
  `Dπ = 0`, equality of the states, integrands and terminal martingales almost everywhere, which
  gives the martingales at every node (`E|δMₖ|² ≤ E|δM_N|²`): the identification of `𝒮_π`.
  <!-- def-review: APosteriori.PaperSpec.GridWP f9dd9f72c33683ebb11100c92e44e924 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.GridWP--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: APosteriori.PaperSpec.GridWP f9dd9f72c33683ebb11100c92e44e924 by=claude-auditor -->
* `Coeffs.lincomb C₀ C₁ a₀ a₁ = a₀ C₀ + a₁ C₁` componentwise (terminal function included), and
  `Coeffs.interp C₀ C₁ λ = (1 − λ) C₀ + λ C₁`: the printed `𝒢^λ = (1−λ) 𝒢_lin + λ 𝒢_sch`.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.lincomb dbf4ea45a6fe194da4a88b7e2cb6ffd0 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.Coeffs.lincomb--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.lincomb dbf4ea45a6fe194da4a88b7e2cb6ffd0 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.interp 88eaf8b658ef35d4fe151733dcb975f2 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.Coeffs.interp--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.interp 88eaf8b658ef35d4fe151733dcb975f2 by=claude-auditor -->

Verdict: faithful with representation choices; `GridWP` broader in the drivers and the initial
datum.

## Paper B: the NIG mark distribution of §8.1.6 (`APosteriori/PaperSpec/Sec8NIG.lean`)

* `PaperSpec.B.nigK1 z = ∫_{t>0} e^{−z cosh t} cosh t dt`: the integral representation
  `K_ν(z) = ∫₀^∞ e^{−z cosh t} cosh(νt) dt` of the modified Bessel function of the second kind
  at `ν = 1`, valid for `z > 0`; for `z ≤ 0` the integrand is not integrable and the value is the
  Bochner convention `0`, which no statement uses (the density evaluates it at `α|e| > 0`).
  <!-- def-review: APosteriori.PaperSpec.nigK1 29fbc050c7ff42ca607330a3fe9624a8 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.nigK1--claude-auditor--2026-10-19T03_42_24Z.md`).
  <!-- def-review: APosteriori.PaperSpec.nigK1 29fbc050c7ff42ca607330a3fe9624a8 by=claude-auditor -->
* `PaperSpec.B.nigDensity α δ e = (δα/π) K₁(α|e|)/|e|` for `e ≠ 0` and `0` at `e = 0`: the
  printed density of `ν₀` (body.tex:1455).
  <!-- def-review: APosteriori.PaperSpec.nigDensity b36ac5132ab71a9c9d7a5320830f0f20 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.nigDensity--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: APosteriori.PaperSpec.nigDensity b36ac5132ab71a9c9d7a5320830f0f20 by=claude-auditor -->
* `PaperSpec.B.nigMeasure α δ`: Lebesgue measure with that density, the printed `ν₀` on
  `ℝ∖{0}` as a measure on `ℝ` without mass at `0`.
  <!-- def-review: APosteriori.PaperSpec.nigMeasure ea818ead5580ae3c1d03dbf78bd99253 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.nigMeasure--claude-auditor--2026-10-19T03_42_24Z.md`).
  <!-- def-review: APosteriori.PaperSpec.nigMeasure ea818ead5580ae3c1d03dbf78bd99253 by=claude-auditor -->
* `PaperSpec.B.nigMixDensity α a v = a (2πv³)^{−1/2} exp(aα − a²/(2v) − α²v/2)` for `v > 0` and
  `0` otherwise: the inverse-Gaussian density `(λ/(2πv³))^{1/2} exp(−λ(v − μ)²/(2μ²v))` with mean
  `μ = a/α` and shape `λ = a²`.
  <!-- def-review: APosteriori.PaperSpec.nigMixDensity b36ac5132ab71a9cb7c82b4e70b402a7 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.nigMixDensity--claude-auditor--2026-10-19T03_42_24Z.md`).
  <!-- def-review: APosteriori.PaperSpec.nigMixDensity b36ac5132ab71a9cb7c82b4e70b402a7 by=claude-auditor -->
* `PaperSpec.B.nigMixMeasure α a`: Lebesgue measure with that density, the law of `V` in the
  printed mixture at `a = δτ`.
  <!-- def-review: APosteriori.PaperSpec.nigMixMeasure ea818ead5580ae3c0a921123e2496c78 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.nigMixMeasure--claude-auditor--2026-10-19T03_42_24Z.md`).
  <!-- def-review: APosteriori.PaperSpec.nigMixMeasure ea818ead5580ae3c0a921123e2496c78 by=claude-auditor -->

## Paper B: monotonicity in the state-law case (`APosteriori/PaperSpec/Sec2StateLawMono.lean`)

* `PaperSpec.B.stateLawPairing G b̃ σ̃ h̃ f̃ t θ θ' ρ ρ'`:
  `⟨δb̃, Gᵀ δy⟩ + ⟨δσ̃, Gᵀ δz⟩_F + ⟨−δf̃, G δx⟩ + ∫_E ⟨δh̃(e), Gᵀ δu(e)⟩ ν(de)`, each coefficient at
  `(t, θ, ρ)` and `(t, θ', ρ')` with `ρ, ρ'` laws on `ℝⁿ`: the pairing of (2.7) with `pairing27`'s
  form and channel conventions.
  <!-- def-review: APosteriori.PaperSpec.stateLawPairing 0ac199eab3e31ab7661dc06f32fdcf3a by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.stateLawPairing--claude-auditor--2026-10-19T03_56_51Z.md`).
  <!-- def-review: APosteriori.PaperSpec.stateLawPairing 0ac199eab3e31ab7661dc06f32fdcf3a by=claude-auditor -->
* `PaperSpec.B.StateLawMono27At ℱ P t G β₁ β₂ b̃ σ̃ h̃ f̃`: for all `(Θ, μ), (Θ', μ') ∈ 𝒟_t`, the
  state-law pairing at `(Θ, Law X)`, `(Θ', Law X')` is integrable and its expectation is at most
  the right-hand side of `Mono27At`, word for word: (2.7) at `t` in the state-law case.
  <!-- def-review: APosteriori.PaperSpec.StateLawMono27At 080fa0aaa41d9b2c6b34c4b1a3c5827b by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.StateLawMono27At--claude-auditor--2026-10-19T03_56_45Z.md`).
  <!-- def-review: APosteriori.PaperSpec.StateLawMono27At 080fa0aaa41d9b2c6b34c4b1a3c5827b by=claude-auditor -->
* `PaperSpec.B.StateLawAssumption25 ℱ P T G α β₁ β₂ b̃ σ̃ h̃ f̃ g`, with constructor `.mk`: the
  fields of `Assumption25` with `C.g` replaced by `g` (terminal inequality, unchanged), the interior
  inequality replaced by `StateLawMono27At` at almost every `t ∈ [0, T]`, and the admissible
  constants: Assumption 2.5 in the state-law case.
  <!-- def-review: APosteriori.PaperSpec.StateLawAssumption25 e588e40dc01111270000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.StateLawAssumption25--claude-auditor--2026-10-19T03_56_35Z.md`).
  <!-- def-review: APosteriori.PaperSpec.StateLawAssumption25 e588e40dc01111270000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.PaperSpec.StateLawAssumption25.mk f20613a92f2c4d8f0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.StateLawAssumption25.mk--claude-auditor--2026-10-19T03_56_40Z.md`).
  <!-- def-review: APosteriori.PaperSpec.StateLawAssumption25.mk f20613a92f2c4d8f0000000000000000 by=claude-auditor -->

Verdict: faithful.

## Paper B: the benchmark with nonlinear mean dependence of §8.2.2 (`APosteriori/BenchmarkMean.lean`, `APosteriori/NonlinearMean.lean`)

* `Coeffs.addMeanDriver C φ`: the coefficients `C` with the driver `f(t, θ, μ) + φ(m_X(μ))`,
  `m_X(μ)` the state channel of the mean of the tuple law (`tupleMean`), and the drift, diffusion,
  jump coefficient and terminal function of `C` unchanged. It is the "added law term" of §8.2.2
  (`body.tex:1617`) for an arbitrary `φ : ℝⁿ → ℝᵐ`; the law enters only through the state mean,
  which along a diagonal input is `𝔼X`.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.addMeanDriver 478ffe6a08b15a6065190c3a2e00e4db by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.Coeffs.addMeanDriver--claude-auditor--2026-10-19T03_54_32Z.md`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.addMeanDriver 478ffe6a08b15a6065190c3a2e00e4db by=claude-auditor -->
* `benchMeanCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀ φ = (benchCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀).addMeanDriver φ`:
  the linear benchmark of §8.1.1 with the driver `β₂ G x + c̄ G m_X(μ) + φ(m_X(μ))`.
  <!-- def-review: APosteriori.benchMeanCoeffs 3473ccc0d657e87e53db72fc9b06fb3e by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.benchMeanCoeffs--claude-auditor--2026-10-19T03_54_00Z.md`).
  <!-- def-review: APosteriori.benchMeanCoeffs 3473ccc0d657e87e53db72fc9b06fb3e by=claude-auditor -->
* `nonlinMeanDriver λ`: `x ↦ λ tanh(x₀ / (1/2)) e₀` on `ℝ¹`, the added term `λ tanh(m/0.5)` of
  §8.2.2 (`body.tex:1612`) as a map `ℝ¹ → ℝ¹`.
  <!-- def-review: APosteriori.nonlinMeanDriver cf2b65ca114df2977cd728d304bdb133 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.nonlinMeanDriver--claude-auditor--2026-10-19T03_54_27Z.md`).
  <!-- def-review: APosteriori.nonlinMeanDriver cf2b65ca114df2977cd728d304bdb133 by=claude-auditor -->
* `nonlinMeanCoeffs ν λ` (finite `ν`):
  `benchMeanCoeffs ν 1 (1/5) (1/5) (1/5) 1 1 (σ₀ = 1/2) (h₀ = 1/2) (nonlinMeanDriver λ)`, that is
  `b = 0.2m − y`, `σ = 0.5 − z`, `h = 0.5 − u`, `f = x + 0.2m + λ tanh(m/0.5)` and
  `g(x, ρ) = x + 0.2 𝔟(ρ)`, `m` the state mean of the tuple law and `𝔟(ρ)` the barycentre of the
  terminal law: the printed benchmark entry by entry (`body.tex:1608–1613`). `h₀ = 1/2` is the
  constant function in `L²(ν)`, which needs `ν` finite; unit-rate Poisson noise is `ν = δ` of mass
  one.
  <!-- def-review: APosteriori.nonlinMeanCoeffs 03ca6b6f1c0a0835eaeb2c02f6a1d17f by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.nonlinMeanCoeffs--claude-auditor--2026-10-19T03_54_13Z.md`).
  <!-- def-review: APosteriori.nonlinMeanCoeffs 03ca6b6f1c0a0835eaeb2c02f6a1d17f by=claude-auditor -->

## The two-source stability of Proposition 3.5 (`APosteriori/PaperSpec/AppAThreshold.lean`)

Manuscript (`appendices.tex:637–641`, the proof of Lemma A.2): Proposition 3.5 is applied "to the
solutions driven by `s¹` and `s²`. Its proof uses only their difference equations, so neither tuple
need solve the unperturbed scheme; the perturbation data are `s¹ − s²`".

* `PaperSpec.B.TwoSourceStability τs Cs`: for every system of the class (on the enlarged basis,
  `n, m ≥ 1`, `T > 0`, coefficients with (2.3) and Assumptions 2.2–2.5 at `L, α, β₁, β₂, G`, initial
  datum `ξ₀`), `τs > 0` at these data, and on every grid with `0 < T/N < τs` and Convention 3.1, any
  two tuples `Θ₁, Θ₂` of the perturbed scheme (`IsPerturbedScheme` with data `pert₁, pert₂`), both
  following the coefficients, `Θ₁` starting at `ξ₀`, satisfy `Dπ(Θ₁, Θ₂) ≤ Cs · (E|X¹₀ − X²₀|² +
  E|ζ² − ζ¹|² + ∑ᵢ τ (E|χ² − χ¹|² + E‖γ² − γ¹‖² + E|φ² − φ¹|²))`. This is the bound (3.6) of
  Proposition 3.5 with the exact solution replaced by a second perturbed tuple and the data by the
  difference; `τs` and `Cs` are functions of `(L, T, ‖G‖, c_G, α, β₁, β₂)` and the rank case, as
  Proposition 3.5's constants are. The second tuple's initial value is free and enters through
  `E|X¹₀ − X²₀|²`; the sign convention `pert₂ − pert₁` is immaterial, the terms being squares.

Verdict: faithful with representation choices.
<!-- def-review: APosteriori.PaperSpec.TwoSourceStability b9e12a3d1c923658b5c6429d0ca690d0 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.TwoSourceStability--claude-auditor--2026-10-19T09_31_44Z.md`).
<!-- def-review: APosteriori.PaperSpec.TwoSourceStability b9e12a3d1c923658b5c6429d0ca690d0 by=claude-auditor -->

## Paper B: the stochastic basis of §2.1 (`B:sec2:basis`)

Manuscript (`body.tex` at `9d76681b`, lines 131–153): on `[0, T]` a filtered probability space
carries a `d`-dimensional Brownian motion `W` and a Poisson random measure `N` on `[0, T] × E`
independent of `W`, with intensity `dt ν(de)` over a σ-finite, countably generated mark space, and
the compensated measure `Ñ = N − dt ν`; the filtration is the usual augmentation of the one
generated by `W`, `N` and an independent initial σ-algebra `ℱ₀`, which carries any auxiliary
randomness of a numerical candidate; Assumptions 2.2–2.5 are imposed on this enlarged basis; a
solution has `X_t ∈ ℝⁿ`, `Y_t ∈ ℝᵐ`, `Z_t ∈ ℝ^{m×d}`, `U_t ∈ L²(ν; ℝᵐ)`, `Θ_t = (X_t, Y_t, Z_t,
U_t)` with law `μ_t`, and `Θ⁻_s = (X_{s−}, Y_{s−}, Z_s, U_s)` with law `μ⁻_s`. The separability of
`L²(ν; ℝᵐ)` and the predictable representation property of the enlarged filtration (lines 134–135,
140–143) are the claim `B:sec2:prp-enlargement`.

* `Driver.LevyDriver P d ν`: a `d`-dimensional Brownian motion `W` and a Poisson random measure `N`
  of intensity `dt ⊗ ν`, `ν` σ-finite, on one probability space, with `σ(W)` independent of `σ(N)`:
  the pair `(W, N)` of lines 131–134. The countable generation of the mark space is a hypothesis of
  the statements (`MeasurableSpace.CountablyGenerated E`), and the compensated measure `Ñ` enters
  through the compensated integrals and grid increments the statements build on `N`.
  <!-- def-review: LevyStochCalc.Driver.LevyDriver 62718398086e79200000000000000000 by=claude-author source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->
* `Enlarged.initJoint 𝒢₀ D h𝒢₀`: `t ↦ ℱ^{W,N}_t ⊔ 𝒢₀`, the filtration generated by `W`, `N` and the
  initial σ-algebra `𝒢₀`, the paper's `ℱ₀` (line 137).
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-author source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->
* `Enlarged.enlJoint 𝒢₀ D h𝒢₀`: the right-continuous version of `initJoint`, frozen before time `0`
  and augmented by the null sets: the usual augmentation of line 137. The independence of `ℱ₀` from
  `(W, N)` is the hypothesis `hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P` of every statement over this
  filtration; that `ℱ₀` carries the auxiliary randomness of a candidate (lines 138–139) is a reading
  of its role, not an object. 'Assumptions 2.2–2.5 below are imposed on this enlarged basis' (line
  144): the statements pass `enlJoint 𝒢₀ D h𝒢₀` as the filtration of `Assumption22`, `Assumption23`
  and `Assumption25`.
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.enlJoint c9ac55281f8264f87e82c4bf9bff8a94 by=claude-author source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->
* `System.TupleH ν n m d`: `ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`, the matrix channel with the Frobenius
  norm: the values of `Θ_t` (lines 148–151). The product carries the maximum of the channel norms;
  the Hilbert norm enters through `toL2` and `w2H` where a statement needs it.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleH fd49e3c7112f415532925681da98a93f by=claude-author source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->
* `System.tupleAt ν X Y Z U s ω`: `Θ_s(ω)` read from the coordinate processes, the jump channel the
  `L²(ν)` class of `e ↦ U_s(ω, e)` (`uLift`, `0` off `L²(ν)`, a value a tuple of finite marked
  energy meets only on a `dt ⊗ dP`-null set).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.tupleAt 5c7223a86c8e2dcd94922741f04aaf78 by=claude-author source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->
* `System.leftLimProc X i s ω`: the left limit `X_{i,s−}(ω)`; `tupleAt` of the left limits of `X`,
  `Y` with `Z_s`, `U_s` unchanged is `Θ⁻_s` (line 152). Where a path has no left limit Mathlib's
  `leftLim` returns `X_s(ω)`, reached only on the null set of paths the solution notion excludes.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-author source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->
* `Law.lawP2 P Θ`: the law in `P₂` of a square-integrable random element, the Dirac mass at `0`
  otherwise: `μ_t = Law(Θ_t)` and `μ⁻_s = Law(Θ⁻_s)` (lines 151–153), the junk value not reached for
  the square-integrable tuples of the statements.
  <!-- def-review: MVFBSDEJ.Law.lawP2 ed84cd1114f294f90f45b5f95750d4cf by=claude-author source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->

Verdict: faithful with representation choices (the maximum norm on `H`; the junk values of `uLift`,
`leftLim` and `lawP2`, not reached for the tuples of the statements; the independence of `ℱ₀` a
hypothesis of the statements).

## Paper B: the coefficient maps of §2.3 (`B:sec2:coefficients`)

Manuscript (`body.tex` at `9d76681b`, lines 169–188): the interior coefficients may depend on the
law of the full tuple, a probability measure on `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`; `b, σ, h, f :
[0, T] × H × P₂(H) → ℝⁿ, ℝ^{n×d}, L²(ν; ℝⁿ), ℝᵐ` and `g : ℝⁿ × P₂(ℝⁿ) → ℝᵐ` are, as in the companion
paper, deterministic jointly Borel functions of their displayed arguments, randomness entering only
through the inputs; the jump coefficient is read through the representative `h(t, θ, μ)(e) = h(t, θ,
e, μ)`, so that `h(s, Θ⁻_s, e, μ⁻_s) = h(s, X_{s−}, Y_{s−}, Z_s, U_s, e, μ⁻_s)`.

* `System.Coeffs ν n m d`: the five maps with these signatures, time ranging over `ℝ` (only `[0, T]`
  enters the statements), `σ` valued in `EuclideanSpace ℝ (Fin n × Fin d)` (Frobenius norm), `h` in
  `L²(ν; ℝⁿ)`, the law argument in `P2 (TupleH ν n m d)`, `g` a function of a point of `ℝⁿ` and a
  law of `P₂(ℝⁿ)`. The maps take no sample argument, so they are deterministic and randomness enters
  only through their inputs, as printed. No measurability is part of the structure.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs fd49e3c7112f41550000000000000000 by=claude-author source=B:sec2:coefficients@0b7ed02c73dfd949eaa2125c1c830964befcaf18377a54e9605b08877e0e0934 -->
* `Spec.JointBorel T C`: each of `b, σ, h, f` Borel on `[0, T] × H × P₂(H)`, `h` into `L²(ν; ℝⁿ)`,
  and `g` Borel on `ℝⁿ × P₂(ℝⁿ)`, the spaces of laws with the 2-Wasserstein distances of the Hilbert
  norm of `H` and of the Euclidean norm: 'jointly Borel functions of their displayed arguments',
  assumed by the statements that use it. The pointwise reading `h(t, θ, e, μ)` of lines 182–187 is,
  in the Lean, the `L²(ν)` element `C.h t θ μ` read through a representative: along a solution the
  statements fix a jointly measurable `γ` representing `e ↦ h(s, Θ⁻_s, e, μ⁻_s)` in `L²(ν)` for
  almost every `s` (`PaperAdmissible`, in the solution notion of `B:eq:mvfbsdej`).
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel 6f73c7a1734b55b30000000000000000 by=claude-author source=B:sec2:coefficients@0b7ed02c73dfd949eaa2125c1c830964befcaf18377a54e9605b08877e0e0934 -->

Verdict: faithful with representation choices (time on `ℝ`; the jump coefficient `L²(ν)`-valued, its
pointwise reading through a representative fixed along the solution).

## Paper B: the continuous solution class of §2.3 (`B:sec2:solution-class`)

Manuscript (`body.tex` at `9d76681b`, lines 193–205): `S²(0, T; ℝʲ)` the càdlàg adapted `V` with
`sup_{t ≤ T} E|V_t|² < ∞`, `H²_W` the predictable `Z` with `E ∫₀ᵀ |Z_t|²_F dt < ∞`, `H²_N` the
predictable `U` with `E ∫₀ᵀ ‖U_t‖²_{L²(ν)} dt < ∞`; `Θ` is a square-integrable solution of (1.1) if
it solves the equations and lies in `𝒮 = S²(ℝⁿ) × S²(ℝᵐ) × H²_W × H²_N`.

* `Aposteriori.SolutionS D ℱ hℱW hℱN T C ξ₀ X Y Z U γ`: `PaperWeakSolution` (`X, Y` adapted with
  right-continuous paths and left limits almost surely, `Z, U` predictable with finite energy, both
  identities of (1.1) on one set of full measure, `γ` a representative of the jump coefficient)
  together with `sup_{t ≤ T} E|X_t|² < ∞` and `sup_{t ≤ T} E|Y_t|² < ∞`: the class `𝒮` and the
  solution notion. It also carries the measurability and finite energy of the coefficient processes
  along the tuple and the representative `γ` (`PaperAdmissible`), beyond `𝒮`; under the joint Borel
  measurability and Assumptions 2.2–2.3 every tuple of `𝒮` has such a `γ`
  (`exists_paperAdmissible_of_coeffBorelW2`).
  <!-- def-review: APosteriori.SolutionS 327523dba68d2a760000000000000000 by=claude-author source=B:sec2:solution-class@1ce2ea72e18ca183186de067fd3e04e9c65e7bd6ec8a00a119a575a53c9d88b4 -->
* `Aposteriori.SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ`: `SolutionS` over `enlJoint 𝒢₀ D h𝒢₀`, on
  the standing basis (`B:sec2:basis`).
  <!-- def-review: APosteriori.SolutionSEnl fee486406b67239e72ff65534864243f by=claude-author source=B:sec2:solution-class@1ce2ea72e18ca183186de067fd3e04e9c65e7bd6ec8a00a119a575a53c9d88b4 -->
* `PaperSpec.B.ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U`: some `γ` makes the tuple a
  `SolutionSEnl` with initial datum `ξ₀`: the square-integrable solution of (1.1), the
  representative absorbed by the existential.
  <!-- def-review: APosteriori.PaperSpec.ContinuousSolution 3220c6ff72b9eb824e24c66c984ccbe2 by=claude-author source=B:sec2:solution-class@1ce2ea72e18ca183186de067fd3e04e9c65e7bd6ec8a00a119a575a53c9d88b4 -->

Verdict: faithful with representation choices (càdlàg read as right-continuous paths with left
limits almost surely; the conditions of `PaperAdmissible` beyond `𝒮`, met under the standing
assumptions).

## Paper B: the difference notation of §2.4 (`B:sec2:difference-notation`)

Manuscript (`body.tex` at `9d76681b`, lines 218–243): interior coefficient differences are evaluated
between pairs in `𝒟_t`, with their laws coupled by the synchronous realisation of Lemma 2.6; `θ` is
a point of `H` and `Θ` a random `H`-valued tuple; for `(Θ, μ), (Θ′, μ′) ∈ 𝒟_t`, `δΘ = Θ − Θ′` by
channels, `δψ = ψ(t, Θ, μ) − ψ(t, Θ′, μ′)` for `ψ ∈ {b, σ, f}` and `δh(e)` likewise; for `X_T, X′_T
∈ L²(Ω, ℱ_T; ℝⁿ)` the induced terminal laws `ρ = Law(X_T)`, `ρ′ = Law(X′_T)`, `δX_T` and `δg_T =
g(X_T, ρ) − g(X′_T, ρ′)`. The measurability sentence (lines 223–224) and the single null set (lines
226–227) are the claims `B:sec2:progressive` and `B:sec2:single-null-set`.

* `Spec.LipInteriorAt ℱ P t L C`: for all `p, p′` in `diagonalInputs` at `t` (`𝒟_t`), almost surely
  `|δb| + |δσ|_F + ‖δh‖ + |δf| ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖ + W₂(μ, μ′))`, with `δψ = ψ(t, Θ(ω),
  μ) − ψ(t, Θ′(ω), μ′)` and `δX, …, δU` the channels of `Θ(ω) − Θ′(ω)`: the differences `δΘ`, `δψ`,
  `δh` of lines 230–236 at a pair of `𝒟_t`, each tuple with its own law. The synchronous coupling of
  line 219 is not built in: it enters the proofs through Lemma 2.6 (`lem_law`).
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInteriorAt 5ad9199da021d476f2be26fbc20e44ad by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->
* `Spec.LipTerminal ℱ P T L g`: for strongly `ℱ_T`-measurable square-integrable `X_T, X′_T`, almost
  surely `|g(X_T, ρ) − g(X′_T, ρ′)| ≤ L (|X_T − X′_T| + W₂(ρ, ρ′))` with `ρ = lawP2 P X_T`, `ρ′ =
  lawP2 P X′_T`: `δX_T`, `δg_T` and the induced terminal laws of lines 238–243.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipTerminal ba56bc4929aee90fc20042d257c95726 by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->
* `Spec.pairing27 G C t θ θ′ μ μ′`: `⟨δb, Gᵀ δY⟩ + ⟨δσ, Gᵀ δZ⟩_F + ⟨−δf, G δX⟩ + ∫ ⟨δh(e), Gᵀ δU(e)⟩
  ν(de)` at two points `θ, θ′` of `H` and two laws: the notation `δ` at points, as the typographical
  convention of lines 219–221 has it.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.pairing27 3951ca541ad316db35cf5a08ab3dce91 by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->
* `Spec.Mono27At ℱ P t G β₁ β₂ C`: for all pairs of `𝒟_t` the expectation of `pairing27` at `Θ(ω),
  Θ′(ω), μ, μ′` exists and obeys the interior inequality of Assumption 2.5: the random tuples `Θ`
  evaluated pointwise, their laws those of the tuples.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Mono27At f8eb12ff2eed71b8d19f4b54d2691948 by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->
* `Spec.Assumption23 ℱ P T L C`: `L ≥ 0`, `LipInteriorAt` for almost every `t ∈ [0, T]` and
  `LipTerminal`: Assumption 2.3 in this notation.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23 5ad9199da021d4760000000000000000 by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->
* `Spec.Assumption25 ℱ P T G α β₁ β₂ C`: the terminal inequality at `X_T, X′_T` with their laws
  `lawP2 P X_T`, `lawP2 P X′_T`, `Mono27At` for almost every `t ∈ [0, T]`, and the admissible
  constants: Assumption 2.5 in this notation.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25 a0fc1ba9071e126c0000000000000000 by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->
* `Law.lawP2 P X_T`: the induced terminal law `ρ = Law(X_T)` of line 239, never a free measure;
  `X_T` square integrable, so the junk value is not reached.
  <!-- def-review: MVFBSDEJ.Law.lawP2 ed84cd1114f294f90f45b5f95750d4cf by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->

Verdict: faithful (the synchronous coupling used through Lemma 2.6, as printed).

## Paper B: the discrete solution space of §3 (`B:sec3:Spi`)

Manuscript (`body.tex` at `9d76681b`, lines 437–456): `S²(π; ℝʲ)` the `ℱ_{tᵢ}`-adapted `(Vᵢ)_{i≤N}`
with `maxᵢ E|Vᵢ|² < ∞`; `H²_W(π)` and `H²_N(π)` the adapted `(Zᵢ)_{i<N}`, `(Uᵢ)_{i<N}` with `Σᵢ τ
E|·|² < ∞`; `M²(π; ℝᵐ)` the `M ∈ S²(π)` with `M₀ = 0` and `M` admissible; `𝒮_π` their product with
the squared norm `maxᵢ E|Xᵢ|² + maxᵢ E|Yᵢ|² + Σᵢ τ (E|Zᵢ|²_F + E‖Uᵢ‖²) + maxᵢ E|Mᵢ|²`; 'For `M ∈
M²(π)`, martingality gives `maxᵢ E|Mᵢ|² = E|M_N|²`', an assertion that the clause `def_Dpi_norm` of
`B:def:Dpi` states.

* `CoupledFBSDEJ.HVecCand D n m`: over the grid drivers `D` (in the statements
  `levyL2GridDriversEnl`, node σ-algebras `ℱ_{tᵢ}` of the enlarged basis), square-integrable adapted
  forward and backward states at the nodes `i ≤ N`; square-integrable `ℱ_{tᵢ}`-measurable integrands
  at the steps `i < N`, valued in `ℝᵈ ⊕₂ L²(ν)` (the row `c` of `Zᵢ` with the coordinate `c` of
  `Uᵢ`, an isometric repackaging of `(Zᵢ, Uᵢ)`); and on every backward coordinate a
  square-integrable adapted `M` with `M₀ = 0`, `E[ΔMᵢ | ℱ_{tᵢ}] = 0` and `E[ΔMᵢ · Iᵢ U] = 0` for
  every square-integrable `ℱ_{tᵢ}`-measurable integrand `U`, which is the admissibility of
  Definition 3.3 (`isAdmissible_iff`). With finitely many nodes the finiteness of the maxima and
  sums is square integrability at each node: the elements of `𝒮_π`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand 02853f9d3b6e75680000000000000000 by=claude-author source=B:sec3:Spi@f0c12060c44e02bfafc1a9e6decca72d6529acaefba23c3de3196d63e65695c5 -->
* `HVecCand.Dpi Θ Θ′ = maxₖ E|δXₖ|² + maxₖ E|δYₖ|² + Σᵢ τ Σ_c E‖δZ_{c,i}‖² + E|δM_N|²`: the squared
  norm of lines 451–455 of the difference, with the martingale term `E|δM_N|²` in place of `maxᵢ
  E|δMᵢ|²`, equal by the martingality of line 456 (`def_Dpi_norm`), and the integrand term
  `E|δZᵢ|²_F + E‖δUᵢ‖²` through the norm of `ℝᵈ ⊕₂ L²(ν)`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Dpi 6bf4d69a3da6b15ac324193278c37387 by=claude-author source=B:sec3:Spi@f0c12060c44e02bfafc1a9e6decca72d6529acaefba23c3de3196d63e65695c5 -->

Verdict: faithful with representation choices (the integrands as pairs in `ℝᵈ ⊕₂ L²(ν)`; the
admissibility as orthogonality to the steps; the norm through the distance `Dpi`, its martingale
term the terminal one).

## Paper B: the perturbation norm of §3.1 (`B:sec3:perturbation-norm`)

Manuscript (`body.tex` at `9d76681b`, lines 505–512): `δ` is the difference notation at the ordered
pair `(Θ^π_i, Θ′ᵢ)`, `δXᵢ = X^π_i − X′ᵢ`, `δψᵢ` comparing the coefficients along the two tuples; the
perturbation data are measured by the discrete `L²`-in-time perturbation norm `𝒫 = Σᵢ τ E[|χᵢ|² +
|γᵢ|²_F + ‖ηᵢ‖²_{L²(ν)} + |φᵢ|²]`.

* `CoupledFBSDEJ.HVecPert D n m`: forward defects on every forward coordinate and backward defects
  on every backward coordinate: the drift defect `χᵢ`, the integrand defect `(γᵢ, ηᵢ)` of a forward
  coordinate as one element of `ℝᵈ ⊕₂ L²(ν)`, the driver defect `φᵢ` and the terminal defect `ζ`,
  square integrable and `ℱ_{tᵢ}`-measurable (`ζ` `ℱ_T`-measurable): the data of (3.3)–(3.4) that the
  norm measures. The ordered pair of lines 505–507 fixes the sign of `δ`; the statements bound the
  squared distance `HVecCand.Dpi` of the two tuples, which does not depend on the order.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert 02853f9d3b6e75680000000000000000 by=claude-author source=B:sec3:perturbation-norm@070132269d48675bcbf3affa4bed9b12639dd698a1f078cb3b1a2d7f2c7c073c -->
* `HVecPert.normSq = Σᵢ τ (E|χᵢ|² + Σₐ E‖(γ, η)_{a,i}‖² + E|φᵢ|²)`, at a Lévy driver `Σᵢ τ E[|χᵢ|² +
  |γᵢ|²_F + ‖ηᵢ‖²_{L²(ν)} + |φᵢ|²]`: the norm `𝒫` of lines 508–512, as the statements of Appendix
  A.3 use it; `prop_pert` writes the same sum out.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.normSq dc32d8221309754395e6b68b800d9f68 by=claude-author source=B:sec3:perturbation-norm@070132269d48675bcbf3affa4bed9b12639dd698a1f078cb3b1a2d7f2c7c073c -->

Verdict: faithful with representation choices (the integrand defects as pairs in `ℝᵈ ⊕₂ L²(ν)`).

## Paper B: the evaluation along a candidate, §3.3 (`B:sec3:candidate-evaluation`)

Manuscript (`body.tex` at `9d76681b`, lines 569–572): the estimator is defined for any candidate
tuple `Θ̂ ∈ 𝒮_π`, whether or not it satisfies the scheme (3.1)–(3.2); the coefficients `b̂ᵢ, σ̂ᵢ,
ĥᵢ, f̂ᵢ` are evaluated along `Θ̂` at its own law `μ̂ᵢ = Law(X̂ᵢ, Ŷᵢ, Ẑᵢ, Ûᵢ)`.

* `HVecCand.Epi C T ξ₀`: the estimator of Definition 3.9 as a function of a bare candidate, with no
  hypothesis that it solves the scheme: 'for any candidate tuple, whether or not it satisfies the
  discrete scheme'.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi a7f7ee61e5ea851a63d6b8aed4cc89c4 by=claude-author source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->
* `HVecCand.toTuple`: the candidate as a tuple with zero coefficient values, used only to read the
  coefficients along its node states.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.toTuple 525c8cb32cec566a3653a96cb3fb17e0 by=claude-author source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->
* `HVecTuple.nodeState i ω = (Xᵢ(ω), Yᵢ(ω), Zᵢ(ω), Uᵢ(ω)) ∈ H` at the steps `i < N`: the interior
  tuple whose law is `μ̂ᵢ`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.nodeState 075d5169acd54249fffff1b9062fe3a7 by=claude-author source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->
* `HVecTuple.evalB C T i a ω = b(tᵢ, Θ̂ᵢ(ω), lawP2 Θ̂ᵢ)_a`, the drift along the candidate at its own
  law.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalB ef6fb23f8deb1e5a04f0e0554bdba48f by=claude-author source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->
* `HVecTuple.evalS C T i a ω`: the row `a` of `σ(tᵢ, Θ̂ᵢ(ω), lawP2 Θ̂ᵢ)` with the coordinate `a` of
  `h(tᵢ, Θ̂ᵢ(ω), lawP2 Θ̂ᵢ)`, in `ℝᵈ ⊕₂ L²(ν)`: `σ̂ᵢ` and `ĥᵢ` along the candidate at its own law.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalS faf457932757e4d6d21c05aaa963ad9d by=claude-author source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->
* `HVecTuple.evalF C T i c ω = f(tᵢ, Θ̂ᵢ(ω), lawP2 Θ̂ᵢ)_c`: `f̂ᵢ`. The node is `tᵢ = i T / N`; the
  laws are `lawP2` of square-integrable node states, so its junk value is not reached.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalF ebc4dc6ceb82f33ab6785977b1edff47 by=claude-author source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->

Verdict: faithful.

## Paper B: the sampled and auxiliary tuples of §7.1 (`B:sec7:aux-tuple`)

Manuscript (`body.tex` at `9d76681b`, lines 987–1010): the sampled continuous solution `X̌ᵢ =
X_{tᵢ}`, `Y̌ᵢ = Y_{tᵢ}` with the grid projections `Žᵢ, Ǔᵢ` of Definition 6.2, `Θ̌ᵢ = (X̌ᵢ, Y̌ᵢ, Žᵢ,
Ǔᵢ)` and `μ̌ᵢ = Law(Θ̌ᵢ)`; by the coefficient convention of §3 the coefficients `b̌ᵢ, σ̌ᵢ, ȟᵢ, f̌ᵢ`
along `Θ̌` at `μ̌ᵢ`; the auxiliary tuple with `Z̄ ≡ Ž`, `Ū ≡ Ǔ`, `M̄ ≡ 0`, `X̄₀ = X̌₀`, `Ȳ₀ = Y̌₀`
and the recursion (7.1), which runs the scheme forward with the coefficients along `Θ̌`, and its
interior law `μ̄ᵢ`. Lemma B.1 reads these objects.

* `Aposteriori.sampledTuple ℱ P ν T N X Y Z U i = (X_{tᵢ}, Y_{tᵢ}, Žᵢ, Ǔᵢ)`, with `Žᵢ, Ǔᵢ` the
  conditional cell averages of Definition 6.2: `Θ̌ᵢ`, whose law is `μ̌ᵢ`.
  <!-- def-review: APosteriori.sampledTuple 3663911781d8edaf2c7b9d0f0f70a40b by=claude-author source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->
* `Aposteriori.sampledCand h hτ`: the grid sampling `(X̌, Y̌, Ž, Ǔ, 0)` as a candidate over the grid
  drivers of the enlarged basis, so that the coefficients along it are read at `(tᵢ, Θ̌ᵢ, μ̌ᵢ)` by
  the evaluation of §3 (`evalB`, `evalS`, `evalF`), as line 994 says.
  <!-- def-review: APosteriori.sampledCand e1caf3e223d1a1dc3eb835069423bf0a by=claude-author source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->
* `Aposteriori.auxFwdStep a j = b̌_{a,j} τ + Iⱼ(σ̌, ȟ)_{a,j}`: the forward step of (7.1).
  <!-- def-review: APosteriori.auxFwdStep ca93831a246dca8d14ef52c223df83b6 by=claude-author source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->
* `Aposteriori.auxBwdStep c j = f̌_{c,j} τ − Iⱼ(Ž_{c·,j}, Ǔ_{c,j})`: the backward step of (7.1),
  entering with a minus sign.
  <!-- def-review: APosteriori.auxBwdStep 8cdb2eed8b69cc96a9272a7405bc3de0 by=claude-author source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->
* `Aposteriori.auxSampled`: `X̄ₖ = X̌₀ + Σ_{j<k} auxFwdStep`, `Ȳₖ = Y̌₀ − Σ_{j<k} auxBwdStep`, `Z̄ =
  Ž`, `Ū = Ǔ`, `M̄ = 0`: the auxiliary tuple of (7.1), a candidate, its interior law `μ̄ᵢ` the law
  of its node state. It is formed under the square integrability of the coefficients along the
  sampling, which puts the integrands of the steps in the domain of the increments, so their `0`
  branch is not reached.
  <!-- def-review: APosteriori.auxSampled 99d8076223e5269d0720d603e2c97f64 by=claude-author source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->

Verdict: faithful with representation choices (the conventions of `incr`, `uLift`, `leftLim` and
`lawP2`, not reached for the tuples of the statements).

## Paper B: the base linear benchmark of Table 1 (`B:tab:setup`)

Manuscript (`body.tex` at `9d76681b`, lines 1263–1278): the benchmark column of Table 1 gives the
horizon `T = 1`, the initial datum `X₀ ~ N(0, 1)`, the coercivity `β₁ = β₂` at the base value, `σ₀ =
h₀ = 0.5`, the intensity `ν(E) = 1` of a single mark and the three rank regimes; the protocol column
gives the Monte Carlo paths, grids, perturbation modes, magnitudes and seeds.

* `Aposteriori.benchCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀`: the linear benchmark of §8.1.1, `b = ā G⁺G
  m_X(μ) − β₁ Gᵀ y`, `σ = σ₀ − β₁ Gᵀ z`, `h = h₀ − β₁ Gᵀ u`, `f = β₂ G x + c̄ G m_X(μ)`, `g(x, ρ) =
  G x + Ḡ G 𝔟(ρ)`, whose data the benchmark column instantiates: `β₁ = β₂`, `σ₀`, `h₀` and the mark
  measure are its parameters, and `T` and the initial datum are parameters of the statements that
  use it. The definition carries no value of the table: the base value `β₁ = 1` is stated in
  `rem_exact_effectivity_base`, the centred initial datum is the hypothesis of
  `sec8_riccati_centred`, and the other entries, with the protocol column, are numerical settings
  over which the statements quantify.
  <!-- def-review: APosteriori.benchCoeffs b488f235b1b4b5d3609884ab063da8cf by=claude-author source=B:tab:setup@76fe58c3f54983a9c86d6b8f2739d01f8d8b2d6e2523acbb71b61a02329db8d1 -->

Verdict: faithful with representation choices (the table's values supplied as parameters, not
carried by the definition).

## Paper B: the zero-martingale scoring convention after Definition 3.9 (`B:sec3:zero-M-scoring`)

Manuscript (`body.tex` at `9d76681b`, lines 592–593): "When a solver supplies no
orthogonal-martingale component, we score its output with `M̂ ≡ 0`. Any remaining backward
variation then appears in `C_i^Y`." The definitions below encode the convention for the training
candidates of §8.2.1; for the split-sample solvers of §8.2 it is a conclusion of
`sec8_split_rollout` and `sec8_split_rollout_c1` (`M ≡ 0`), not a definition.

* `Aposteriori.TrainBatch Ω ν B N n m d`: a solver's training batch, each particle with forward
  and backward states, integrands and realised increments, and no orthogonal-martingale field:
  the solver supplies none, and nothing in the batch can enter the estimator as `M̂`.
  <!-- def-review: APosteriori.TrainBatch 20bde4b5641d2b320000000000000000 by=claude-author source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->
* `TrainBatch.resY C T b i c ω = Y_{c,i+1} − Y_{c,0} + ∑_{j ≤ i} (f(tⱼ, Θⱼ, μ̂ⱼ)_c τ −
  Iⱼ(Z_{c·,j}, U_{c,j}))`: the backward residual path (3.7) with `M̂ ≡ 0`, the coefficients at the
  same-batch laws. Without the term `−M̂_{i+1}` the whole backward variation that the driver and the
  stochastic integrals do not carry stays in the path: "any remaining backward variation then
  appears in `C_i^Y`".
  <!-- def-review: APosteriori.TrainBatch.resY 1275ab6da93c29cd925ccd0771570010 by=claude-author source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->
* `TrainBatch.estimator C T μ ξ₀`: the estimator (3.8) of the batch built from `resX` and `resY`,
  so the batch is scored with `M̂ ≡ 0`; its other conventions (the average over the particles,
  the same-batch laws) are those of the training-batch section above.
  <!-- def-review: APosteriori.TrainBatch.estimator 3e960ac35210e4e305c01fea95192647 by=claude-author source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->

Verdict: faithful for the training candidates; the convention for the split-sample solvers is
stated by their propositions.

## Paper B: the coefficients of the linear benchmark, §8.1.1 (`B:sec8:benchmark-coefficients`)

Manuscript (`body.tex` at `9d76681b`, lines 1171–1178): "The benchmark is the monotone linear
MV-FBSDEJ with coefficients `b = ā G⁺G EX − β₁ G*Y`, `σ = σ₀ − β₁ G*Z`, `h(e) = h₀ − β₁ G*U(e)`,
`f = β₂ GX + c̄ G EX`, `g = GX + Ḡ G EX`, over the horizon `T = 1`, with a single jump mark of
intensity mass `ν(E)`."

* `Aposteriori.benchCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀`: `b(t, θ, μ) = ā G⁺G m_X(μ) − β₁ Gᵀ y`,
  `σ(t, θ, μ) = σ₀ − β₁ G_Zᵀ z`, `h(t, θ, μ) = h₀ − β₁ G_Uᵀ u`,
  `f(t, θ, μ) = β₂ G x + c̄ G m_X(μ)`, `g(x, ρ) = G x + Ḡ G 𝔟(ρ)`, for `θ = (x, y, z, u)`. Each
  printed coefficient is there: `G*` is the adjoint of `G` on each channel (`ℝᵐ → ℝⁿ`, on
  `ℝ^{m×d}` and on `L²(ν; ℝᵐ)`), `G⁺G` is `kerPerpProj G` (identified with the Moore–Penrose
  product by `sec8_benchmark_pinv`), and `EX` is the `X`-channel `m_X(μ)` of the mean of the tuple
  law in the interior coefficients and the barycentre `𝔟(ρ)` of the terminal law in `g`, which along
  a solution are `E X_t` and `E X_T`. The coefficients are time-independent, as printed. The jump
  floor is an element `h₀` of `L²(ν; ℝⁿ)`, which covers the printed constant floor of a single mark
  (with `ν = ν(E) δ_{e₀}`) and also a mark-dependent one; the horizon and the mark measure are not
  data of the coefficients but parameters of the statements that use them. "monotone" is not part
  of the definition: Assumption 2.5 for the reported settings is stated by `rem_joint_admiss` and
  `tab_certcard_scalar`.
  <!-- def-review: APosteriori.benchCoeffs b488f235b1b4b5d3609884ab063da8cf by=claude-author source=B:sec8:benchmark-coefficients@fe72f69bc0915ae204a840966e820f6f6e2a0af49ee9f3bf6a34fcded9d2ee46 -->

Verdict: faithful with representation choices (the jump floor in `L²(ν; ℝⁿ)`; `EX` read through
the law argument).

## Paper B: the held-out loss and the estimator compared in §9.2.6 (`B:sec9:heldout-loss`)

Manuscript (`body.tex` at `9d76681b`, lines 2203–2205): "The held-out loss `𝓛` contains the
terminal residual and local backward defects but no forward defects. By contrast, `Eπ` contains the
cumulative forward and backward defects and is the quantity appearing in the two-sided estimate of
Theorem 4.3." The loss `𝓛` is the consistency loss of §8.2.1 (lines 1580–1583), re-evaluated on a
held-out batch (lines 2194–2196).

* `Aposteriori.TrainBatch.loss C T μ = (1/B) ∑_b (E|e^{(b)}|² + ∑ᵢ τ⁻¹ E|ρ^{(b)}_i|²)`, with the
  terminal mismatch `e = Y_N − g(X_N, ρ̂_N)` and the per-step backward defects
  `ρᵢ = Y_{i+1} − Yᵢ + f(tᵢ, Θᵢ, μ̂ᵢ) τ − Iᵢ(Zᵢ, Uᵢ)` of a batch of particles: the terminal residual
  and the local backward defects, and no term of the forward recursion. A held-out batch is a batch
  like any other; the loss is the same function of it.
  <!-- def-review: APosteriori.TrainBatch.loss f1f8942aed68ab2e5f2013ce06cc5524 by=claude-author source=B:sec9:heldout-loss@ded25ce12d0c90484cc7570d9f7885922b1712fa09ef8945ab03a8170318603a -->
* `CoupledFBSDEJ.HVecCand.Epi C T ξ₀ = E|X₀ − ξ₀|² + E|Y_N − g(X_N, Law X_N)|² + maxᵢ E|Cˣᵢ|²
  + maxᵢ E|Cʸᵢ|²`, with the cumulative residual paths `Cˣ` and `Cʸ` (Definition 3.9): the
  cumulative forward and backward defects, with the initial and the terminal residual. It is the
  estimator of Theorem 4.3 (`thm_discrete`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi a7f7ee61e5ea851a63d6b8aed4cc89c4 by=claude-author source=B:sec9:heldout-loss@ded25ce12d0c90484cc7570d9f7885922b1712fa09ef8945ab03a8170318603a -->

Verdict: faithful.
