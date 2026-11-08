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
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.Law.IsCoupling b0bdef6c32a05af44418b437fabafbee by=claude-auditor -->
* `transportCostSq γ = ∫⁻ ‖x − y‖² dγ` in `[0, ∞]`: the quadratic transport cost.
  <!-- def-review: MVFBSDEJ.Law.transportCostSq 26527e1b01e0a835bf6cd2c0e3b72557 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.Law.transportCostSq 26527e1b01e0a835bf6cd2c0e3b72557 by=claude-auditor -->
* `w2sq μ ν = inf over couplings γ of transportCostSq γ`: the squared 2-Wasserstein distance
  (Villani, Def. 6.1, `p = 2`), in `[0, ∞]`.
  <!-- def-review: MVFBSDEJ.Law.w2sq 6e694fea4529496c5ca60966807eca4e by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.Law.w2sq 6e694fea4529496c5ca60966807eca4e by=claude-auditor -->
* `w2 μ ν = √(w2sq μ ν).toReal`: the distance as a real number. An infinite squared distance is
  sent to `0`; on laws of finite second moment the squared distance is finite
  (`w2sq_ne_top`), so there `w2` is the 2-Wasserstein distance.
  <!-- def-review: MVFBSDEJ.Law.w2 d92ca7948d3f7f2f2765327d97ac2fa7 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.Law.w2 d92ca7948d3f7f2f2765327d97ac2fa7 by=claude-auditor -->
* `secondMoment μ = ∫⁻ ‖x‖² dμ`: the second moment about the origin, for the norm of the space. On
  `TupleH`, whose norm is the maximum of the channel norms, it is at most the Hilbert-norm second
  moment and at least a quarter of it, so its finiteness, the membership in `P₂(H)`, is the same.
  <!-- def-review: MVFBSDEJ.Law.secondMoment f576c608076b2c8115cf34b105438676 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.Law.secondMoment f576c608076b2c8115cf34b105438676 by=claude-auditor -->
* `P2 E`, with constructor `P2.mk` and projection `P2.law`: a probability measure on `E` with
  finite second moment, i.e. an element of `P₂(E)`.
  <!-- def-review: MVFBSDEJ.Law.P2 d98c9fdcb43519180000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.Law.P2 d98c9fdcb43519180000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.Law.P2.mk 74b6b76ffa4973e10000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.Law.P2.mk 74b6b76ffa4973e10000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.Law.P2.law bb2910c5480414c7e636219b4a85205b by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.Law.P2.law bb2910c5480414c7e636219b4a85205b by=claude-auditor -->
* `P2.dirac a`: the Dirac mass at `a`, an element of `P₂(E)`.
  <!-- def-review: MVFBSDEJ.Law.P2.dirac 55d8a13c1c0971398a19efe41838bdb9 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.Law.P2.dirac 55d8a13c1c0971398a19efe41838bdb9 by=claude-auditor -->
* `w2P μ ν = w2 μ.law ν.law`: the 2-Wasserstein distance on `P₂(E)` for the norm of `E`.
  <!-- def-review: MVFBSDEJ.Law.w2P 1bfad47c6a95141e7abc87c84c84d2ff by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.Law.w2P 1bfad47c6a95141e7abc87c84c84d2ff by=claude-auditor -->
* `lawP2 P Θ`: the law `P ∘ Θ⁻¹` of `Θ` when `Θ ∈ L²(P)`, and `δ₀` otherwise. The manuscripts
  take laws of square-integrable variables only; the value off `L²` is a convention, and a
  statement quantifying over `L²` variables never reaches it.
  <!-- def-review: MVFBSDEJ.Law.lawP2 ed84cd1114f294f90f45b5f95750d4cf by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.Law.lawP2 ed84cd1114f294f90f45b5f95750d4cf by=claude-auditor -->

Verdict: faithful with representation choices (`w2` of an infinite squared distance read as `0`,
the value `δ₀` of `lawP2` off `L²`).

## The tuple space (`APosteriori/WellPosedness/`)

* `Tuple HX HY HZY HUY = HX × HY × HZY × HUY`, the product of the four channels, with the
  maximum of the channel norms (Mathlib's product norm).
  <!-- def-review: MVFBSDEJ.WellPosedness.Tuple efc2de5eec83280ededc740a2b5da27e by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleH fd49e3c7112f415532925681da98a93f by=claude-auditor -->
* `lpMeasurableSpace`: the Borel σ-algebra on `L²(ν; F)`.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.lpMeasurableSpace fee4e2519c9a83360a35b3d1a9e70db3 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.lpMeasurableSpace fee4e2519c9a83360a35b3d1a9e70db3 by=claude-auditor -->
* `TupleL2 HX HY HZY HUY`: the same four channels combined as nested `ℓ²` products
  (`WithLp 2`), so that `‖θ‖² = ‖x‖² + ‖y‖² + ‖z‖² + ‖u‖²`: `H` with its Hilbert norm.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleL2 5c620c846d4820ad66b1a5b8e7220ca2 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleL2 5c620c846d4820ad66b1a5b8e7220ca2 by=claude-auditor -->
* `toL2 θ`: the identity of the underlying set, from the product with the maximum norm to the
  product with the Hilbert norm.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.toL2 2a224662a8cd24601f2ae23bd1407b29 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.toL2 2a224662a8cd24601f2ae23bd1407b29 by=claude-auditor -->
* `w2H μ μ' = w2 (μ.law.map toL2) (μ'.law.map toL2)`: the 2-Wasserstein distance on `P₂(H)`
  for the Hilbert norm of `H`, the distance of the manuscript's §2.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.w2H d31384069425cfac28b44407592bfdb6 by=claude-author -->
  Review by claude-auditor: faithful.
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
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Brownian.BrownianMotion caf7babc7d9b82d50000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.BrownianMotion.W 37fa09fc2e9f5aed48543ee8d8bbca0f by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Brownian.BrownianMotion.W 37fa09fc2e9f5aed48543ee8d8bbca0f by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.BrownianMotion.mk a9e961694b283fba0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Brownian.BrownianMotion.mk a9e961694b283fba0000000000000000 by=claude-auditor -->
* `Brownian.IsBrownianFiltration W ℱ`, with constructor `.mk`: `W_t` is `ℱ_t`-measurable for every
  `t`, and for `s ≥ 0` the σ-algebra `ℱ_s` is independent of `σ(W_t − W_s : t > s)`: `W` is an
  `(ℱ_t)`-Brownian motion, in the usual form in which `ℱ_s` is independent of all the later
  increments at once. The filtration is indexed by `ℝ` and nothing is asked of it before time `0`.
<!-- def-review: LevyStochCalc.Brownian.IsBrownianFiltration 6b9d7c4909eee8db0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Brownian.IsBrownianFiltration 6b9d7c4909eee8db0000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.IsBrownianFiltration.mk 72b9d0c6dbc50a990000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Brownian.IsBrownianFiltration.mk 72b9d0c6dbc50a990000000000000000 by=claude-auditor -->
* `Brownian.sigmaBrownian W = ⨆_t σ(W_t)`: the σ-algebra generated by the path of `W`, in which the
  independence of `W` and `N` is stated.
<!-- def-review: LevyStochCalc.Brownian.sigmaBrownian badc0e2b10ae37cadc199bed86170e9f by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Brownian.sigmaBrownian badc0e2b10ae37cadc199bed86170e9f by=claude-auditor -->
* `Brownian.Martingale.naturalFiltration W`: `t ↦ σ(W_u : u ≤ t)` (Mathlib's `Filtration.natural`),
  the natural filtration of `W`; the times `u < 0` add only events of probability `0` or `1`.
<!-- def-review: LevyStochCalc.Brownian.Martingale.naturalFiltration 54bfb40f60b0a75070cf2269380f1d3d by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Brownian.Martingale.naturalFiltration 54bfb40f60b0a75070cf2269380f1d3d by=claude-auditor -->
* `Brownian.Multidim.MultidimBrownianMotion P d`, with projection `W` and constructor `.mk`: `d`
  one-dimensional Brownian motions `W¹, …, Wᵈ` (the projection `W`, the family of coordinates) on
  one probability space, independent as path-valued random variables (`iIndepFun` for the product
  σ-algebra on `ℝ → ℝ`), with almost surely continuous joint paths: a `d`-dimensional Brownian
  motion, with the choices of `BrownianMotion` in each coordinate.
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion 3b79773f55ea8d890000000000000000 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion 3b79773f55ea8d890000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.W 1cfeb648b43624357bd81521c555728a by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.W 1cfeb648b43624357bd81521c555728a by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.mk 2f29b9a2ad355ba10000000000000000 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.mk 2f29b9a2ad355ba10000000000000000 by=claude-auditor -->
* `MultidimBrownianMotion.naturalFiltration W = ⨆_i ℱ^{Wⁱ}`: the join of the natural filtrations of
  the coordinates, which is `t ↦ σ(W_u : u ≤ t)` for the vector process.
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.naturalFiltration 925f72cc1b0a3caef8e2abe005107ea4 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.naturalFiltration 925f72cc1b0a3caef8e2abe005107ea4 by=claude-auditor -->

Verdict: faithful with representation choices.

## The Poisson random measure and its filtrations (`LevyStochCalc/Poisson/`)

Manuscript (§2.1, body.tex:131–136): `N(dt, de)` is a Poisson random measure on `[0, T] × E`
independent of `W`, with intensity `dt ν(de)` over a σ-finite, countably generated mark space
`(E, ℰ, ν)`, and `Ñ(dt, de) = N(dt, de) − dt ν(de)` is its compensated measure.

* `Poisson.referenceIntensity ν = (Lebesgue on [0, ∞)) ⊗ ν` on `ℝ × E`: the intensity `dt ν(de)` of
  `N`, extended by `0` to negative times; the paper's `[0, T] × E` is a window of it.
<!-- def-review: LevyStochCalc.Poisson.referenceIntensity 22b0e836f3d3268f75c31fc958e5d10d by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Poisson.referenceIntensity 22b0e836f3d3268f75c31fc958e5d10d by=claude-auditor -->
* `Poisson.poissonMeasureENN μ`: the Poisson law of mean `μ ≥ 0` carried to `[0, ∞]` along
  `ℕ ↪ [0, ∞]`, the law of a count read in `[0, ∞]`.
<!-- def-review: LevyStochCalc.Poisson.poissonMeasureENN 599fddfd2c12e9e4b502f9d73d19721c by=claude-author -->
Review by claude-auditor: faithful with representation choices.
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
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure 351b24f2cb8b3f890000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure.N d7f846758c36ed7d92e849bb24beb4db by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure.N d7f846758c36ed7d92e849bb24beb4db by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure.mk 9e96bd1e7398d9ca0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure.mk 9e96bd1e7398d9ca0000000000000000 by=claude-auditor -->
* `PoissonRandomMeasure.compensated N B ω = N(ω, B) − (dt ν)(B)`, both read as reals: `Ñ(B)` for a
  region of finite intensity, whose count is almost surely finite. Otherwise the value follows
  Lean's `toReal` convention (`∞` read as `0`); the integrals use it only on regions `(a, b] × B`
  with `ν(B) < ∞`.
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure.compensated 98b57d8ea9507e8faf4b33861dc8f3a1 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Poisson.PoissonRandomMeasure.compensated 98b57d8ea9507e8faf4b33861dc8f3a1 by=claude-auditor -->
* `Poisson.IsPoissonFiltration N ℱ`, with constructor `.mk`: for every `t` the counts `N(·, B)` of
  the measurable `B ⊆ (−∞, t] × E` are `ℱ_t`-measurable, and for `s ≥ 0` the σ-algebra `ℱ_s` is
  independent of the σ-algebra of the counts of the measurable regions of `(s, ∞) × E`: `N` is a
  Poisson random measure for `(ℱ_t)`, adapted and with future independent of the present, in the
  usual form in which `ℱ_s` is independent of all the future counts at once. The structure and its
  constructor are read alike; the filtration is indexed by `ℝ` and nothing is asked of it before
  time `0`.
<!-- def-review: LevyStochCalc.Poisson.IsPoissonFiltration e2b9154a25a8113f0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Poisson.IsPoissonFiltration e2b9154a25a8113f0000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.IsPoissonFiltration.mk 32b14d502e31e2800000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Poisson.IsPoissonFiltration.mk 32b14d502e31e2800000000000000000 by=claude-auditor -->
* `Poisson.naturalFiltration N`: `t ↦ σ(N(·, B) : B ⊆ (−∞, t] × E measurable)`, the natural
  filtration of `N`.
<!-- def-review: LevyStochCalc.Poisson.naturalFiltration b85445b099adc2b315a246d0941d25b6 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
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
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Driver.LevyDriver 62718398086e79200000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Driver.LevyDriver.N 5a083be1dafe7d36f9ed1dcbab2d13fc by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Driver.LevyDriver.N 5a083be1dafe7d36f9ed1dcbab2d13fc by=claude-auditor -->
<!-- def-review: LevyStochCalc.Driver.LevyDriver.W a4417688f8409d5aea3c41b147d06901 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Driver.LevyDriver.W a4417688f8409d5aea3c41b147d06901 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Driver.LevyDriver.mk 8b4f158ed4b608ae0000000000000000 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Driver.LevyDriver.mk 8b4f158ed4b608ae0000000000000000 by=claude-auditor -->
* `Driver.sigmaPoisson N`: the σ-algebra generated by all the counts `N(·, B)`, `B ⊆ ℝ × E`
  measurable, i.e. by `N`.
<!-- def-review: LevyStochCalc.Driver.sigmaPoisson a2a2909ee119ac9ac46169345dbcc2fe by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Driver.sigmaPoisson a2a2909ee119ac9ac46169345dbcc2fe by=claude-auditor -->
* `Driver.LevyDriver.filtration D = (⨆_i ℱ^{Wⁱ}) ⊔ ℱ^N`: `t ↦ σ(W_u, N(·, B) : u ≤ t, B ⊆ (−∞, t] ×
  E)`, the filtration generated by `W` and `N`, before augmentation.
<!-- def-review: LevyStochCalc.Driver.LevyDriver.filtration 1788864ffc8d4806240c2702eece8252 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Driver.LevyDriver.filtration 1788864ffc8d4806240c2702eece8252 by=claude-auditor -->
* `Probability.aug m m₀ μ`: the `m₀`-measurable sets `A` with `μ(A ∆ B) = 0` for some `B ∈ m`, i.e.
  `m` augmented by the `μ`-null sets. These are the null sets of the ambient σ-algebra `m₀`, not of
  its completion; on a complete probability space, which the usual conditions presuppose, they are
  all the null sets.
<!-- def-review: LevyStochCalc.Probability.aug 14d37d0154cad2a45462fbc0e9dca39d by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Probability.aug 14d37d0154cad2a45462fbc0e9dca39d by=claude-auditor -->
* `Brownian.augFiltration ℱ μ`: `t ↦ aug (ℱ (max t 0))`, the filtration frozen at its time-`0` value
  before time `0` and augmented at each time by the null sets.
<!-- def-review: LevyStochCalc.Brownian.augFiltration 62f593ac7205c9672616e31e5936c2fa by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Brownian.augFiltration 62f593ac7205c9672616e31e5936c2fa by=claude-auditor -->
* `WellPosedness.Enlarged.initJoint 𝒢₀ D h𝒢₀`: `t ↦ ℱ^{W,N}_t ⊔ 𝒢₀`, the filtration generated by the
  driver and the initial σ-algebra `𝒢₀`, the paper's `ℱ₀`.
<!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-auditor -->
* `WellPosedness.Enlarged.enlJoint 𝒢₀ D h𝒢₀ = augFiltration (initJoint 𝒢₀ D h𝒢₀)₊ P`: the
  right-continuous version of `initJoint`, frozen before time `0` and augmented by the null sets:
  the usual augmentation of `ℱ^{W,N}_t ∨ ℱ₀`, the filtration of the paper. Augmentation commutes
  with the countable decreasing intersections of the right-continuous version
  (`aug_iInf_of_antitone`), so the order of the two steps does not matter. The independence of `𝒢₀`
  from the driver is not part of the definition; the statements assume it as
  `hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P`, the independence of `ℱ₀` from `(W, N)`.
<!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.enlJoint c9ac55281f8264f87e82c4bf9bff8a94 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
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
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Probability.ProgressivelyMeasurable 29ce1b1b7a20e5156d5f9c33b358fa7f by=claude-auditor -->
* `Probability.MarkedProgressivelyMeasurable ℱ φ`: for every `t`, `(ω, s, e) ↦ 1_{s ≤ t} φ(ω, s, e)`
  is strongly `ℱ_t ⊗ 𝔅(ℝ) ⊗ ℰ`-measurable: progressive measurability of a mark-indexed process, with
  the same choices. It is weaker than `𝒫 ⊗ ℰ`-measurability: a marked-predictable field is marked
  progressive (`MarkedPredictable.markedProgressivelyMeasurable`), and the library's compensated
  integral of a marked progressive integrand is the isometric extension of the integral of adapted
  step integrands, which for a `𝒫 ⊗ ℰ`-measurable integrand is the paper's.
<!-- def-review: LevyStochCalc.Probability.MarkedProgressivelyMeasurable 3768ee472ea8756ac41aefffc2091b0b by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Probability.MarkedProgressivelyMeasurable 3768ee472ea8756ac41aefffc2091b0b by=claude-auditor -->
* `Probability.predictableSigma ℱ`: the σ-algebra on `ℝ × Ω` generated by `(−∞, 0] × A`, `A ∈ ℱ_0`,
  and `(r, ∞) × A`, `A ∈ ℱ_r`, `r ∈ ℝ`. On `[0, ∞) × Ω` these sets trace the usual generators
  `{0} × A`, `A ∈ ℱ_0`, and `(r, q] × A = ((r, ∞) \ (q, ∞)) × A`, `A ∈ ℱ_r`, so the trace is the
  predictable σ-field `𝒫`; the cell `(−∞, 0] × A` carries the time-`0` sets to negative times, which
  matter only for processes not vanishing there.
<!-- def-review: LevyStochCalc.Probability.predictableSigma 9af29befcf36c1f234d23c2a4611da87 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Probability.predictableSigma 9af29befcf36c1f234d23c2a4611da87 by=claude-auditor -->
* `Probability.Predictable ℱ H`: `(s, ω) ↦ H(ω, s)` is strongly measurable for `predictableSigma ℱ`:
  predictability, with the choices above.
<!-- def-review: LevyStochCalc.Probability.Predictable 15a7903d5fe90c1df6412e0a501eaa5b by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Probability.Predictable 15a7903d5fe90c1df6412e0a501eaa5b by=claude-auditor -->
* `Probability.markedPredictableRect ℱ ν`: the rectangles `F × (r, q] × B` with `r ≥ 0`, `F ∈ ℱ_r`
  and `B` measurable of finite `ν`-measure, the predictable rectangles of the time–mark space.
<!-- def-review: LevyStochCalc.Probability.markedPredictableRect 87996b432b2b8cfe106f0f7a940c10d8 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Probability.markedPredictableRect 87996b432b2b8cfe106f0f7a940c10d8 by=claude-auditor -->
* `Probability.markedPredictableSigma ℱ ν`: the σ-algebra on `Ω × ℝ × E` generated by these
  rectangles. For σ-finite `ν` the mark sets of finite measure generate `ℰ`, so on positive times
  this is `𝒫 ⊗ ℰ`. The generating rectangles start at `r ≥ 0` and there are no time-`0` sets, so
  every set of the σ-algebra contains or misses all of `Ω × (−∞, 0] × E`; unlike `predictableSigma`,
  which has the time-`0` sets.
<!-- def-review: LevyStochCalc.Probability.markedPredictableSigma 802b939730e12ea992958da67e6f2150 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Probability.markedPredictableSigma 802b939730e12ea992958da67e6f2150 by=claude-auditor -->
* `Probability.MarkedPredictable ℱ ν ψ`: `(ω, s, e) ↦ ψ(ω, s, e)` is measurable for
  `markedPredictableSigma ℱ ν`: the predictability of a mark-indexed integrand read jointly in
  `(ω, s, e)`, i.e. `𝒫 ⊗ ℰ`-measurability. By the remark above, a real marked-predictable field is
  constant for `t ≤ 0`; with the vanishing off `[0, T]` that the statements ask, `U_0 = 0`, at the
  `dt`-null time `0`, which no integral sees.
<!-- def-review: LevyStochCalc.Probability.MarkedPredictable 35cc10827f7a7db887e9099b1605e255 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Probability.MarkedPredictable 35cc10827f7a7db887e9099b1605e255 by=claude-auditor -->

Verdict: faithful with representation choices (`markedPredictableSigma` without time-`0` sets).

## The Brownian Itô integral (`LevyStochCalc/Brownian/Ito*`)

Manuscript ((1.1), §2.3): `∫_0^t Z_s dW_s` is the `L²` Itô integral of a predictable `Z` with
`𝔼 ∫_0^T |Z_s|²_F ds < ∞`, the class `H²_W` of `𝒮`.

* `Brownian.Ito.energy P T H = 𝔼 ∫_{[0, T]} |H(ω, s)|² ds`, an iterated lower integral in `[0, ∞]`:
  the squared norm of `H` in `L²(Ω × [0, T], dP ⊗ dt)`, defined for every `H` with no measurability
  presupposed, `∞` when infinite.
<!-- def-review: LevyStochCalc.Brownian.Ito.energy d863e7f664002259c7c4c422b7f327c7 by=claude-author -->
Review by claude-auditor: faithful.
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
Review by claude-auditor: broader.
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable 095844f503e4a7e50000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.N 12c9ba642316c53035aaa7419ff6e7e7 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.N 12c9ba642316c53035aaa7419ff6e7e7 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.partition 8d3a8228f2eaa5da0cf79dfff5cea25d by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.partition 8d3a8228f2eaa5da0cf79dfff5cea25d by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.ξ a05453682c8999447dd6f53efb617007 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.ξ a05453682c8999447dd6f53efb617007 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.mk 25ac9f29c6c3f9220000000000000000 by=claude-author -->
Review by claude-auditor: broader.
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.mk 25ac9f29c6c3f9220000000000000000 by=claude-auditor -->
* `SimplePredictable.eval H t ω = ∑_i ξ_i(ω) 1_{(t_i, t_{i+1}]}(t)`: the integrand as a process.
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.eval 3d79b84163943973343eb497386c5538 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Brownian.Ito.SimplePredictable.eval 3d79b84163943973343eb497386c5538 by=claude-auditor -->
* `Brownian.Ito.simpleIntegral W H t ω = ∑_i ξ_i(ω) (W_{t_{i+1} ∧ t} − W_{t_i ∧ t})`: the elementary
  integral `∫_0^t H dW`.
<!-- def-review: LevyStochCalc.Brownian.Ito.simpleIntegral 1a897ae182e91c2d9e8ab5364d5848bb by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Brownian.Ito.simpleIntegral 1a897ae182e91c2d9e8ab5364d5848bb by=claude-auditor -->
* `Brownian.Ito.masterApprox ℱ H … n`: for `H` jointly measurable, progressive and of finite energy
  on every horizon, a chosen simple integrand on `[0, n + 1]` whose coefficients are
  `ℱ_{t_i}`-measurable (`masterApprox_adapt`) and whose energy distance to `H` on `[0, n + 1]` is
  below `1/(n + 1)` (`masterApprox_within`), from the density of the adapted simple integrands: the
  approximating sequence of the construction. The choice does not affect the limit, which the
  isometry determines.
<!-- def-review: LevyStochCalc.Brownian.Ito.masterApprox 8590dd88f726df792bc395a002d2695e by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Brownian.Ito.masterApprox 8590dd88f726df792bc395a002d2695e by=claude-auditor -->
* `Brownian.Ito.masterLp … t n`: the class in `L²(P)` of `simpleIntegral W (masterApprox n) t` for
  `0 ≤ t ≤ n + 1`, and `0` otherwise.
<!-- def-review: LevyStochCalc.Brownian.Ito.masterLp ed9f750f32d4e782710be84c23dfa758 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Brownian.Ito.masterLp ed9f750f32d4e782710be84c23dfa758 by=claude-auditor -->
* `Brownian.Ito.stochasticIntegralBrownianLp … t`: the limit in `L²(P)` (`limUnder`) of
  `masterLp … t n` as `n → ∞`. The sequence is Cauchy at every `t ≥ 0` and `0` for `t < 0`, so
  `limUnder` never takes its junk value: this is the `L²` Itô integral `∫_0^t H dW` as an element of
  `L²(P)`, `0` before time `0`.
<!-- def-review: LevyStochCalc.Brownian.Ito.stochasticIntegralBrownianLp 06fc0ca46cd58663ccf8a97ed9638128 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Brownian.Ito.stochasticIntegralBrownianLp 06fc0ca46cd58663ccf8a97ed9638128 by=claude-auditor -->
* `Brownian.Ito.stochasticIntegralBrownian … t`: an `ℱ_t`-measurable function in that class
  (`AEStronglyMeasurable.mk`), chosen at each time separately: a version of `∫_0^t H dW` at each
  `t`, with no path regularity; the solution notion reads the Brownian integrals through a càdlàg
  version (the fields `fwd`, `bwd` of `PaperWeakSolution`).
<!-- def-review: LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian 2c173e4f8affd8d994743b6229ec7957 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian 2c173e4f8affd8d994743b6229ec7957 by=claude-auditor -->
* `Brownian.Ito.stochasticIntegral W ℱ hℱ H … T = stochasticIntegralBrownian … T`: the Itô integral
  `∫_0^T H dW` against a one-dimensional `(ℱ_t)`-Brownian motion, for `H` jointly measurable,
  progressive and of finite energy on every horizon. The integrands are progressive rather than
  predictable, the class of the `L²` integral of Karatzas–Shreve §3.2; for a predictable `H` it is
  the paper's integral. The integrands of the statements vanish off `[0, T]`, which gives the finite
  energy on every horizon.
<!-- def-review: LevyStochCalc.Brownian.Ito.stochasticIntegral 2c173e4f8affd8d9fb9c03a2213aee2d by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: LevyStochCalc.Brownian.Ito.stochasticIntegral 2c173e4f8affd8d9fb9c03a2213aee2d by=claude-auditor -->
* `MultidimBrownianMotion.stochasticIntegral W ℱ hℱ Z … T = ∑_j ∫_0^T Z^j dW^j`: the integral of a
  vector integrand against the `d`-dimensional `W`, coordinate by coordinate, one row of `∫ Z dW`
  for `Z ∈ ℝ^{m×d}`.
<!-- def-review: LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral 7a8c23649dc43d3d0eb5bb888b122b88 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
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
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.markedEnergy 2cb843d4d0d59f2db65e60392e647c8a by=claude-auditor -->
* `Poisson.Compensated.TimeGrid`, with projections `N₀`, `p` and constructor `.mk`: a grid
  `0 = p_0 < p_1 < ⋯ < p_{N₀}`, the values of `p` beyond `N₀` unused.
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid f743d5d40f14218f0000000000000000 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid f743d5d40f14218f0000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.N₀ 96a3829b277b5ce438918b7312dbff61 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.N₀ 96a3829b277b5ce438918b7312dbff61 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.p 57d3a20338cbc4687e319ddece66a22f by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.p 57d3a20338cbc4687e319ddece66a22f by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.mk 33f8672dd33944890000000000000000 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.mk 33f8672dd33944890000000000000000 by=claude-auditor -->
* `TimeGrid.dyadic T hT n`: the grid `p_i = i T / 2ⁿ`, `i ≤ 2ⁿ`, of `[0, T]`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.TimeGrid.dyadic 95a28fb6db0dc434182c96d67c581601 by=claude-author -->
Review by claude-auditor: faithful.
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
Review by claude-auditor: broader.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep a1ee2ea0e1457b990000000000000000 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.K 69b93339d92d0211761d8983c191e8a4 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.K 69b93339d92d0211761d8983c191e8a4 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.B cd1a4d6799bbdd79ee01c9f6b801a7a2 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.B cd1a4d6799bbdd79ee01c9f6b801a7a2 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.ξ 0be3e10909ab07b6258c2d3d03a8b983 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.ξ 0be3e10909ab07b6258c2d3d03a8b983 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.mk 3c5a9069f74059b30000000000000000 by=claude-author -->
Review by claude-auditor: broader.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.mk 3c5a9069f74059b30000000000000000 by=claude-auditor -->
* `MarkStep.Adapted ℱ G`: `ξ_{ik}` strongly `ℱ_{p_i}`-measurable for every piece `i < N₀` and mark
  set `k`: adaptedness at the left end of each piece.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.Adapted ecd786abe075b89b145b9c7361973099 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.Adapted ecd786abe075b89b145b9c7361973099 by=claude-auditor -->
* `MarkStep.eval G s e ω = ∑_i 1_{(p_i, p_{i+1}]}(s) ∑_k ξ_{ik}(ω) 1_{B_k}(e)`: the integrand as a
  field.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.eval 29db58ad6d1eaba10f37be13a59482ea by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.eval 29db58ad6d1eaba10f37be13a59482ea by=claude-auditor -->
* `MarkStep.integral N G t ω = ∑_i ∑_k ξ_{ik}(ω) Ñ((p_i ∧ t, p_{i+1} ∧ t] × B_k)(ω)`: the elementary
  compensated integral up to `t`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.integral 3186dcea8bb974d243fe79cd74ac17f2 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.MarkStep.integral 3186dcea8bb974d243fe79cd74ac17f2 by=claude-auditor -->
* `Poisson.Compensated.stageHorizon n = 2ⁿ`: the horizon of stage `n`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageHorizon c8740e4d49db17c3a53710c3133d9af0 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageHorizon c8740e4d49db17c3a53710c3133d9af0 by=claude-auditor -->
* `Poisson.Compensated.stageErr φ P n G = 𝔼 ∫_{[0, 2ⁿ]} ∫_E |φ − G.eval|² dν ds`: the energy
  distance of a step integrand to `φ` on the horizon of stage `n`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageErr b9fbd75c3a71823527cf969f16cf7a60 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageErr b9fbd75c3a71823527cf969f16cf7a60 by=claude-auditor -->
* `Poisson.Compensated.master N ℱ φ … n`: a chosen pair of a dyadic level `ℓ_n` and an adapted step
  integrand on the dyadic grid of level `ℓ_n` of `[0, 2ⁿ]`, within `1/(n + 1)` of `φ` in energy
  (`master_adapted`, `master_err`), the levels increasing (`master_level_succ`); `master._f` and
  `master.match_1` are the auxiliary declarations Lean generates for this recursion on `n`, with no
  content of their own. The choice does not affect the limit.
<!-- def-review: LevyStochCalc.Poisson.Compensated.master fe975a59e5bdb39048afe361b1d43cfe by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.master fe975a59e5bdb39048afe361b1d43cfe by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.master._f 424be9f1c393f5ccd609f8b82c95bb19 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.master._f 424be9f1c393f5ccd609f8b82c95bb19 by=claude-auditor -->
<!-- def-review: LevyStochCalc.Poisson.Compensated.master.match_1 39be9c3f3ff3768c322be17b50fb7b55 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.master.match_1 39be9c3f3ff3768c322be17b50fb7b55 by=claude-auditor -->
* `Poisson.Compensated.stageIntegral … n t = (master n).integral N t`: the integral of the stage-`n`
  approximant up to `t`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageIntegral 684f75cf6cc2aa0c47441d48e213f8c3 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageIntegral 684f75cf6cc2aa0c47441d48e213f8c3 by=claude-auditor -->
* `Poisson.Compensated.stageLp … t n`: its class in `L²(P)`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageLp 3b161903923f1566d14a46b6c0b141a8 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.stageLp 3b161903923f1566d14a46b6c0b141a8 by=claude-auditor -->
* `Poisson.Compensated.processLp … t`: the limit in `L²(P)` (`limUnder`) of `stageLp … t n`, a
  Cauchy sequence at every `t` (`stageLp_cauchySeq`), so never the junk value of `limUnder`:
  `∫_0^t ∫_E φ dÑ` as an element of `L²(P)`.
<!-- def-review: LevyStochCalc.Poisson.Compensated.processLp f8fb86e34b629e10db696374a7fa3068 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: LevyStochCalc.Poisson.Compensated.processLp f8fb86e34b629e10db696374a7fa3068 by=claude-auditor -->
* `Poisson.Compensated.process … t`: an `ℱ_t`-measurable function in that class, chosen at each time
  separately.
<!-- def-review: LevyStochCalc.Poisson.Compensated.process 0f01c66ebd3c9ea130e0117d5d2cc43b by=claude-author -->
Review by claude-auditor: faithful with representation choices.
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
Review by claude-auditor: faithful with representation choices.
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
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.Law.P2W d98c9fdcb435191872f24816c5ace010 by=claude-auditor -->
* `Law.P2.toP2W`: the identity map from `P2 E` to `P2W E`.
<!-- def-review: MVFBSDEJ.Law.P2.toP2W 6364ddbc2460c93ce43fdfac1320068b by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.Law.P2.toP2W 6364ddbc2460c93ce43fdfac1320068b by=claude-auditor -->
* `Law.P2W.toP2`: the identity map back.
<!-- def-review: MVFBSDEJ.Law.P2W.toP2 aa48515eb706b87c558e415eccf852f1 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.Law.P2W.toP2 aa48515eb706b87c558e415eccf852f1 by=claude-auditor -->
* `Law.P2W.instPseudoMetricSpace`: the distance `w2P` on `P2W E`, for `E` complete, Borel and second
  countable: the paper's `(P₂(E), W₂)`. It is recorded as a pseudometric, the separation of `W₂`
  (vanishing only on equal laws) not being used; the topology is the `W₂` topology all the same.
<!-- def-review: MVFBSDEJ.Law.P2W.instPseudoMetricSpace deb697e07b323d68c07f1938ba527f40 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.Law.P2W.instPseudoMetricSpace deb697e07b323d68c07f1938ba527f40 by=claude-auditor -->
* `Law.P2.mapOfLe μ hφ hc`: the image law `φ_# μ` for `φ` measurable with `‖φ x‖ ≤ c ‖x‖`, an
  element of `P₂(F)`, its second moment being at most `c²` times that of `μ`.
<!-- def-review: MVFBSDEJ.Law.P2.mapOfLe a3027fda85c8a68e15b12b295b9c5b34 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.Law.P2.mapOfLe a3027fda85c8a68e15b12b295b9c5b34 by=claude-auditor -->
* `System.lawToL2 μ = toL2_# μ`: a law on the tuple space carried to the same set with the Hilbert
  norm (`TupleL2`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.lawToL2 cd26c5371a931d00b9d2620e4a601586 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.System.lawToL2 cd26c5371a931d00b9d2620e4a601586 by=claude-auditor -->
* `System.P2WH HX HY HZY HUY`: the laws of finite second moment on the tuple space, carrying the
  2-Wasserstein distance of the Hilbert norm and the Borel σ-algebra of its topology; a type synonym
  of `P2 (Tuple HX HY HZY HUY)`, kept apart from its evaluation σ-algebra as `P2W` is.
<!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH 8b570604f2bfe77fd02ea1946ed372f6 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH 8b570604f2bfe77fd02ea1946ed372f6 by=claude-auditor -->
* `System.P2WH.toP2`: the identity map back to `P2 (Tuple HX HY HZY HUY)`.
<!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH.toP2 5dd79877dc9f47e46540cd4157bdedf5 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH.toP2 5dd79877dc9f47e46540cd4157bdedf5 by=claude-auditor -->
* `System.P2WH.instPseudoMetricSpace`: the pseudometric induced by `μ ↦ (lawToL2 μ).toP2W`, whose
  distance of `μ, μ'` is `w2 (toL2_# μ) (toL2_# μ')`, that is `w2H μ μ'`: `P₂(H)` with the
  paper's `W₂`.
<!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH.instPseudoMetricSpace e0b05718e48c06230c179aa7e26ebdeb by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH.instPseudoMetricSpace e0b05718e48c06230c179aa7e26ebdeb by=claude-auditor -->
* `System.TupleP2WH ν n m d`: `P2WH` for the channels `ℝⁿ`, `ℝᵐ`, `ℝ^{m×d}` and `L²(ν; ℝᵐ)`: the
  paper's `(P₂(H), W₂)`.
<!-- def-review: MVFBSDEJ.WellPosedness.System.TupleP2WH 18ca34ab14491b05ceae08abe9f47d1f by=claude-author -->
Review by claude-auditor: faithful.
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
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs fd49e3c7112f41550000000000000000 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.b bc08e9996ff84737d8975b81de3fa439 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.b bc08e9996ff84737d8975b81de3fa439 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.σ 9ce740f2b9edaee531a774987db0342b by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.σ 9ce740f2b9edaee531a774987db0342b by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.h 789edd1ca0ce74d33c81453fc8e552a4 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.h 789edd1ca0ce74d33c81453fc8e552a4 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.f c6dd01bda978de4685de4003d1087973 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.f c6dd01bda978de4685de4003d1087973 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.g e49c4b30976b5706c3a3b861d7256ce0 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.g e49c4b30976b5706c3a3b861d7256ce0 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.mk 04e3837a08a0193e0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.mk 04e3837a08a0193e0000000000000000 by=claude-auditor -->
* `System.uLift ν u`: the `L²(ν)` class of a mark-indexed vector `e ↦ u(e) ∈ ℝ^ι` when it is square
  integrable (and almost everywhere strongly measurable), and `0` otherwise, a junk value that a
  tuple of finite marked energy meets only on a `dt ⊗ dP`-null set of `(s, ω)`.
<!-- def-review: MVFBSDEJ.WellPosedness.System.uLift 20342aeccd26489f2122117451a2a160 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.uLift 20342aeccd26489f2122117451a2a160 by=claude-auditor -->
* `System.tupleAt ν X Y Z U s ω = (X_s(ω), Y_s(ω), Z_s(ω), U_s(ω, ·))`: `Θ_s(ω)` read from the
  coordinate processes, the rows `Z_{k,s}(ω)` forming the `m × d` channel and the jump channel the
  class `uLift` of `e ↦ (U_{k,s}(ω, e))_k`.
<!-- def-review: MVFBSDEJ.WellPosedness.System.tupleAt 5c7223a86c8e2dcd94922741f04aaf78 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.tupleAt 5c7223a86c8e2dcd94922741f04aaf78 by=claude-auditor -->
* `System.leftLimProc X i s ω = Function.leftLim (r ↦ X_i(r, ω)) s`: the left limit `X_{s−}(ω)`.
  Where the path has no left limit, Mathlib's `leftLim` returns `X_s(ω)`, a value the statements
  reach only on the null set of paths without left limits, the solution notions asking left limits
  almost surely. With it, `tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s` is `Θ⁻_s`.
<!-- def-review: MVFBSDEJ.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-auditor -->
* `System.diagonalInputs ν n m d ℱ P t`: the pairs `(Θ, μ)` with `Θ : Ω → H` strongly
  `ℱ_t`-measurable and square integrable and `μ = lawP2 P Θ`: `𝒟_t` of Definition 2.1, an element of
  `L²(Ω, ℱ_t; H)` being represented by a function in its class, which loses no class.
<!-- def-review: MVFBSDEJ.WellPosedness.System.diagonalInputs fcf89264f7b3c575afbaf0b8c6eade06 by=claude-author source=B:def:diag@fd07c69583cd5d9d981a16630c5c5edf5a6877c9b9a6bf69acc0c5632c5e0c3a -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.diagonalInputs fcf89264f7b3c575afbaf0b8c6eade06 by=claude-auditor source=B:def:diag@fd07c69583cd5d9d981a16630c5c5edf5a6877c9b9a6bf69acc0c5632c5e0c3a -->
* `System.GX G`: `x ↦ G x`, `ℝⁿ → ℝᵐ`, as a continuous linear map; `GX Gᵀ` is the adjoint, the
  paper's `G*` (`adjoint_GX`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.GX 63e2a9453a1500d8567ae4e516472ab8 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.System.GX 63e2a9453a1500d8567ae4e516472ab8 by=claude-auditor -->
* `System.GZ G`: `σ ↦ G σ` column by column, `ℝ^{n×d} → ℝ^{m×d}`, the Kronecker product `G ⊗ I_d` in
  the coordinates `(i, j)`: the action of `G` on the matrix channel.
<!-- def-review: MVFBSDEJ.WellPosedness.System.GZ c2eb31a2cb944229321c531fa6d8a32a by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.GZ c2eb31a2cb944229321c531fa6d8a32a by=claude-auditor -->
* `System.GU G ν`: `u ↦ (e ↦ G u(e))`, `L²(ν; ℝⁿ) → L²(ν; ℝᵐ)` (`compLpL`): the action of `G` on the
  jump channel, mark by mark almost everywhere (`coeFn_GU`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.GU af77e6209c5a6f021476723ff9b94c95 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.GU af77e6209c5a6f021476723ff9b94c95 by=claude-auditor -->
* `System.sMin G`: the square root of the least eigenvalue of `Gᵀ G` when `n ≤ m` and of `G Gᵀ` when
  `m < n`: the smallest singular value `s_min(G)` of Assumption 2.4, whose
  `c_G = s_min(G)⁻²` the statements write `(sMin G ^ 2)⁻¹`. When the matrix whose eigenvalues are
  taken is empty (`n = 0`, or `m = 0 < n`) the infimum is Lean's `0`, outside the paper's
  `n, m ≥ 1`; for a rank-deficient `G` it is `0` and `c_G` is Lean's `0⁻¹ = 0`, outside the full
  rank that Assumption 2.4 asks and the statements assume (`G.rank = min m n`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.sMin 42b2e53d2f710588e25de988c32456ea by=claude-author -->
Review by claude-auditor: faithful.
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
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.driftProc fb883e117d3ab2fe2788affb6a069047 by=claude-auditor -->
* `System.diffusionProc P T C X Y Z U i s ω j`: entry `(i, j)` of `σ(s, Θ_s(ω), μ_s)`, with the same
  choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.diffusionProc 2b164a230bfa865bab8693203c4b1ee8 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.diffusionProc 2b164a230bfa865bab8693203c4b1ee8 by=claude-auditor -->
* `System.driverProc P T C X Y Z U k ω s`: coordinate `k` of `f(s, Θ_s(ω), μ_s)`, with the same
  choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.driverProc 73a119504de32e3e6e17c4225604f734 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.driverProc 73a119504de32e3e6e17c4225604f734 by=claude-auditor -->
* `System.terminalVal P T C X k ω`: coordinate `k` of `g(X_T(ω), lawP2 P X_T)`, the paper's
  `g(X_T, Law(X_T))` for `X_T ∈ L²`, which the solution class `𝒮` gives (`sup_t 𝔼|X_t|² < ∞`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.terminalVal 0c1ad34f7c8c5cdbe0cc1f1dfea8adf8 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.terminalVal 0c1ad34f7c8c5cdbe0cc1f1dfea8adf8 by=claude-auditor -->
* `System.jumpProc T γ i s ω e = 1_{[0, T]}(s) γ_i(s, ω, e)`: a representative `γ` of the jump
  coefficient, cut to `[0, T]`; that `γ` represents `h` at `(s, Θ⁻_s, μ⁻_s)` is a field of the
  solution notion (`PaperAdmissible.jump_rep`).
<!-- def-review: MVFBSDEJ.WellPosedness.System.jumpProc bfa4317d32adaf7b2cab0921e18838d1 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.jumpProc bfa4317d32adaf7b2cab0921e18838d1 by=claude-auditor -->
* `Stability.esq x = ∑_i x_i²` in `[0, ∞]`: the squared Euclidean norm of a coordinate vector.
<!-- def-review: MVFBSDEJ.WellPosedness.Stability.esq 6cf496fa6f75fac11490c95295dbf617 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.Stability.esq 6cf496fa6f75fac11490c95295dbf617 by=claude-auditor -->

Verdict: faithful with representation choices.

## Assumptions 2.2–2.5 and (2.3) (`MVFBSDEJ/WellPosedness/Spec/Assumptions.lean`)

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
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel 6f73c7a1734b55b30000000000000000 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel.mk 02ba655dbb053b0b0000000000000000 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel.mk 02ba655dbb053b0b0000000000000000 by=claude-auditor -->
* `Spec.OriginValues T C`, with constructor `.mk`: `b(·, 0, δ₀)`, `σ(·, 0, δ₀)`, `h(·, 0, δ₀)` and
  `f(·, 0, δ₀)` lie in `L²` of Lebesgue measure on `(0, T)` (Bochner, with values in `L²(ν; ℝⁿ)` for
  `h`), `δ₀ = P2.dirac 0`: the origin values of Assumption 2.2. The open interval differs from
  `[0, T]` by a null set.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.OriginValues 6f73c7a1734b55b30000000000000000 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.OriginValues 6f73c7a1734b55b30000000000000000 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.OriginValues.mk 5ccb5872806ad4950000000000000000 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.OriginValues.mk 5ccb5872806ad4950000000000000000 by=claude-auditor -->
* `Spec.Assumption22 ℱ P T C ξ₀`, with constructor `.mk`: `ξ₀` strongly `ℱ_0`-measurable and square
  integrable, and `OriginValues T C`: Assumption 2.2, the element `ξ₀` of `L²(Ω, ℱ₀; ℝⁿ)`
  represented by a function in its class.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption22 4d16dbea7ba49fec0000000000000000 by=claude-author source=B:ass:integ@620004bb45c9de38ffbb405a6295e80a8aff61dc88a42a54c5a0bfb6d715ceed -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption22 4d16dbea7ba49fec0000000000000000 by=claude-auditor source=B:ass:integ@620004bb45c9de38ffbb405a6295e80a8aff61dc88a42a54c5a0bfb6d715ceed -->
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption22.mk 3cfe22ea044c06020000000000000000 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption22.mk 3cfe22ea044c06020000000000000000 by=claude-auditor -->
* `Spec.LipInteriorAt ℱ P t L C`: for all `(Θ, μ), (Θ', μ') ∈ 𝒟_t`, almost surely `|δb| + |δσ|_F +
  ‖δh‖ + |δf| ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖ + W₂(μ, μ'))`, the coefficients at `t` and `W₂` the
  Hilbert-norm `w2H`: the interior bound of Assumption 2.3 at one time.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInteriorAt 5ad9199da021d476f2be26fbc20e44ad by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInteriorAt 5ad9199da021d476f2be26fbc20e44ad by=claude-auditor -->
* `Spec.LipInterior ℱ P T L C`: `LipInteriorAt ℱ P t L C` for almost every `t ∈ [0, T]`.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInterior 5ad9199da021d4764670fe9b35f8c1e4 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInterior 5ad9199da021d4764670fe9b35f8c1e4 by=claude-auditor -->
* `Spec.LipTerminal ℱ P T L g`: for strongly `ℱ_T`-measurable square-integrable `X_T, X'_T`, almost
  surely `|g(X_T, ρ) − g(X'_T, ρ')| ≤ L (|X_T − X'_T| + W₂(ρ, ρ'))`, `ρ, ρ'` their laws on `ℝⁿ`
  (`lawP2`, `w2P`): the terminal bound of Assumption 2.3.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipTerminal ba56bc4929aee90fc20042d257c95726 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipTerminal ba56bc4929aee90fc20042d257c95726 by=claude-auditor -->
* `Spec.Assumption23 ℱ P T L C`, with constructor `.mk`: `L ≥ 0`, `LipInterior` and `LipTerminal`
  with `L`: Assumption 2.3.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23 5ad9199da021d4760000000000000000 by=claude-author source=B:ass:lip@b8f8011d64ebc530c32dbccf91a17ab0a565b6b0fd7c12eda5bada97aff51ffd -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23 5ad9199da021d4760000000000000000 by=claude-auditor source=B:ass:lip@b8f8011d64ebc530c32dbccf91a17ab0a565b6b0fd7c12eda5bada97aff51ffd -->
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23.mk e6fadc3dde19b05c0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23.mk e6fadc3dde19b05c0000000000000000 by=claude-auditor -->
* `Constants n m α β₁ β₂`, with constructor `.mk`: `α, β₁, β₂ ≥ 0`, `α + β₁ > 0`, `β₁ + β₂ > 0`,
  `β₁ > 0` if `m < n`, and `α, β₂ > 0` if `m > n`: the conditions on the constants in Assumption
  2.5.
<!-- def-review: MVFBSDEJ.WellPosedness.Constants 523a9f9cc9be2abd0000000000000000 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.Constants 523a9f9cc9be2abd0000000000000000 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.Constants.mk a0377c08c7c65e970000000000000000 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.Constants.mk a0377c08c7c65e970000000000000000 by=claude-auditor -->
* `Spec.pairing27 G C t θ θ' μ μ'`: `⟨δb, Gᵀ δy⟩ + ⟨δσ, Gᵀ δz⟩_F + ⟨−δf, G δx⟩ + ∫_E ⟨δh(e), Gᵀ
  δu(e)⟩ ν(de)` at two points and two laws: the integrand of the left side of the interior
  inequality of Assumption 2.5. The mark integral is the Bochner integral of the product of two
  `L²(ν)` representatives, which is integrable and does not depend on the representatives.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.pairing27 3951ca541ad316db35cf5a08ab3dce91 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.pairing27 3951ca541ad316db35cf5a08ab3dce91 by=claude-auditor -->
* `Spec.Mono27At ℱ P t G β₁ β₂ C`: for all `(Θ, μ), (Θ', μ') ∈ 𝒟_t`, `pairing27` along them is
  integrable and its expectation is at most `−β₁ 𝔼[|Gᵀ δY|² + |Gᵀ δZ|²_F + ‖Gᵀ δU‖²] − β₂ 𝔼|G δX|²`
  (Bochner integrals): the interior inequality of Assumption 2.5 at one time. Choice: the existence
  of the expectation of the pairing is asked, which the printed display presupposes; under the
  joint measurability and Assumption 2.3 it holds at almost every time for all square-integrable
  inputs, the coefficient differences being then measurable and square integrable.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Mono27At f8eb12ff2eed71b8d19f4b54d2691948 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Mono27At f8eb12ff2eed71b8d19f4b54d2691948 by=claude-auditor -->
* `Spec.Assumption25 ℱ P T G α β₁ β₂ C`, with constructor `.mk`: the terminal inequality
  `𝔼⟨δg_T, G δX_T⟩ ≥ α 𝔼|G δX_T|²` for strongly `ℱ_T`-measurable square-integrable `X_T, X'_T`, its
  pairing integrable; `Mono27At` for almost every `t ∈ [0, T]`; and `Constants`: Assumption 2.5,
  with the same choice for the terminal pairing.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25 a0fc1ba9071e126c0000000000000000 by=claude-author source=B:ass:mono@458c704c50984b796906ae68737de457547bce62e9f2e88ec0a742d4f7b0d280 -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25 a0fc1ba9071e126c0000000000000000 by=claude-auditor source=B:ass:mono@458c704c50984b796906ae68737de457547bce62e9f2e88ec0a742d4f7b0d280 -->
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25.mk 8e9681ce0d5f98640000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25.mk 8e9681ce0d5f98640000000000000000 by=claude-auditor -->

Verdict: faithful with representation choices.

## The tuple class `ℍ_weak` of the well-posedness paper (`System/PaperWeakSolution.lean`)

Manuscript (§2.3, body.tex:193–204): `𝒮 = S²_c(ℝⁿ) × S²_c(ℝᵐ) × H²_W × H²_N`, with `S²_c` the
càdlàg adapted processes with `sup_{t ≤ T} 𝔼|V_t|² < ∞` and `H²_W`, `H²_N` the predictable `Z`, `U`
with `𝔼 ∫_0^T |Z_t|²_F dt < ∞`, `𝔼 ∫_0^T ‖U_t‖²_{L²(ν)} dt < ∞`. The well-posedness paper's
`ℍ_weak` asks `𝔼 ∫_0^T |V_t|² dt < ∞` of the state components in place of the bound on `sup_{t ≤ T}`.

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
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakTuple f8659178ce7276550000000000000000 by=claude-auditor -->
<!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakTuple.mk 84e84b13114cd1940000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakTuple.mk 84e84b13114cd1940000000000000000 by=claude-auditor -->

Verdict: faithful with representation choices.

## The solution notion of the well-posedness paper (`MVFBSDEJ/PaperSpec/Setting.lean`, `System/PaperWeakSolutionInt.lean`, `Spec/Thm33.lean`)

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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperAdmissibleInt 920b75f0f6cfc8ef0000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperAdmissibleInt.mk 8c7c2b1a226bff7a0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolutionInt 327523dba68d2a760000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolutionInt.mk d799dadbb45890ae0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolutionInt.mk d799dadbb45890ae0000000000000000 by=claude-auditor -->
* `Spec.PaperWeakSolutionIntEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ`: `PaperWeakSolutionInt` over
  `enlJoint 𝒢₀ D h𝒢₀`, the usual augmentation of the filtration of `W, N` enlarged at time `0` by
  a σ-algebra `𝒢₀` independent of the driver (`hind₀`), on which `W` stays Brownian and `N`
  Poisson: the standing basis of `paper/body.tex:131–143`.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.PaperWeakSolutionIntEnl fee486406b67239ed77b642b59569585 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.PaperWeakSolutionIntEnl fee486406b67239ed77b642b59569585 by=claude-auditor -->
* `PaperSpec.A.WeakSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U`: for some `γ`, `PaperWeakSolutionIntEnl`
  with the coordinates of `ξ₀`, and every path of `X` and of `Y` has left limits on `(0, T]`, so
  that with the right-continuity of `PaperWeakTuple` every path is càdlàg on `[0, T]`: the
  companion's "`Θ ∈ ℍ_weak` satisfying (1.1)". The existential absorbs the representative of the
  jump coefficient.
  <!-- def-review: MVFBSDEJ.PaperSpec.WeakSolution 3220c6ff72b9eb82a9071b16fb195fd0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.PaperSpec.WeakSolution 3220c6ff72b9eb82a9071b16fb195fd0 by=claude-auditor -->
* `PaperSpec.A.Solution D h𝒢₀ hind₀ T C ξ₀ X Y Z U`: `WeakSolution` with
  `𝔼 sup_{t ∈ [0, T]} |X_t|² < ∞` and `𝔼 sup_{t ∈ [0, T]} |Y_t|² < ∞` (`esq`, the supremum inside
  the lower integral): a solution in `ℍ`. As `ℍ ⊂ 𝒮 ⊂ ℍ_weak` (`𝔼 sup ≥ sup 𝔼` and
  `𝔼 ∫_0^T ≤ T sup 𝔼`), the solution in `ℍ` of the companion's Theorem 3.5 is the solution in `𝒮`
  of `paper/body.tex:820–824`, unique already in `ℍ_weak` by its Theorem 3.3. The drift and driver
  integrals are pathwise, so no square integrability of `b` and `f` along `Θ` is asked; that
  matters only outside Assumptions 2.2–2.3.
  <!-- def-review: MVFBSDEJ.PaperSpec.Solution 3220c6ff72b9eb8278fda8b917b2b13b by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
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
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.perturb cf8326886c388246c2a105556e30345a by=claude-auditor -->

Verdict: faithful.

## Image laws (`MVFBSDEJ/Law/P2.lean`)

Manuscript (§2.3, body.tex:189–191): "The state-law case is recovered by restricting the interior
law argument to `Law(X_s)`", the image of the tuple law under the projection onto the state.

* `Law.P2.map μ hP hlip`: the image law `P_# μ` along a measurable `P` with `‖P x‖ ≤ ‖x‖`, an
  element of `P₂(F)`, its second moment being at most that of `μ`; with the projection onto the
  state channel it is the `X`-marginal `margX` of the state-law case.
<!-- def-review: MVFBSDEJ.Law.P2.map c2ab784ca43e0741f94705fcffdd5e14 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.Law.P2.map c2ab784ca43e0741f94705fcffdd5e14 by=claude-auditor -->

Verdict: faithful.

## The means of a law (`Examples/MeanField.lean`)

Manuscript (§8.1.1, §8.2.2, §8.2.4): the mean-field benchmarks depend on the law through the means
`m_X(μ) = 𝔼X`, `m_Y(μ) = 𝔼Y` of the tuple law and the barycentre `𝔟(ρ) = ∫ x ρ(dx)` of the
terminal law.

* `System.barycentre ρ = ∫ x ρ(dx)` (Bochner) for `ρ ∈ P₂(ℝⁿ)`: `𝔟(ρ)`; the identity is integrable
  under a law of finite second moment.
<!-- def-review: MVFBSDEJ.WellPosedness.System.barycentre d95f5f6816c664c9d2b2466a9a20df79 by=claude-author -->
Review by claude-auditor: faithful.
<!-- def-review: MVFBSDEJ.WellPosedness.System.barycentre d95f5f6816c664c9d2b2466a9a20df79 by=claude-auditor -->
* `System.tupleMean μ = ∫_H θ μ(dθ)` (Bochner): the vector `(m_X, m_Y, m_Z, m_U)(μ)` of the marginal
  means. When `L²(ν)` is separable (`E` countably generated and `ν` σ-finite, the paper's setting)
  the identity is integrable under `μ ∈ P₂(H)` and this is the mean. Without separability the
  identity need not be almost everywhere strongly measurable, and the integral can take Lean's junk
  value `0`; the statements that use `tupleMean` assume the paper's setting.
<!-- def-review: MVFBSDEJ.WellPosedness.System.tupleMean 0f984890fededa2abc6a565b493b6a39 by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: MVFBSDEJ.WellPosedness.System.tupleMean 0f984890fededa2abc6a565b493b6a39 by=claude-auditor -->

Verdict: faithful with representation choices.

## A representation of a martingale (`MVFBSDEJ/PaperSpec/Sec2Basics.lean`)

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
Review by claude-auditor: faithful with representation choices.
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
  satisfy Definition 3.3 (`APosteriori/Def33.lean`).
  <!-- def-review: APosteriori.OneStep.L2IncrementStep cc140e07ff0ea2250000000000000000 by=claude-author -->
  Review by claude-auditor: broader.
  <!-- def-review: APosteriori.OneStep.L2IncrementStep cc140e07ff0ea2250000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.mk d4476b074baf93540000000000000000 by=claude-author -->
  Review by claude-auditor: broader.
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.mk d4476b074baf93540000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.I f5a03ad46537453b4c848c1c09597ec5 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.I f5a03ad46537453b4c848c1c09597ec5 by=claude-auditor -->
* `L2IncrementStep.incrFun S U`: an `m'`-strongly measurable representative of `I U` (a choice
  of representative; statements use it up to null sets).
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.incrFun 9daf4261d2286a32b5055fe611d1e5af by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.incrFun 9daf4261d2286a32b5055fe611d1e5af by=claude-auditor -->
* `toLpMeas m hU hUm`: the class of an `m`-strongly measurable square-integrable `U` in
  `lpMeas` (the closed subspace of `L²` of `m`-measurable classes).
  <!-- def-review: APosteriori.OneStep.toLpMeas d772b0c82ed193a85e302df2939e7fcd by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.OneStep.toLpMeas d772b0c82ed193a85e302df2939e7fcd by=claude-auditor -->
* `IsonormalFamily μ H m m' τ`, with constructor and field `j`: variables `j h`, `h ∈ H`, linear up
  to null sets, centred, square integrable with `E|j h|² = τ ‖h‖²`, `m'`-measurable up to null
  sets and independent of `m`: the increments `h ↦ ∫_{(s,t]} h dL` of a driver with independent
  increments on deterministic integrands.
  <!-- def-review: APosteriori.OneStep.IsonormalFamily cc140e07ff0ea2250000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.OneStep.IsonormalFamily cc140e07ff0ea2250000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.mk a8662a199ec8040b0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.mk a8662a199ec8040b0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.j 19c0b679f3fd1d4a7d49a1eeb82236a0 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.j 19c0b679f3fd1d4a7d49a1eeb82236a0 by=claude-auditor -->
* `setToL2 B h = 1_B · j h` (`0` for a non-measurable `B`), `setOp B` the same as a continuous
  linear map of `h`, `setToL2S T f = ∑ₓ T(f⁻¹{x}) x` and `setToL2Sₗ` its linear form on simple
  `L²` functions, `simpleOpₗ`/`simpleOp` the map `∑ₖ 1_{Bₖ} hₖ ↦ ∑ₖ 1_{Bₖ} j hₖ` on the
  `m`-measurable simple integrands (of the trimmed measure), `simpleToLpMeas` their inclusion
  into `lpMeas`, `extOp` the continuous extension of `simpleOp` to all of `lpMeas`, and
  `L2IncrementStep.ofIsonormal` the increment step it defines: the standard construction of the
  one-step integral as the isometric extension from simple integrands.
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.setToL2 851a154cb9f74f5a4731ec29e1898b03 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.setToL2 851a154cb9f74f5a4731ec29e1898b03 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.setOp 98aba32329abf30d05a1b549665d6f12 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.setOp 98aba32329abf30d05a1b549665d6f12 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.setToL2S f7446eb269a9cbe465cfcacbf89a0aa7 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.OneStep.setToL2S f7446eb269a9cbe465cfcacbf89a0aa7 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.setToL2Sₗ 8906ca6caeca8143ccf4927bc6dbe536 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.OneStep.setToL2Sₗ 8906ca6caeca8143ccf4927bc6dbe536 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.simpleOpₗ 58f91245053c597142b342884f40c883 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.simpleOpₗ 58f91245053c597142b342884f40c883 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.simpleOp 1ce96302fdbee83277a4ffcb47ab411f by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.simpleOp 1ce96302fdbee83277a4ffcb47ab411f by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.simpleToLpMeas 1f67191297ae97a45841bd6b2d61e9b2 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.OneStep.simpleToLpMeas 1f67191297ae97a45841bd6b2d61e9b2 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.extOp dbf2349cfa844399ce675a3d7525b1cf by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.OneStep.IsonormalFamily.extOp dbf2349cfa844399ce675a3d7525b1cf by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.ofIsonormal fe081c41328a3ffbeb13fb931de6812c by=claude-author -->
  Review by claude-auditor: faithful.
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
  Review by claude-auditor: broader.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers 7c9504389d37cf6f0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.mk 33f3f6be029b05800000000000000000 by=claude-author -->
  Review by claude-auditor: broader.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.mk 33f3f6be029b05800000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.ℱ 43e1304ab4adc40064d18830a6f31420 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.ℱ 43e1304ab4adc40064d18830a6f31420 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.τ 41e756f7059eeccfbe98ab7487f09658 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.τ 41e756f7059eeccfbe98ab7487f09658 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.step 236bbb3cf8e70683d1031ddf80253f9a by=claude-author -->
  Review by claude-auditor: broader.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.step 236bbb3cf8e70683d1031ddf80253f9a by=claude-auditor -->
* `HGridDrivers.LeFiltration D ℱ T`: `D.ℱ k ≤ ℱ (k T / N)` at every node `k ≤ N`, the node
  σ-algebras of the drivers inside the filtration `ℱ` at the nodes of the uniform grid of horizon
  `T`. It ties the drivers to the grid at which the scheme reads the coefficients
  (`HVecTuple.Follows`, at `gridPt T N i`); with `D.τ = T / N` it is the uniform grid of §3. For
  the grid drivers of the enlarged filtration it holds with equality
  (`levyL2GridDriversEnl_leFiltration`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.LeFiltration fbb7cb3f97cf1ade9fa5a614721c33b2 by=claude-author -->
  Review by claude-auditor: faithful.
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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HGridDrivers.incr a4667538766d074dac6485f6e5f51a3b by=claude-auditor -->
* `cum F i = ∑_{j < i} F j`: the cumulative sums along the nodes.
  <!-- def-review: APosteriori.CoupledFBSDEJ.cum 52351550d1d19d110105408a6c44efdc by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.cum 52351550d1d19d110105408a6c44efdc by=claude-auditor -->
* `gridNode τ i = i τ`: the `i`-th node of the grid of step `τ`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.gridNode a8a80bf6aa8d49c580405fc49e2fa862 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.gridNode a8a80bf6aa8d49c580405fc49e2fa862 by=claude-auditor -->
* `LevyL2Integrand d ν = ℝᵈ ⊕₂ L²(ν)`: the integrand `(z, u)` of one real coordinate, with
  `‖(z, u)‖² = |z|² + ‖u‖²_{L²(ν)}`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.LevyL2Integrand 1c1d1e03a7e1cb129a6f4e2a28250988 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.LevyL2Integrand 1c1d1e03a7e1cb129a6f4e2a28250988 by=claude-auditor -->
* `levyCellMap D s t (z, u) = ∑ⱼ zⱼ (Wʲ_t − Wʲ_s) + ∫_{(s,t]} ∫_E u dÑ`, the jump term the
  representative `compensatedProfileRepr` for the joint filtration at `t`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyCellMap 78e16d1caa7f3652b3dd51695af5120a by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyCellMap 78e16d1caa7f3652b3dd51695af5120a by=claude-auditor -->
* `levyCellIsonormalOver`, `levyL2StepOver`, `levyL2GridStepOver`, `levyL2GridDriversOver`: the
  cell map over `(s, t]` as an isonormal family from `𝔽_s` to `𝔽_t` (for a filtration `𝔽`
  containing the joint one and independent of the cell maps), its increment step, the step over
  the grid cell `(iτ, (i+1)τ]`, and the grid drivers with node σ-algebras `𝔽_{iτ}`: the
  discrete drivers `(ΔWᵢ, ΔÑᵢ)` of the scheme over `𝔽`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyCellIsonormalOver f4a4b07217ffed2bcdc5c4d774b9119d by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyCellIsonormalOver f4a4b07217ffed2bcdc5c4d774b9119d by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyL2StepOver 91925704eeda59d1306061a7cb357493 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyL2StepOver 91925704eeda59d1306061a7cb357493 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyL2GridStepOver 6acdcd0e68c4cb92887b1e3065eb3440 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyL2GridStepOver 6acdcd0e68c4cb92887b1e3065eb3440 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyL2GridDriversOver 75563fc13b7e8b7fe06c6c3ae2a5c5b0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.levyL2GridDriversOver 75563fc13b7e8b7fe06c6c3ae2a5c5b0 by=claude-auditor -->
* `levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N`: those drivers over the initially enlarged
  filtration `enlJoint 𝒢₀ D h𝒢₀` (joint filtration of the driver with an independent initial
  σ-algebra), the filtration of the paper's §2.1, on the grid `tᵢ = iτ`: the discrete drivers
  `(ΔWᵢ, ΔÑᵢ)` of Definition 3.3. Their steps are local and satisfy its increment identities;
  the statements take `τ = T/N`.
  <!-- def-review: APosteriori.levyL2GridDriversEnl 2b04e66632c6e5f83ef800d8a28fdb63 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.levyL2GridDriversEnl 2b04e66632c6e5f83ef800d8a28fdb63 by=claude-auditor -->
* `gridDW D τ i j = Wʲ_{(i+1)τ} − Wʲ_{iτ}`: the increment `ΔWᵢʲ` of the driver's Brownian motion
  over the grid cell `(iτ, (i+1)τ]`, the paper's `ΔWᵢ` coordinatewise.
  <!-- def-review: APosteriori.gridDW 58e686f20f263f72b85bd6affb403ff9 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.gridDW 58e686f20f263f72b85bd6affb403ff9 by=claude-auditor -->
* `jumpIntegrand d ν u = (0, u)`: the embedding of a mark profile `u ∈ L²(ν)` into the integrands
  `ℝᵈ ⊕₂ L²(ν)`, a linear isometry.
  <!-- def-review: APosteriori.CoupledFBSDEJ.jumpIntegrand df1d0a87a435093728d2d412319af9a6 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.jumpIntegrand df1d0a87a435093728d2d412319af9a6 by=claude-auditor -->
* `lpMeasCompL μ m e`, `L2IncrementStep.restrict S e`: composition with a linear isometry
  `e : H' → H` on the square-integrable `m`-measurable integrands, and the increment step
  `U ↦ Iᵢ (e ∘ U)` it induces; no new probabilistic content.
  <!-- def-review: APosteriori.OneStep.lpMeasCompL ac0e5df7599627f2f0e38ec509995362 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.OneStep.lpMeasCompL ac0e5df7599627f2f0e38ec509995362 by=claude-auditor -->
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.restrict 254404ca65a21dc74b9f823f422fe428 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.OneStep.L2IncrementStep.restrict 254404ca65a21dc74b9f823f422fe428 by=claude-auditor -->
* `gridJump D h𝒢₀ hind₀ hτ i ha ham = Iᵢ (0, a)`: for a square-integrable random mark profile `a`
  measurable at `tᵢ`, the compensated integral `∫ a ΔÑᵢ` over the cell `(tᵢ, tᵢ₊₁]`, the jump
  component of the increment step of `levyL2GridDriversEnl`. For a deterministic profile `u` and
  `a = 1_s u` it is `1_s ∫_{(tᵢ,tᵢ₊₁]} ∫ u dÑ` (`gridJump_indicator_ae_eq`), the paper's `∫ a ΔÑᵢ`.
  <!-- def-review: APosteriori.gridJump 1c23eed8ed7d2cc3b8eff7a23f2f4913 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.gridJump 1c23eed8ed7d2cc3b8eff7a23f2f4913 by=claude-auditor -->
* `SimpleProfile E ν` (constructor, fields `K`, `B`, `c`) with `toFun = ∑ₖ cₖ 1_{Bₖ}`: a simple
  mark function on finitely many disjoint mark sets of finite intensity; `stepIntegral` its
  compensated integral `∑ₖ cₖ Ñ((a, b] × Bₖ)`.
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile db8abd248df007070000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile db8abd248df007070000000000000000 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.mk 7ffbe0fa1e9bfea20000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.mk 7ffbe0fa1e9bfea20000000000000000 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.K 9b4a61383e0ec0dfd8b81da79be51aca by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.K 9b4a61383e0ec0dfd8b81da79be51aca by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.B a9783b721bb4b3c6417437f7afd3c436 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.B a9783b721bb4b3c6417437f7afd3c436 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.c 915f21eb2584394276af85b7fe38ed48 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.c 915f21eb2584394276af85b7fe38ed48 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.toFun 9fbaf9a86f4a4d8c4573d7561f7205fb by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.toFun 9fbaf9a86f4a4d8c4573d7561f7205fb by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.SimpleProfile.stepIntegral b3a2369982d5c4d3d39ab43903aa4b49 by=claude-author -->
  Review by claude-auditor: faithful.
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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: LevyStochCalc.Poisson.IsCompensatedProfile 9612c1f8e6218bbc03021679f3cc3e42 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.compensatedProfile cff0d85731cf9f38b3f8b9aed2cb42f0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: LevyStochCalc.Poisson.compensatedProfile cff0d85731cf9f38b3f8b9aed2cb42f0 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.compensatedProfileRepr 9bd6b74f67bde571dc0620a02937a90c by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData c888562a397aee0c0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.mk 74cfc2b81bda768d0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.mk 74cfc2b81bda768d0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.X bfe15ae43c1b84b635d9dc4662cd44a8 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.X bfe15ae43c1b84b635d9dc4662cd44a8 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.b a678ef0fb312b446c6e6fb786c5cddca by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.b a678ef0fb312b446c6e6fb786c5cddca by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.s a95e3bcc0d7752107439104044c050bd by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.s a95e3bcc0d7752107439104044c050bd by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.sv f1e8180fb970a6ccdff09389ebad743c by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.sv f1e8180fb970a6ccdff09389ebad743c by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.IsScheme a815df85d0ab1024f847705548cb84f8 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.IsScheme a815df85d0ab1024f847705548cb84f8 by=claude-auditor -->
* `HBackwardData D` (constructor, fields `Y`, `Z`, `M`, `f`, `g`): a backward coordinate,
  square-integrable adapted `Yₖ`, `ℱᵢ`-measurable integrands `Zᵢ ∈ H`, a square-integrable
  adapted `M` with `M₀ = 0`, martingale increments orthogonal to every `Iᵢ U`, and driver and
  terminal values; `HBackwardData.Zv` the integrand in `lpMeas`; `HBackwardData.IsScheme`
  (constructor) `Y_{i+1} = Yᵢ − τ fᵢ + Iᵢ Zᵢ + (M_{i+1} − Mᵢ)` and `Y_N = g` almost surely:
  the backward Euler step with the Kunita–Watanabe remainder `ΔMᵢ`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData c888562a397aee0c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData c888562a397aee0c0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.mk 770adb1c773f44b50000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.mk 770adb1c773f44b50000000000000000 by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin (N + 1)` is the initial node, so `M_zero` is
  `M₀ = 0`, so `HBackwardData.mk` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.mk e41c7ef8681a048d0000000000000000 by=claude-author -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.Y cbc759904ff8198da8a4d2ce90259188 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.Y cbc759904ff8198da8a4d2ce90259188 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.Z f9448ecd451a2107b62b82b1627717ae by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.Z f9448ecd451a2107b62b82b1627717ae by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.M cbc759904ff8198d45805691a2a9f5c5 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.M cbc759904ff8198d45805691a2a9f5c5 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.f 3be598a5e42948aad5789d272f74f670 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.f 3be598a5e42948aad5789d272f74f670 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.g a52fe4902d11aa838851e9a1c90ce541 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.g a52fe4902d11aa838851e9a1c90ce541 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.Zv 47b8b3d10a43c069ef739b291d7d048c by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.Zv 47b8b3d10a43c069ef739b291d7d048c by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsScheme 8e5fad78835f274b0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsScheme 8e5fad78835f274b0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsScheme.mk 912f842a2fd422630000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple 02853f9d3b6e75680000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.mk cfc9856da4b508e60000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.mk cfc9856da4b508e60000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.fwd d2491f42c948b59fdd1e46ec5dcf9f72 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.fwd d2491f42c948b59fdd1e46ec5dcf9f72 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.bwd 10794e8a64bd149a804047014ae28ee0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.bwd 10794e8a64bd149a804047014ae28ee0 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme 87fe96b42e7ea1640000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme 87fe96b42e7ea1640000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme.mk 45c88b14efddd3200000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme.mk 45c88b14efddd3200000000000000000 by=claude-auditor -->
* `xAt`, `yAt`: the states `Xₖ ∈ ℝⁿ`, `Yₖ ∈ ℝᵐ`; `zuAt`: the integrand state
  `(Zᵢ, Uᵢ) ∈ ℝ^{m×d} ⊕₂ L²(ν; ℝᵐ)` whose coordinate `c` is the integrand of the backward
  coordinate `c`; `nodeState i = (Xᵢ, Yᵢ, Zᵢ, Uᵢ) ∈ H`, a point of `TupleH`, whose norm is the
  maximum of the channel norms. The norm enters through the laws: `Law Θᵢ ∈ P₂(TupleH)`, on which
  `w2P` is within a factor `2` of the paper's Hilbert-norm `W₂`; the statements with an exact
  constant use `w2H`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.xAt 15d9cbb6ae2f671a6bd6845b0038b32a by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.xAt 15d9cbb6ae2f671a6bd6845b0038b32a by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.yAt abb7b3e427222187451bd8ad184658d1 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.yAt abb7b3e427222187451bd8ad184658d1 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.zuAt dad172e49c1f5ea2e640886c317170f8 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.zuAt dad172e49c1f5ea2e640886c317170f8 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.nodeState 075d5169acd54249fffff1b9062fe3a7 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.nodeState 075d5169acd54249fffff1b9062fe3a7 by=claude-auditor -->
* `evalB`, `evalS`, `evalF`, `evalG`: `b`, `(σ_{a·}, h_a)`, `f` at `(tᵢ, Θᵢ, Law Θᵢ)` and
  `g(X_N, Law X_N)`, with `tᵢ = gridPt T N i` and the laws `lawP2` (of square-integrable node
  states, so never the junk `δ₀`); `HVecTuple.Follows` (constructor): the tuple's coefficient
  values are these. A tuple that solves the scheme and follows `C` satisfies the Euler steps
  (3.1)–(3.2) for `C` except their initial condition: an exact discrete solution also needs
  `X₀ = ξ₀`, and the step of the drivers to be that of the coefficient times, `τ = T/N`; the
  propositions add both (`DiscreteSolution`, or `X₀ = ξ₀` over `levyL2GridDriversEnl … hτ N`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalB ef6fb23f8deb1e5a04f0e0554bdba48f by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalB ef6fb23f8deb1e5a04f0e0554bdba48f by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalS faf457932757e4d6d21c05aaa963ad9d by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalS faf457932757e4d6d21c05aaa963ad9d by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalF ebc4dc6ceb82f33ab6785977b1edff47 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalF ebc4dc6ceb82f33ab6785977b1edff47 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalG 44bcf908d0638f28294b7ef4ae437b60 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalG 44bcf908d0638f28294b7ef4ae437b60 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Follows f3cf380e467350bf0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Follows f3cf380e467350bf0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Follows.mk 403190eda41353a60000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Follows.mk 403190eda41353a60000000000000000 by=claude-auditor -->
* `HVecTuple.EvalMemLp` (constructor, fields `b`, `s`, `f`): `evalB i a`, `evalS i a` and
  `evalF i c` are square integrable at every node and coordinate, the coefficients along the node
  states in `L²`. For the grid sampling of a solution it is what makes the auxiliary tuple of
  (B:eq:auxcont) a candidate (`auxSampled`); `lem_freezing_error` asserts it under `ω(τ) < ∞`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.EvalMemLp f3cf380e467350bf0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.EvalMemLp f3cf380e467350bf0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.EvalMemLp.mk c98d1bdbc75377a80000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.EvalMemLp.mk c98d1bdbc75377a80000000000000000 by=claude-auditor -->
* `gridPt T N i = i T / N`: the node `tᵢ` of the uniform grid.
  <!-- def-review: APosteriori.gridPt ec0979baedac5e59e16cf05cacc9e0f7 by=claude-author -->
  Review by claude-auditor: faithful.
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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand 02853f9d3b6e75680000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.mk 7679e70a0088408d0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.mk 7679e70a0088408d0000000000000000 by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin (N + 1)` is the initial node, so `M_zero` is
  `M₀ = 0`, so `HVecCand.mk` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.mk f864c3b06c4303f10000000000000000 by=claude-author -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.X a576a6a6d4f0fcbf1aeb8cd1d1206fcd by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.X a576a6a6d4f0fcbf1aeb8cd1d1206fcd by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Y 0c800876d85cbd991c061749d41d9738 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Y 0c800876d85cbd991c061749d41d9738 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Z 25fb4d37400a3066c71500cd0a83b8fb by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Z 25fb4d37400a3066c71500cd0a83b8fb by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.M 0c800876d85cbd99c3ce79b385062211 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.M 0c800876d85cbd99c3ce79b385062211 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.cand 65c8b82ab27a9260841786692b24b694 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.cand 65c8b82ab27a9260841786692b24b694 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.toTuple 525c8cb32cec566a3653a96cb3fb17e0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.toTuple 525c8cb32cec566a3653a96cb3fb17e0 by=claude-auditor -->
* `HVecCand.resX`, `HVecCand.resY`: the cumulative residual paths of Definition 3.9,
  `Cˣᵢ = X_{i+1} − X₀ − ∑_{j≤i} (b_j τ + I_j (σ, h)_j)` and
  `Cʸᵢ = Y_{i+1} − Y₀ + ∑_{j≤i} (f_j τ − I_j (Z_j, U_j)) − M_{i+1}`, the coefficients read at
  the candidate's node states and laws.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resX d9b31b328f7403928002febe1662deeb by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resX d9b31b328f7403928002febe1662deeb by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin (N + 1)` is the initial node and the
  cumulative sum runs over the nodes `j ≤ i`, so `resX` means what the entry above reads; the reading
  stands.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resX 7bfc442b11258b5fefb1e554f1ccef9d by=claude-author -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resY 00e54a28cc5b4bef352e5f1672a4a0a6 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resY 00e54a28cc5b4bef352e5f1672a4a0a6 by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin (N + 1)` is the initial node and the
  cumulative sum runs over the nodes `j ≤ i`, so `resY` means what the entry above reads; the reading
  stands.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resY a63f5516ec921c61ddaa6afbffb0eba8 by=claude-author -->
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
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi 9d339a46aa27739b306889a8f666d864 by=claude-author source=B:def:Epi@e11b8fe2d2979a9d09203fbdd6de9c0403120bfaa1df43bc483beeb135ad6790 source=B:eq:intro-epi@10c9dd5914fe8814a48cc8b899a1f229137650fc79cd4b0a35260240f7fe9802 -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi 9d339a46aa27739b306889a8f666d864 by=claude-auditor source=B:def:Epi@e11b8fe2d2979a9d09203fbdd6de9c0403120bfaa1df43bc483beeb135ad6790 source=B:eq:intro-epi@10c9dd5914fe8814a48cc8b899a1f229137650fc79cd4b0a35260240f7fe9802 -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Dpi 28470905c599335c5b1506cd4a7e96ba by=claude-author source=B:eq:Dpi@586d9834f92e22a5edf4779a533f43e1abef92f907ab216c7cd262ac7f813505 -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Dpi 28470905c599335c5b1506cd4a7e96ba by=claude-auditor source=B:eq:Dpi@586d9834f92e22a5edf4779a533f43e1abef92f907ab216c7cd262ac7f813505 -->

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
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.lpCoord 0d22b3b9ab737a32be296243ffb78dcd by=claude-auditor -->
  <!-- def-review: APosteriori.lpPiIsometry 39214b8521a916e09688a31a4ec6be13 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.lpPiIsometry 39214b8521a916e09688a31a4ec6be13 by=claude-auditor -->
  <!-- def-review: APosteriori.lpPiEquiv cea84981548e82b0dcef5d5d9ce63c27 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.lpPiEquiv cea84981548e82b0dcef5d5d9ce63c27 by=claude-auditor -->
  <!-- def-review: APosteriori.rowsEquiv b18f5cd8bce4b702ccda6baa3c81b781 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.rowsEquiv b18f5cd8bce4b702ccda6baa3c81b781 by=claude-auditor -->
  <!-- def-review: APosteriori.piLpZip 7a1a4aff50813c8ebac9f17f46a585df by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.piLpZip 7a1a4aff50813c8ebac9f17f46a585df by=claude-auditor -->
  <!-- def-review: APosteriori.integrandCoordEquiv e350ef2c46abe1619a407bdee371b136 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.integrandCoordEquiv e350ef2c46abe1619a407bdee371b136 by=claude-auditor -->

## Paper B: the linear benchmark of §8.1.1 (`APosteriori/Benchmark.lean`)

* `kerPerpProj G`: the orthogonal projection of `ℝⁿ` onto `(ker G)^⊥`, which is `G⁺G` for the
  Moore–Penrose pseudoinverse `G⁺`.
  <!-- def-review: APosteriori.kerPerpProj f9a7e6341a9f116bcc874ba864a96399 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.kerPerpProj f9a7e6341a9f116bcc874ba864a96399 by=claude-auditor -->
* `benchCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀`: `b = ā G⁺G m_X(μ) − β₁ Gᵀ y`, `σ = σ₀ − β₁ Gᵀ z`,
  `h = h₀ − β₁ Gᵀ u`, `f = β₂ G x + c̄ G m_X(μ)`, `g(x, ρ) = G x + Ḡ G 𝔟(ρ)`, with `m_X(μ)` the
  state mean of the tuple law (`tupleMean`) and `𝔟(ρ)` the barycentre; `Gᵀ` is the adjoint of
  `GX`, `GZ`, `GU`. This is the benchmark of §8.1.1 entry by entry, with `G*` read as `Gᵀ`.
  <!-- def-review: APosteriori.benchCoeffs b488f235b1b4b5d3609884ab063da8cf by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.inventoryCoeffs 7a75e8b453f437b1fbc35733654f1151 by=claude-auditor -->

## Paper B: training batches and empirical laws (`APosteriori/Law/Empirical.lean`, `APosteriori/TrainingBatch.lean`)

* `empiricalMeasure x = (1/B) ∑_b δ_{x_b}`; `P2.empirical x`: the same as an element of `P₂(E)`
  (for `B ≥ 1`).
  <!-- def-review: APosteriori.Law.empiricalMeasure 9aa984bd2a26c30a5397c48a2bf328b4 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.Law.empiricalMeasure 9aa984bd2a26c30a5397c48a2bf328b4 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.Law.P2.empirical 5b2e21012646f2a698c43ffe2f0cf008 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.Law.P2.empirical 5b2e21012646f2a698c43ffe2f0cf008 by=claude-auditor -->
* `TrainBatch Ω ν B N n m d` (constructor, fields `X`, `Y`, `Z`, `incr`): `B` particles with states,
  integrands `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)` and realised increments `w ↦ I^{(b)}_i w`, all
  functions of the sample point. No law, linearity or measurability is imposed on the
  increments, so statements over `TrainBatch` are pathwise and hold in particular for the
  simulated Brownian and compensated Poisson increments of §8.2.1.
  <!-- def-review: APosteriori.TrainBatch 20bde4b5641d2b320000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.TrainBatch 20bde4b5641d2b320000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.mk 7f2be96687ba043c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.TrainBatch.mk 7f2be96687ba043c0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.X 3b6d25f497b5bdda88556175375f3d22 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.X 3b6d25f497b5bdda88556175375f3d22 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.Y 8d6ab93069fa32a0b4c43cd957d5f9c9 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.Y 8d6ab93069fa32a0b4c43cd957d5f9c9 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.Z f6a1393b9b284744b699fc32525c4e0b by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.TrainBatch.Z f6a1393b9b284744b699fc32525c4e0b by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.incr 111ba1076d66485104dc82685b3a47fe by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.TrainBatch.incr 111ba1076d66485104dc82685b3a47fe by=claude-auditor -->
* `xAt`, `nodeState`: the particle's forward state and node state `Θ^{(b)}_i ∈ H`; `lawHat i`:
  the same-batch empirical tuple law `μ̂ᵢ = (1/B) ∑_b δ_{Θ^{(b)}_i}`; `lawHatT`: the empirical
  terminal law `ρ̂_N = (1/B) ∑_b δ_{X^{(b)}_N}`.
  <!-- def-review: APosteriori.TrainBatch.xAt a3c03fc41743133c03f4a9c511ea9366 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.xAt a3c03fc41743133c03f4a9c511ea9366 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.nodeState 5a4bfb6723ec99ee376ca73b677c0266 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.TrainBatch.nodeState 5a4bfb6723ec99ee376ca73b677c0266 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.lawHat b5f0b6b6fd4b1279ad2fdab6345e84e1 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.lawHat b5f0b6b6fd4b1279ad2fdab6345e84e1 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.lawHatT b345bbfb2528c7c6633d13c91d75aa86 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.lawHatT b345bbfb2528c7c6633d13c91d75aa86 by=claude-auditor -->
* `drift`, `fwdIntegrand`, `driver`, `terminal`: `b`, `(σ_{a·}, h_a)`, `f` at
  `(tᵢ, Θ^{(b)}_i, μ̂ᵢ)` and `g(X^{(b)}_N, ρ̂_N)`.
  <!-- def-review: APosteriori.TrainBatch.drift 231f6d3ae9d4107a11ed81a8f6a781e4 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.drift 231f6d3ae9d4107a11ed81a8f6a781e4 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.fwdIntegrand cb41d99394a158833d964cdae061b899 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.TrainBatch.fwdIntegrand cb41d99394a158833d964cdae061b899 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.driver 1275ab6da93c29cdf4ec31f53db21539 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.driver 1275ab6da93c29cdf4ec31f53db21539 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.terminal 152b9dc6b9b5868a1bce1479be0393a0 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.terminal 152b9dc6b9b5868a1bce1479be0393a0 by=claude-auditor -->
* `defect`: `ρ^{(b)}_{c,i} = Y_{c,i+1} − Y_{c,i} + f_c τ − Iᵢ (Z_{c·,i}, U_{c,i})`; `mismatch`:
  `e^{(b)}_c = Y_{c,N} − g_c`; `resX`, `resY`: the cumulative residual paths of Definition 3.9 at
  the same-batch laws, with no orthogonal martingale.
  <!-- def-review: APosteriori.TrainBatch.defect 1275ab6da93c29cd9ad5437a651e1a51 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.defect 1275ab6da93c29cd9ad5437a651e1a51 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.mismatch 152b9dc6b9b5868a0b9c1720e7252efd by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.mismatch 152b9dc6b9b5868a0b9c1720e7252efd by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.resX 4dbcce270caa15c072b4c2a37d246e50 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.resX 4dbcce270caa15c072b4c2a37d246e50 by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin (N + 1)` is the initial node and `Finset.Iic
  i` holds the nodes `j ≤ i` of the standard order, so `resX` means what the entry above reads; the
  reading stands.
  <!-- def-review: APosteriori.TrainBatch.resX 231f6d3ae9d4107ac70711b78b2ef1a7 by=claude-author -->
  <!-- def-review: APosteriori.TrainBatch.resY 373bea195632aeacffce2d24729b49e9 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.resY 373bea195632aeacffce2d24729b49e9 by=claude-auditor -->
* `loss = (1/B) ∑_b (E|e^{(b)}|² + τ⁻¹ ∑ᵢ E|ρ^{(b)}_i|²)`; `estimator = (1/B) ∑_b (E|X^{(b)}_0 −
  ξ^{(b)}_0|² + E|e^{(b)}|²) + maxᵢ (1/B) ∑_b E|Cˣᵢ|² + maxᵢ (1/B) ∑_b E|Cʸᵢ|²`, expectations as
  `[0, ∞]`-valued integrals; `IsForwardSimulated` (constructor): `X^{(b)}_0 = ξ^{(b)}_0` and the
  forward step at the same-batch laws, pointwise. The loss and the estimator are those of
  §8.2.1, the batch average over the particles standing for the expectation.
  <!-- def-review: APosteriori.TrainBatch.loss f1f8942aed68ab2e5f2013ce06cc5524 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.TrainBatch.loss f1f8942aed68ab2e5f2013ce06cc5524 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.estimator 90c7da7cd6a80a0b5335617081dba260 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.TrainBatch.estimator 90c7da7cd6a80a0b5335617081dba260 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.IsForwardSimulated 7eac267cadc62ede0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.IsForwardSimulated 7eac267cadc62ede0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.TrainBatch.IsForwardSimulated.mk f3163b77307c7e100000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TrainBatch.IsForwardSimulated.mk f3163b77307c7e100000000000000000 by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin (N + 1)` is the initial node, so `initial`
  is `X⁽ᵇ⁾₀ = ξ⁽ᵇ⁾₀`, so `IsForwardSimulated.mk` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.TrainBatch.IsForwardSimulated.mk 5a9f872969009d920000000000000000 by=claude-author -->

## Paper B: the dissipation matrix of Remark D.3 (`APosteriori/PaperSpec/AppD.lean`)

* `fulllawDissipation β₁ β₂ ν(E) c_G λ_X λ_Y λ_Z λ_U`: the printed `4 × 4` matrix entry by entry,
  rows and columns ordered `(δX̄, δȲ, δZ̄, δŪ)`, `√c_G` the real square root.
  <!-- def-review: APosteriori.PaperSpec.fulllawDissipation f49a0a0ee8d31503b11ee67b5d04a5ca by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.PaperSpec.fulllawDissipation f49a0a0ee8d31503b11ee67b5d04a5ca by=claude-auditor -->

## Paper B: the infinite-activity mark space of §8.1.5 (`APosteriori/BenchmarkInfActivity.lean`, `APosteriori/CutoffCompletion.lean`)

* `nuInf Λ`: Lebesgue measure on `(0, 1]` with density `Λ / e²` (as `ENNReal.ofReal`), a measure on
  `ℝ` carried by `(0, 1]`: the paper's `ν(de) = Λ e⁻² de` on `E = (0, 1]`. For `Λ ≥ 0` the density
  is the printed one.
  <!-- def-review: APosteriori.nuInf be495e9c036cce7ad36de0d0a32c6f47 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.nuInf be495e9c036cce7ad36de0d0a32c6f47 by=claude-auditor -->
* `cosBasis j e`: `1` for `j = 0`, `√2 cos(jπe)` otherwise: the orthonormal cosine basis `φⱼ` of
  `L²([0, 1], de)` of §8.1.4.
  <!-- def-review: APosteriori.cosBasis d8a1e1d3a7fab713676e78c941d8a7db by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.cosBasis d8a1e1d3a7fab713676e78c941d8a7db by=claude-auditor -->
* `weightedFeature j e = e φⱼ(e)`: the weighted features `qⱼ` of §8.1.5.
  <!-- def-review: APosteriori.weightedFeature d8a1e1d3a7fab713e931fe0acb2b2211 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.weightedFeature d8a1e1d3a7fab713e931fe0acb2b2211 by=claude-auditor -->
* `markGram ν s J = (∫_s qⱼ qₖ dν)_{j,k<J}`: the Gram matrix of the first `J` features on the
  mark set `s`. At `s = (0, η]` it is the small-jump covariance `Σ(η)` of §8.1.5 ("the small-jump
  channel `(0, η]` contributes the closed-form covariance `Σ(η)` on `V_J`"), at `s = (η, ∞)` the
  large-jump Gram, at `s = ℝ` the Gram of the full measure.
  <!-- def-review: APosteriori.markGram 9027336d937ccd124a5b32a607aa86c1 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.markGram 9027336d937ccd124a5b32a607aa86c1 by=claude-auditor -->

## Paper B: the full-tuple-law variant of §8.1.2 (`APosteriori/BenchmarkFullTuple.lean`)

* `markIntegral ν u = ∫_E u dν` on `L²(ν; F)` for a finite `ν`, a continuous linear map.
  <!-- def-review: APosteriori.markIntegral 1c33f283069e517ef354a63a87746899 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.markIntegral 1c33f283069e517ef354a63a87746899 by=claude-auditor -->
* `matOneEquiv`: the identification of `ℝ^{1×1}` with `ℝ¹`, a `1 × 1` matrix sent to its entry.
  <!-- def-review: APosteriori.matOneEquiv fbea041112b62e3837eb401afa07a4f5 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.matOneEquiv fbea041112b62e3837eb401afa07a4f5 by=claude-auditor -->
  Read again at the standard instances on `Fin`: the identification of `Fin 1 × Fin 1` with `Fin 1`
  sends the only entry to the only coordinate, so `matOneEquiv` means what the entry above reads; the
  reading stands.
  <!-- def-review: APosteriori.matOneEquiv b2dca3f3b88d14b3c08017224fc88cdd by=claude-author -->
* `correctedFullTupleStat ν λ_X λ_Y λ_Z λ_U (x, y, z, u) = λ_X x + λ_Y y + λ_Z z + λ_U ∫_E u dν`: the
  printed linear statistic, so that `𝔪(μ) = correctedFullTupleStat (mean of μ)` is
  `λ_X 𝔼X + λ_Y 𝔼Y + λ_Z 𝔼Z + λ_U 𝔼∫_E U dν` along `μ = Law(Θ)`.
  <!-- def-review: APosteriori.correctedFullTupleStat c9cbdee4adef106ffbb5222a4be3b21c by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.correctedFullTupleStat c9cbdee4adef106ffbb5222a4be3b21c by=claude-auditor -->
  Read again at the standard instances on `Fin`: the norms of `ℝ¹` and `ℝ^{1×1}` sum over every
  coordinate, so `correctedFullTupleStat` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.correctedFullTupleStat d3e7acf94eaaf88163c608c3fa3d1c45 by=claude-author -->
* `correctedFullTupleCoeffs ν β₁ β₂ λ_X λ_Y λ_Z λ_U σ₀ h₀`: `b = 𝔪(μ) − β₁ y`, `σ = σ₀ − β₁ z`,
  `h = h₀ − β₁ u`, `f = β₂ x`, `g(x, ρ) = x`, the scalar system `n = m = d = 1`, `G = 1`, of
  §8.1.2 with every coefficient as printed; the statistic enters the drift only. The mark space is
  any finite measure space; the paper's single mark is `ν = δ` with `ν(E) = 1`, where
  `∫_E u dν = ν(E) u`. The word "corrected" in this name and in `correctedFullTupleStat` has no
  meaning in the paper: this is the printed §8.1.2 system.
  <!-- def-review: APosteriori.correctedFullTupleCoeffs dfc569d331a187f6ff347fb6d231e2a2 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.correctedFullTupleCoeffs dfc569d331a187f6ff347fb6d231e2a2 by=claude-auditor -->
  Read again at the standard instances on `Fin`: the norms of `ℝ¹` and `ℝ^{1×1}` sum over every
  coordinate, so `correctedFullTupleCoeffs` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.correctedFullTupleCoeffs 06241a8c6675b17a884f80267f2ff131 by=claude-author -->

Verdict: faithful.

## Paper B: the plug-in estimator of Proposition C.2 (`APosteriori/HVecPlugIn.lean`, `APosteriori/HVecPlugInBridge.lean`)

* `HVecTuple.evalAtB`, `evalAtS`, `evalAtF`: the coefficients `b`, `(σ_{a·}, h_a)`, `f` at the
  node `tᵢ = iT/N`, read along the node state `Θᵢ = (Xᵢ, Yᵢ, Zᵢ, Uᵢ)` at the law `ϱᵢ` in place
  of `Law Θᵢ`, coordinatewise; `evalAtG`: `g(X_N, ρ)` with `ρ` in place of `Law X_N`. At
  `ϱ = Law Θ`, `ρ = Law X_N` they are `evalB`, `evalS`, `evalF`, `evalG` (definitionally:
  `Θ.evalB C T = Θ.evalAtB C T Θ.lawFlow` holds by `rfl`, and likewise for the other three).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtB 5285b2e2872a826aff6ee342315ba49b by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtB 5285b2e2872a826aff6ee342315ba49b by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtS 166b20c712a3f90265ee11592a2b3c62 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtS 166b20c712a3f90265ee11592a2b3c62 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtF 5252c761f90c6a91af4750fafc810a92 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtF 5252c761f90c6a91af4750fafc810a92 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtG 6025bc6dd2413f88fd05f477801544fb by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalAtG 6025bc6dd2413f88fd05f477801544fb by=claude-auditor -->
* `HVecCand.resXAt`, `HVecCand.resYAt`: the cumulative residual paths of Definition 3.9 with the
  coefficients read at `ϱ`, `Cˣᵢ(ϱ) = X_{i+1} − X₀ − ∑_{j≤i} (b(t_j, Θ_j, ϱ_j) τ + I_j (σ, h)(t_j,
  Θ_j, ϱ_j))` and `Cʸᵢ(ϱ) = Y_{i+1} − Y₀ + ∑_{j≤i} (f(t_j, Θ_j, ϱ_j) τ − I_j (Z_j, U_j)) −
  M_{i+1}`; the same expressions as `resX`, `resY` with `evalAt*` for `eval*`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resXAt 2e88b04073157b920f9e132611d58174 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resXAt 2e88b04073157b920f9e132611d58174 by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin (N + 1)` is the initial node and the
  cumulative sum runs over the nodes `j ≤ i`, so `resXAt` means what the entry above reads; the
  reading stands.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resXAt f33f370d28f17442026cb5e086218849 by=claude-author -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resYAt 9293c777a9e1777f0364f712742c8dac by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resYAt 9293c777a9e1777f0364f712742c8dac by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin (N + 1)` is the initial node and the
  cumulative sum runs over the nodes `j ≤ i`, so `resYAt` means what the entry above reads; the
  reading stands.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resYAt 968a215001062602e91339b3a09bd556 by=claude-author -->
* `HVecCand.EpiPlug C T ξ₀ ϱ ρ = E|X₀ − ξ₀|² + E|Y_N − g(X_N, ρ)|² + maxᵢ E|Cˣᵢ(ϱ)|²
  + maxᵢ E|Cʸᵢ(ϱ)|²`: the estimator of Definition 3.9 with the law flow replaced as printed; at the
  candidate's laws it is `Epi` (`EpiPlug_lawFlow`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.EpiPlug 72038e2812ddbcd394a0831bae9076a1 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.EpiPlug 72038e2812ddbcd394a0831bae9076a1 by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin (N + 1)` is the initial node (the initial
  term `E|X₀ − ξ₀|²`) and the sums and maxima over `Fin k` range over every coordinate and node, so
  `EpiPlug` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.EpiPlug bc771bf150222c6d03d370f8249cef71 by=claude-author -->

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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.Spec.Convention31 87d0979b1fd4e9510000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.Spec.Convention31.mk ee8644dc6f0848af0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.Spec.Convention31.mk ee8644dc6f0848af0000000000000000 by=claude-auditor -->

Verdict: faithful, with the reading of the node constants recorded above.

## Paper B: the perturbed scheme of Proposition 3.5 (`CoupledFBSDEJ/HGridPertHalves.lean`, `CoupledFBSDEJ/HGridVectorStabilityPert.lean`)

* `HFwdPert D`, with constructor and fields `χ`, `γ`: the forward defects of one forward
  coordinate, a real drift defect `χᵢ` and an `H`-valued integrand defect `γᵢ`, square
  integrable and `ℱ_{tᵢ}`-measurable. For the coordinate `a` at a Lévy driver `γᵢ` is the pair
  (row `a` of the paper's `γᵢ`, coordinate `a` of `ηᵢ`), so `∑ₐ E‖γ_{a,i}‖² = E|γᵢ|²_F + E‖ηᵢ‖²`.
  `HFwdPert.γv i`: `γᵢ` as an element of `L²(Ω, ℱ_{tᵢ}; H)`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert c888562a397aee0c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert c888562a397aee0c0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.mk f4f1162b941e29520000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.mk f4f1162b941e29520000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.χ e832532f4a18614649d06d0fffd812ac by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.χ e832532f4a18614649d06d0fffd812ac by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.γ 09e3adae16f84d86bf193a5e86d0be75 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.γ 09e3adae16f84d86bf193a5e86d0be75 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.γv f908524404a96b94c2e3650b3cefd64b by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.γv f908524404a96b94c2e3650b3cefd64b by=claude-auditor -->
* `HBwdPert D`, with constructor and fields `φ`, `ζ`: the backward defects of one backward
  coordinate, a real driver defect `φᵢ`, square integrable and `ℱ_{tᵢ}`-measurable, and a real
  terminal defect `ζ`, square integrable and measurable at the last node, `ℱ_T`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert fe50821f42db3fce0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert fe50821f42db3fce0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.mk d9d04b88af2ef6e00000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.mk d9d04b88af2ef6e00000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.φ ad5ff9df284ed0aac1cb87b8df3dd256 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.φ ad5ff9df284ed0aac1cb87b8df3dd256 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.ζ 7c14415b270d9e19697a9a7562f17a90 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.ζ 7c14415b270d9e19697a9a7562f17a90 by=claude-auditor -->
* `HVecPert D n m`, with constructor and fields `fwd`, `bwd`: forward defects for each of the
  `n` forward coordinates and backward defects for each of the `m` backward coordinates, the
  paper's data `(χ, γ, η, φ, ζ)` coordinatewise. (Its inductive hash is that of `HVecTuple`, a
  structure of the same shape; the field types are in the hashes of `fwd`, `bwd`.)
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert 02853f9d3b6e75680000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert 02853f9d3b6e75680000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.mk 5aa39724ad51f12c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.mk 5aa39724ad51f12c0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.fwd 44075707cb358c65fe90da7e2cceca16 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.fwd 44075707cb358c65fe90da7e2cceca16 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.bwd e607267b7e21aaf58808cf38d4c63bbb by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.bwd e607267b7e21aaf58808cf38d4c63bbb by=claude-auditor -->
* `HForwardData.IsPerturbed F P`: almost surely at every step,
  `X_{i+1} = Xᵢ + τ (bᵢ + χᵢ) + Iᵢ(sᵢ + γᵢ)`, with `Iᵢ` the increment of the step (`incrFun`,
  reviewed with the drivers). At a Lévy driver, with `sᵢ = (σ_{a·}, h_a)ᵢ`, the increment is
  `(σᵢ + γᵢ) ΔWᵢ + ∫ (hᵢ + ηᵢ) dÑᵢ` by linearity, so this is (3.3) for the coordinate.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.IsPerturbed 9a73af708ff2b486ebeece690e77e504 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HForwardData.IsPerturbed 9a73af708ff2b486ebeece690e77e504 by=claude-auditor -->
* `HBackwardData.IsPerturbed B Q`, with constructor: almost surely at every step,
  `Y_{i+1} = Yᵢ − τ (fᵢ − φᵢ) + Iᵢ(Zᵢ) + (M_{i+1} − Mᵢ)`, and `Y_N = g + ζ` almost surely: (3.4)
  for the coordinate, `ΔY'ᵢ = −f'ᵢ τ + Z'ᵢ ΔWᵢ + ∫ U'ᵢ dÑᵢ + ΔM'ᵢ + φᵢ τ`,
  `Y'_N = g(X'_N, Law X'_N) + ζ`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsPerturbed 6ba418cd15ebcd550000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsPerturbed 6ba418cd15ebcd550000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsPerturbed.mk d130a21aa69443910000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.IsPerturbed.mk d130a21aa69443910000000000000000 by=claude-auditor -->
* `HVecTuple.IsPerturbedScheme Θ' pert`, with constructor: every forward coordinate satisfies
  `HForwardData.IsPerturbed` with its forward defects and every backward coordinate
  `HBackwardData.IsPerturbed` with its backward defects. With `Θ'.Follows C T` (the coefficient
  values `bᵢ, sᵢ, fᵢ, g` are those of `C` along `Θ'` at its own laws) this is (3.3)–(3.4), and
  `Θ'` is in `𝒮_π` as an `HVecTuple`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme 27273a8711f3bddb0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme 27273a8711f3bddb0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme.mk 224871f97a0404570000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme.mk 224871f97a0404570000000000000000 by=claude-auditor -->

## Paper B: propositions of the well-posedness paper used as statements of Paper B

* `MVFBSDEJ.PaperSpec.eq_coupling`, `MVFBSDEJ.PaperSpec.eq_couplingT`: the coupling bounds (2.8), (2.9).
  <!-- def-review: MVFBSDEJ.PaperSpec.eq_coupling ed839d34f480cba1bace4ab391e97c18 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.PaperSpec.eq_coupling ed839d34f480cba1bace4ab391e97c18 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.PaperSpec.eq_couplingT ed839d34f480cba14bc932fc31ff5e46 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.PaperSpec.eq_couplingT ed839d34f480cba14bc932fc31ff5e46 by=claude-auditor -->
* `MVFBSDEJ.PaperSpec.sec2_separable`, `MVFBSDEJ.PaperSpec.sec2_prp`: separability of `L²(ν; ℝʲ)` for `ν`
  σ-finite on a countably generated space, and the predictable representation on the initially
  enlarged filtration: for `d ≥ 1` and `T > 0`, every real martingale of `enlJoint 𝒢₀ D h𝒢₀` with
  `M_t ∈ L²` for every `t` has a representing pair `(Z, U)` on `[0, T]` (`RepresentsMart`), and any
  two representing pairs have differences of zero energy (`Z = Z'` `dt ⊗ dP`-a.e., `U = U'`
  `dt ⊗ dP ⊗ ν`-a.e.). The second clause is the uniqueness part of the representation property
  that §2.1 invokes.
  <!-- def-review: MVFBSDEJ.PaperSpec.sec2_separable ed839d34f480cba1673cfd9d331f5aa6 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.PaperSpec.sec2_separable ed839d34f480cba1673cfd9d331f5aa6 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.PaperSpec.sec2_prp ed839d34f480cba188dfff65b0dcd4e4 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.PaperSpec.sec2_prp ed839d34f480cba188dfff65b0dcd4e4 by=claude-auditor -->
* `MVFBSDEJ.PaperSpec.rem_beta1_dich`: the `β₁` dichotomy of Remark 2.10 for `ν ≠ 0`.
  <!-- retired def-review: MVFBSDEJ.PaperSpec.rem_beta1_dich ed839d34f480cba15923d378afdb7162 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- retired def-review: MVFBSDEJ.PaperSpec.rem_beta1_dich ed839d34f480cba15923d378afdb7162 by=claude-auditor -->

Verdict: faithful (the propositions themselves are reviewed in `A.md`).

## Paper B: the sine-terminal benchmark, the linear generator, the inventory model without its adjoint term, and the state space of the continuation

* `Aposteriori.sineCoeffs ν β₂ a ε k σ₀ h₀`: the sine-terminal benchmark of §8.1.3 on
  `n = m = d = 1`: `b = 0`, `σ = σ₀`, `h = h₀`, `f(θ) = β₂ x`, `g(x, ρ) = a x + ε sin(k x)`, none
  depending on the law. This is the printed system (body.tex:1323–1326):
  `X_{i+1} = X_i + σ₀ΔW_i + h₀ΔÑ_i`, `f(x) = β₂x`, `g(x) = ax + ε sin(kx)`.
  <!-- def-review: APosteriori.sineCoeffs 947d118c47ac6a4a4a413d319fa7026d by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.sineCoeffs 947d118c47ac6a4a4a413d319fa7026d by=claude-auditor -->
  Read again at the standard instances on `Fin`: the norms of `ℝ¹` and `ℝ^{1×1}` sum over every
  coordinate, so `sineCoeffs` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.sineCoeffs 3e836cd50ccbfe3377c363b6d941bfc8 by=claude-author -->
* `Aposteriori.linearGenerator G β₁ β₂`: the linear monotone generator of Appendix A.3,
  `(−β₁GᵀY, −β₁GᵀZ, −β₁GᵀU, β₂GX, GX)` (appendices.tex:389–390), which is also the replacement
  of Remark 3.2 (body.tex:381–385); `Gᵀ` acts on each channel as the adjoint of the coupling
  operator `GX G`, `GZ G`, `GU G ν`, and no coefficient depends on time or the law.
  <!-- def-review: APosteriori.linearGenerator ec4f21e18788fd95171628b98eafcf59 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.linearGenerator ec4f21e18788fd95171628b98eafcf59 by=claude-auditor -->
* `Aposteriori.inventoryCoeffsNoAdjoint ν κ ā R Q Q̄ Q_T Q̄_T σ₀ h₀`: the coefficients of
  `inventoryCoeffs` (reviewed with §8.2.4) with the driver `f = −κy + Q(x − m_X) + Q̄ m_X`, that
  is, without the mean-field adjoint term `−ā m_Y`; the variant appendices.tex:1102–1104 refers to
  ("without it").
  <!-- def-review: APosteriori.inventoryCoeffsNoAdjoint 7a75e8b453f437b1741ab4d0e1abad1b by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.inventoryCoeffsNoAdjoint 7a75e8b453f437b1741ab4d0e1abad1b by=claude-auditor -->
* `CoupledFBSDEJ.HVecStateSpace D n m`: the states of the continuation of Appendix A.3: the
  forward and backward values at every node in `L²(ℱₖ)` (sup over the nodes of the `L²` product
  over the coordinates) and the integrands at every step scaled by `√τ` in `L²(ℱᵢ; H)` (`L²`
  product over the steps and the coordinates), the three channels combined in `L²`. It is the
  `(X, Y, Z, U)` part of `𝒮_π`, without the martingale channel `M`, and its squared norm
  `maxₖ E|Xₖ|² + maxₖ E|Yₖ|² + ∑ᵢ τ ∑_c E‖Z_{c,i}‖²` is equal, not merely equivalent, to the
  printed `‖·‖²_{𝒮_π}` (appendices.tex:382–386) without its `M` term, `∑_c E‖Z_{c,i}‖²` being
  `E|Zᵢ|²_F + E‖Uᵢ‖²_{L²(ν)}` at the Lévy drivers.
  <!-- retired def-review: APosteriori.CoupledFBSDEJ.HVecStateSpace 60d246051987b42c76e86557e4da8e9a by=claude-author -->

Verdict: faithful.

## Paper B: the state marginal of §2.3 and the dissipation floor of Remark D.2 (`APosteriori/StateLaw.lean`, `APosteriori/Spec/RemD4Printed.lean`)

* `APosteriori.projXH`: the projection `θ = (x, y, z, u) ↦ x` of the tuple space onto its forward
  channel, as a continuous linear map.
  <!-- def-review: APosteriori.projXH 26fc55b03045a0a8b1ed527d4b2ae091 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.projXH 26fc55b03045a0a8b1ed527d4b2ae091 by=claude-auditor -->
* `Aposteriori.margX μ`: the image law `μ ∘ projXH⁻¹` of a law of finite second moment on the
  tuple space, as a law of finite second moment on `ℝⁿ`; the `X`-marginal `Law(X_s)` of the
  state-law case (body.tex:189–191).
  <!-- def-review: APosteriori.margX 83ce71baff005c430018df702ecbc867 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.margX 83ce71baff005c430018df702ecbc867 by=claude-auditor -->
* `Aposteriori.Spec.lambdaMin2 p q r = ((p + r) − √((p − r)² + 4q²))/2`: the smaller eigenvalue of
  the symmetric matrix `[[p, q], [q, r]]` (the smaller root of `μ² − (p + r)μ + pr − q²`).
  <!-- def-review: APosteriori.Spec.lambdaMin2 b36ac5132ab71a9c5696e031cd885c28 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.Spec.lambdaMin2 b36ac5132ab71a9c5696e031cd885c28 by=claude-auditor -->
* `Aposteriori.Spec.benchLambdaMin G ā c̄ β₁ β₂ = lambdaMin2 (β₂ + c̄) (−ā√c_G/2) β₁` with
  `c_G = s_min(G)⁻²`: the least eigenvalue of the dissipation matrix
  `[[β₂ + c̄, −ā√c_G/2], [−ā√c_G/2, β₁]]` of Remark D.2 (appendices.tex:1120–1123).
  <!-- def-review: APosteriori.Spec.benchLambdaMin 5b98393aa2daa99bf3d36184338579dd by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.Spec.benchLambdaMin 5b98393aa2daa99bf3d36184338579dd by=claude-auditor -->

## Paper B: the cell average of Definition 6.2 and the counterexample of Remark 3.2 (`APosteriori/CellAverage.lean`, `APosteriori/Spec/Rem32YAbsY.lean`)

* `Aposteriori.cellAvg ℱ P V a b = (b − a)⁻¹ • E[∫_{[a, b]} V_s ds | ℱ_a]`: the conditional
  time-average of the process `V` over the cell `[a, b]`, the `Z̃ᵢ, Ũᵢ` of Definition 6.2
  (body.tex:844–847) at `a = tᵢ`, `b = tᵢ₊₁`, `τ = b − a`.
  <!-- def-review: APosteriori.cellAvg c7d6411829cd852b128e503c0c1a608b by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.cellAvg c7d6411829cd852b128e503c0c1a608b by=claude-auditor -->
* `Aposteriori.Spec.yAbsYPerturbAt T`: the coefficient perturbation with drift
  `1_{t = T/2} y|y|` and all other components zero, on `n = m = 1`.
  <!-- def-review: APosteriori.Spec.yAbsYPerturbAt 6ff6baf030b0e257f5bf3ec407d2478d by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.Spec.yAbsYPerturbAt 6ff6baf030b0e257f5bf3ec407d2478d by=claude-auditor -->
* `Aposteriori.Spec.benchYAbsYCoeffs T ā c̄ Ḡ β₁ β₂ σ₀ h₀`: the linear benchmark at `G = 1` with
  that perturbation added (`Coeffs.perturb`): the drift is `b(t, θ, μ) + 1_{t = T/2} y|y|`, the
  replacement of Remark 3.2 (body.tex:398–399).
  <!-- def-review: APosteriori.Spec.benchYAbsYCoeffs f53bd74cbaa9f10ecf36b34bdd3e99e0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.Spec.benchYAbsYCoeffs f53bd74cbaa9f10ecf36b34bdd3e99e0 by=claude-auditor -->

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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.IsAdmissibleIncr 58d7444b5c5e20bf0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.IsAdmissibleIncr.mk cd4f015cc578df240000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.IsAdmissibleIncr.mk cd4f015cc578df240000000000000000 by=claude-auditor -->
* `Aposteriori.IsKWDecomp D h𝒢₀ hind₀ hτ i R Z U ΔM`, with constructor: `Z ∈ L²(ℱ_{tᵢ}; ℝᵈ)`,
  `U ∈ L²(ℱ_{tᵢ}; L²(ν))`, `ΔM ∈ L²(ℱ_{t_{i+1}})` admissible, and
  `R = ∑ⱼ Zⱼ ΔWᵢʲ + ∫ U ΔÑᵢ + ΔM` almost surely: the decomposition of Lemma 3.4
  (body.tex:466–473) for one coordinate.
  <!-- def-review: APosteriori.IsKWDecomp 86241fb8a107ba010000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.IsKWDecomp 86241fb8a107ba010000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.IsKWDecomp.mk eb47d1f86e5b3b340000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.IsKWDecomp.mk eb47d1f86e5b3b340000000000000000 by=claude-auditor -->
* `LevyStochCalc.Brownian.Ito.energyMeasure P T = P ⊗ (Lebesgue on [0, T])` on `Ω × ℝ`, and
  `LevyStochCalc.Poisson.Compensated.markedEnergyMeasure P ν T = P ⊗ ((Lebesgue on [0, T]) ⊗ ν)`
  on `Ω × ℝ × E`: the measures `dP ⊗ dt` and `dP ⊗ dt ⊗ ν` of the `L²` classes of the integrands
  (body.tex:157–158).
  <!-- def-review: LevyStochCalc.Brownian.Ito.energyMeasure 8bb90a671c0f63eba6329d346b422bc3 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: LevyStochCalc.Brownian.Ito.energyMeasure 8bb90a671c0f63eba6329d346b422bc3 by=claude-auditor -->
  <!-- def-review: LevyStochCalc.Poisson.Compensated.markedEnergyMeasure 6a70d753259c930a27f458a6e2a44d87 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: LevyStochCalc.Poisson.Compensated.markedEnergyMeasure 6a70d753259c930a27f458a6e2a44d87 by=claude-auditor -->

Verdict: faithful with representation choices (`IsAdmissibleIncr` without its domain, which its
uses add).

## Paper B: the coefficient time modulus of Assumption 6.4 (`APosteriori/TimeModulus.lean`, `APosteriori/TimeModulusExamples.lean`)

* `Aposteriori.growthWeight θ μ = 1 + |θ|_H + W₂(μ, δ₀)`: the growth weight of the time modulus,
  with `|θ|_H` the Hilbert norm of the tuple space.
  <!-- def-review: APosteriori.growthWeight b04dcef776d4c25ba6b956978f79f8bb by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.growthWeight b04dcef776d4c25ba6b956978f79f8bb by=claude-auditor -->
* `Aposteriori.coeffModulus T ψ τ`: the supremum over `s, t ∈ [0, T]` with `|t − s| ≤ τ`, `θ` and
  `μ` of `‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ / growthWeight θ μ`, in `[0, ∞]`.
  <!-- def-review: APosteriori.coeffModulus 83842cf2a1f2a0a66fb4b51b50dabc6a by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.coeffModulus 83842cf2a1f2a0a66fb4b51b50dabc6a by=claude-auditor -->
* `Aposteriori.timeModulus T C τ`: the maximum of `coeffModulus` over `b, σ, h, f`, each in its own
  norm: the time modulus `ω(τ)` of the coefficients, with the times restricted to `[0, T]`.
  <!-- def-review: APosteriori.timeModulus fa573250bc01eba8de289b13f8d7408f by=claude-author source=B:ass:reg@cba300fb2967f973827f1d4faa8eb123ee81c40dbd8c3c9c28c1f976d78ede3f -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.timeModulus fa573250bc01eba8de289b13f8d7408f by=claude-auditor source=B:ass:reg@cba300fb2967f973827f1d4faa8eb123ee81c40dbd8c3c9c28c1f976d78ede3f -->
* `Aposteriori.CoeffTimeRegular T C`: `ω(τ) → 0` as `τ → 0⁺`; Assumption 6.4.
  <!-- def-review: APosteriori.CoeffTimeRegular df2048a86e88b77049f462a01ba2c7c8 by=claude-author source=B:ass:reg@cba300fb2967f973827f1d4faa8eb123ee81c40dbd8c3c9c28c1f976d78ede3f -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoeffTimeRegular df2048a86e88b77049f462a01ba2c7c8 by=claude-auditor source=B:ass:reg@cba300fb2967f973827f1d4faa8eb123ee81c40dbd8c3c9c28c1f976d78ede3f -->
* `Aposteriori.TimeIndependent T C`: `ψ(t, θ, μ) = ψ(s, θ, μ)` for `s, t ∈ [0, T]` and
  `ψ ∈ {b, σ, h, f}`; "time-independent" of Remark 6.5.
  <!-- def-review: APosteriori.TimeIndependent 8772cec9ea52261a9ef0fa586a483f24 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TimeIndependent 8772cec9ea52261a9ef0fa586a483f24 by=claude-auditor -->
* `Aposteriori.GrowthHolder T a K ψ`: `‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ ≤ K |t − s|^a growthWeight θ μ`
  for `s, t ∈ [0, T]` and all `θ, μ`; growth-weighted `a`-Hölder continuity of Remark 6.5
  (body.tex:891–894).
  <!-- def-review: APosteriori.GrowthHolder 9b0b25ee0adb564b12e77cb283197794 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.GrowthHolder 9b0b25ee0adb564b12e77cb283197794 by=claude-auditor -->

## Paper B: Assumption C.1 and the law discrepancy of Appendix C (`APosteriori/OffDiagonalLaw.lean`, `APosteriori/Spec/AssumptionC1.lean`, `APosteriori/HVecPlugIn.lean`, `APosteriori/HVecPlugInBridge.lean`)

* `Aposteriori.OffDiagonalLawLipschitz C T L_μ`, with constructor `.mk`: for `t ∈ [0, T]`, `θ ∈ H`
  and `μ, ϱ ∈ P₂(H)`, `‖ψ(t, θ, μ) − ψ(t, θ, ϱ)‖ ≤ L_μ W₂(μ, ϱ)` for `ψ ∈ {b, σ, h, f}`, each in
  the norm of its value space (`|·|`, the Frobenius norm, `‖·‖_{L²(ν)}`, `|·|`, the coefficient
  norms of Assumption 2.3), with `W₂` the Hilbert-norm Wasserstein distance on `P₂(H)`; the
  interior display of Assumption C.1 (appendices.tex:852–861).
  <!-- def-review: APosteriori.OffDiagonalLawLipschitz 3dd0dd56abbb44ce0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.OffDiagonalLawLipschitz 3dd0dd56abbb44ce0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.OffDiagonalLawLipschitz.mk 2b7bc329b2482c500000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.OffDiagonalLawLipschitz.mk 2b7bc329b2482c500000000000000000 by=claude-auditor -->
* `Aposteriori.TerminalOffDiagonalLawLipschitz g L_μ`: `|g(x, ρ) − g(x, ρ')| ≤ L_μ W₂(ρ, ρ')` for
  `x ∈ ℝⁿ` and `ρ, ρ' ∈ P₂(ℝⁿ)`, with the Euclidean `W₂`; "the analogous bound for `g`" of
  Assumption C.1.
  <!-- def-review: APosteriori.TerminalOffDiagonalLawLipschitz e412c68a4f6689541b804f78f914578d by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.TerminalOffDiagonalLawLipschitz e412c68a4f6689541b804f78f914578d by=claude-auditor -->
* `Aposteriori.Spec.AssumptionC1 T L_μ C`, with constructor `.mk`: the conjunction of the two
  bounds above with one constant `L_μ`; Assumption C.1. The manuscript's "`L_μ < ∞`" is the
  existence of such a real.
  <!-- def-review: APosteriori.Spec.AssumptionC1 484b81c8f73a64320000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.Spec.AssumptionC1 484b81c8f73a64320000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.Spec.AssumptionC1.mk 5563bba1d902a74c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.Spec.AssumptionC1.mk 5563bba1d902a74c0000000000000000 by=claude-auditor -->
* `CoupledFBSDEJ.HVecTuple.lawFlow Θ i = Law(Θᵢ) ∈ P₂(H)`, `i < N`, the law of the node state
  `(Xᵢ, Yᵢ, Zᵢ, Uᵢ)`: the interior-tuple law `μᵢ` of Proposition C.2, defined only for `i < N`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.lawFlow a07c5c09cf0bbf9f6006bad47ebd2bd6 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.lawFlow a07c5c09cf0bbf9f6006bad47ebd2bd6 by=claude-auditor -->
* `CoupledFBSDEJ.HVecTuple.lawTerm Θ = Law(X_N) ∈ P₂(ℝⁿ)`: the terminal law argument of `g`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.lawTerm f943b72568d3eae9a8615880e929ff8d by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.lawTerm f943b72568d3eae9a8615880e929ff8d by=claude-auditor -->
* `CoupledFBSDEJ.HVecCand.lawGap Θ ϱ ρ = max(maxᵢ<N W₂(μᵢ, ϱᵢ), W₂(Law X_N, ρ))` for `N ≥ 1`: the
  law discrepancy `𝒲(ϱ)` of Proposition C.2 (appendices.tex:874–877), with `ρ` the terminal law
  `ϱ_N` of the flow.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.lawGap ad1d1f67244a88fd3261dc1f3dec460d by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.inventoryLip c579c5bd5ca0bcd297cc2d72bcfdac1c by=claude-auditor -->
* `Aposteriori.inventoryLipT Q_T Q̄_T = |Q_T| + |Q̄_T − Q_T|`: the terminal Lipschitz constant of
  `g(x, ρ) = Q_T (x − m_ρ) + Q̄_T m_ρ`.
  <!-- def-review: APosteriori.inventoryLipT 879ebe19d78cd27cc9af9099b5c898ea by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.inventoryLipT 879ebe19d78cd27cc9af9099b5c898ea by=claude-auditor -->

Verdict: faithful (constants the paper does not print, supplied and described exactly).

## Paper B: the solution class `𝒮` and the null-set representative of Remark 3.2 (`MVFBSDEJ/WellPosedness/System/PaperWeakSolution.lean`, `APosteriori/Preamble.lean`, `APosteriori/PaperSpec/Setting.lean`, `APosteriori/LinearGenerator.lean`, `APosteriori/RedefineInvariant.lean`, `APosteriori/Channels.lean`)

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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperAdmissible 920b75f0f6cfc8ef0000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperAdmissible.mk 6b18602787c207dd0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperAdmissible.mk 6b18602787c207dd0000000000000000 by=claude-auditor -->
* `WellPosedness.System.PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ`, with constructor `.mk`:
  the tuple lies in `ℍ²_weak` (`PaperWeakTuple`: `X, Y` adapted with right-continuous paths and
  a.s. left limits and finite energy, `Z, U` predictable with finite energy and vanishing off
  `[0, T]`), meets `PaperAdmissible`, and both identities of the MV-FBSDEJ,
  `X_t = ξ₀ + ∫₀ᵗ b ds + ∫₀ᵗ σ dW + ∫₀ᵗ∫ h Ñ` and `Y_t = g(X_T, Law X_T) + ∫ₜᵀ f ds − ∫ₜᵀ Z dW −
  ∫ₜᵀ∫ U Ñ`, hold for every `t ∈ [0, T]` on one set of full measure, with a càdlàg version of the
  Brownian integral. The jump integral uses `h` at `Θ⁻_s` and `μ⁻_s` through `γ`.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolution 327523dba68d2a760000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolution 327523dba68d2a760000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolution.mk 24333c64b05c34290000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.PaperWeakSolution.mk 24333c64b05c34290000000000000000 by=claude-auditor -->
* `Aposteriori.stateVec X t ω = (X_{i,t}(ω))ᵢ ∈ ℝⁿ`: the state vector of coordinate processes.
  <!-- def-review: APosteriori.stateVec 0efd54d2363a02ffc93a28a56346c14c by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.stateVec 0efd54d2363a02ffc93a28a56346c14c by=claude-auditor -->
* `APosteriori.SolutionS`, with constructor `.mk`: `PaperWeakSolution` together with
  `sup_{t ≤ T} E|X_t|² < ∞` and `sup_{t ≤ T} E|Y_t|² < ∞`: a solution in the class
  `𝒮 = S²_c(ℝⁿ) × S²_c(ℝᵐ) × H²_W × H²_N` of body.tex:193–204, whose `S²_c` is càdlàg adapted with
  `sup_t E|V_t|² < ∞`. Paths are right-continuous everywhere with left limits almost surely, which
  identifies processes up to indistinguishability as the manuscript's càdlàg does. It also carries
  the conditions of `PaperAdmissible`, beyond `𝒮`: measurability and finite energy of the
  coefficient processes along the tuple, and a representative `γ` of the jump coefficient, only
  marked progressively measurable. Under the standing assumptions every tuple of `𝒮` has such a
  `γ` (`exists_paperAdmissible_of_coeffBorelW2`), so `SolutionS` for some `γ` is the paper's
  square-integrable solution.
  <!-- retired def-review: APosteriori.SolutionS 327523dba68d2a760000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- retired def-review: APosteriori.SolutionS 327523dba68d2a760000000000000000 by=claude-auditor -->
  <!-- retired def-review: APosteriori.SolutionS.mk 9474765a4463f5150000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- retired def-review: APosteriori.SolutionS.mk 9474765a4463f5150000000000000000 by=claude-auditor -->
* `Aposteriori.SolutionSEnl D h𝒢₀ hind₀`: `SolutionS` over `enlJoint 𝒢₀ D h𝒢₀`, the usual
  augmentation of the filtration of `W, N` enlarged at time `0` by an independent `𝒢₀`: the
  standing basis of body.tex:131–143, with the conditions of `SolutionS` beyond `𝒮` as there.
  <!-- def-review: APosteriori.SolutionSEnl fee486406b67239e72ff65534864243f by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.SolutionSEnl fee486406b67239e72ff65534864243f by=claude-auditor -->
* `PaperSpec.B.ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U`: some representative `γ` makes the
  tuple a `SolutionSEnl` with initial datum `ξ₀`: a square-integrable solution of the MV-FBSDEJ
  on the standing basis. The existential absorbs the representative; the conditions of
  `PaperAdmissible` beyond `𝒮` hold for some `γ` along every tuple of `𝒮` under the joint Borel
  measurability of §2.3 and Assumptions 2.2–2.3, which the statements using it assume, so there it
  is the paper's notion.
  <!-- def-review: APosteriori.PaperSpec.ContinuousSolution 3220c6ff72b9eb824e24c66c984ccbe2 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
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
  <!-- def-review: APosteriori.PaperSpec.DiscreteSolution 552e6c9181ab42c6291591fb12e21909 by=claude-author source=B:eq:dbwd@521e95e9ba9ec341d3fb81e36c13554140892641bf96d079c9405c6c20bd7995 source=B:eq:dfwd@521e95e9ba9ec341d3fb81e36c13554140892641bf96d079c9405c6c20bd7995 -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.DiscreteSolution 552e6c9181ab42c6291591fb12e21909 by=claude-auditor source=B:eq:dbwd@521e95e9ba9ec341d3fb81e36c13554140892641bf96d079c9405c6c20bd7995 source=B:eq:dfwd@521e95e9ba9ec341d3fb81e36c13554140892641bf96d079c9405c6c20bd7995 -->
* `PaperSpec.B.inventoryCost P T R Q Q̄ Q_T Q̄_T X u`: the objective of §8.2.4,
  `∫₀ᵀ 𝔼[Q (Xₜ − mₜ)² + Q̄ mₜ² + R uₜ²] dt + 𝔼[Q_T (X_T − m_T)² + Q̄_T m_T²]`, `mₜ = 𝔼 Xₜ`, with
  Bochner integrals: the printed `J(u)` (body.tex:1676–1677), the expectation and the time
  integral exchanged, which Fubini allows for the integrable integrands the propositions use.
  <!-- def-review: APosteriori.PaperSpec.inventoryCost 62ee1de0a01634fd2f6452798f12a9f2 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.inventoryCost 62ee1de0a01634fd2f6452798f12a9f2 by=claude-auditor -->
* `Aposteriori.redefineOn C S G β₁ β₂`: the interior coefficients of the linear generator
  `(−β₁Gᵀy, −β₁Gᵀz, −β₁Gᵀu, β₂Gx)` at `t ∈ S` and those of `C` at `t ∉ S`, with the terminal
  function of `C`: the nodewise representative of Remark 3.2 (body.tex:381–386).
  <!-- def-review: APosteriori.redefineOn 72b5cf9137f29719c6224de697e2a878 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.redefineOn 72b5cf9137f29719c6224de697e2a878 by=claude-auditor -->
* `Aposteriori.AgreeOff S C C'`, with constructor `.mk`: `b, σ, h, f` of `C` and `C'` agree at
  every `t ∉ S`, tuple and law, and the terminal functions agree.
  <!-- def-review: APosteriori.AgreeOff b1f7f10c6bd755470000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.AgreeOff b1f7f10c6bd755470000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.AgreeOff.mk f1c8719a48a6159e0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.AgreeOff.mk f1c8719a48a6159e0000000000000000 by=claude-auditor -->

Verdict: faithful with representation choices (the conditions of `PaperAdmissible` beyond `𝒮`,
implied under the standing assumptions).

## Paper B: the path-regularity modulus of Definition 6.2 (`APosteriori/Reg.lean`, `APosteriori/Sampling.lean`, `APosteriori/Channels.lean`)

* `Aposteriori.zMat Z ω s = (Z_{k,s}(ω)_j)_{k,j} ∈ ℝ^{m×d}`, with the Frobenius norm.
  <!-- def-review: APosteriori.zMat 99d0b85bedb5d9539874e43f091a6c78 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.zMat 99d0b85bedb5d9539874e43f091a6c78 by=claude-auditor -->
* `Aposteriori.uFib ν U ω s ∈ L²(ν; ℝᵐ)`: the class of `e ↦ (U_{k,s}(ω, e))_k`, and `0` when it is
  not square integrable (which, for `U ∈ H²_N`, happens only on a `dt ⊗ dP`-null set).
  <!-- def-review: APosteriori.uFib 88ff24e87dd13b32b47f2b6cae458094 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.uFib 88ff24e87dd13b32b47f2b6cae458094 by=claude-auditor -->
* `Aposteriori.zCell ℱ P T N Z i = Ž_i = τ⁻¹ E[∫_{t_i}^{t_{i+1}} Z_s ds | ℱ_{t_i}]` and
  `Aposteriori.uCell ℱ P ν T N U i = Ǔ_i`, the same for `U` in `L²(ν; ℝᵐ)`: the conditional cell
  averages of Definition 6.2 (body.tex:840–848) on the uniform grid `t_i = iT/N`.
  <!-- def-review: APosteriori.zCell 0810fd30db6c30df9b5e5b2e65936fa4 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.zCell 0810fd30db6c30df9b5e5b2e65936fa4 by=claude-auditor -->
  <!-- def-review: APosteriori.uCell fd1e9993689f0a666d54a7162389d391 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.uCell fd1e9993689f0a666d54a7162389d391 by=claude-auditor -->
* `Aposteriori.regState P T N X Y = max_{i<N} sup_{t ∈ [t_i, t_{i+1}]} (E|X_t − X_{t_i}|² +
  E|Y_t − Y_{t_i}|²)` and `Aposteriori.regIntegrand ℱ P ν T N Z U = ∑_{i<N} E ∫_{t_i}^{t_{i+1}}
  (|Z_s − Ž_i|²_F + ‖U_s − Ǔ_i‖²_{L²(ν)}) ds`, in `[0, ∞]`: the state and integrand parts of
  the path-regularity modulus.
  <!-- def-review: APosteriori.regState 9b90b4f0f77c14f0d52dac57611f50ba by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.regState 9b90b4f0f77c14f0d52dac57611f50ba by=claude-auditor -->
  <!-- def-review: APosteriori.regIntegrand d14fe1f2041dbce81fa5c63ce4ca82cf by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.regIntegrand d14fe1f2041dbce81fa5c63ce4ca82cf by=claude-auditor -->
* `Aposteriori.reg ℱ P ν T N X Y Z U = regState + regIntegrand`: the path-regularity modulus
  `Reg(τ)` at `τ = T/N`.
  <!-- def-review: APosteriori.reg 0a10238a60cdd9b0ced41e21a8e1bfcb by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.reg 0a10238a60cdd9b0ced41e21a8e1bfcb by=claude-auditor -->

## Paper B: the continuous error, the discretisation error and the moment constant of §6 (`APosteriori/ContError.lean`, `APosteriori/Prop66.lean`, `APosteriori/FreezingDefect.lean`)

* `Aposteriori.contErr T X Y Z U Θ`: `maxᵢ sup_{t ∈ [tᵢ, tᵢ₊₁]} (E|X̂ᵢ − X_t|² + E|Ŷᵢ − Y_t|²) +
  E|X̂_N − X_T|² + E|Ŷ_N − Y_T|² + ∑ᵢ E ∫_{tᵢ}^{tᵢ₊₁} (|Ẑᵢ − Z_t|²_F + ‖Ûᵢ − U_t‖²_{L²(ν)}) dt +
  E|M̂_N|²` on the uniform grid, in `[0, ∞]`: the true continuous error `Dc` of Definition 6.1
  (body.tex:827–834); `E|M̂_N|²` sums over the coordinates of `M̂`.
  <!-- def-review: APosteriori.contErr 024df5d2d23de1e6bdee2f17fa8cabba by=claude-author source=B:def:Dc@3b95bea030968e3b713f1d3dc7918b8a9ae43f2ea03b988bc69642a72f7d53e9 -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.contErr 024df5d2d23de1e6bdee2f17fa8cabba by=claude-auditor source=B:def:Dc@3b95bea030968e3b713f1d3dc7918b8a9ae43f2ea03b988bc69642a72f7d53e9 -->
* `Aposteriori.discErr ℱ T X Y Z U Θπ`: `max_{k ≤ N} (E|X_{t_k} − Xπ_k|² + E|Y_{t_k} − Yπ_k|²) +
  ∑ᵢ τ (E|Žᵢ − Zπᵢ|²_F + E‖Ǔᵢ − Uπᵢ‖²_{L²(ν)}) + E|Mπ_N|²`: the left side of Proposition 6.6
  (body.tex:915–919), with the maximum over all nodes `k ≤ N`.
  <!-- def-review: APosteriori.discErr 8d349aa546e6b75a286f8f9f42f9cef3 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.discErr 8d349aa546e6b75a286f8f9f42f9cef3 by=claude-auditor -->
  Read again at the standard instances on `Fin`: the sums and maxima over `Fin k` range over every
  coordinate and node, so `discErr` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.discErr 97f001d307a2d1014cdc20fa0fd13e12 by=claude-author -->
* `Aposteriori.freezeMoment P ν T X Y Z U = T (1 + 2(M_X + M_Y)) + 2(E_Z + E_U)` with
  `M_X = sup_{t ≤ T} E|X_t|²`, `M_Y` likewise, `E_Z = E ∫₀ᵀ |Z_s|²_F ds`, `E_U = E ∫₀ᵀ
  ‖U_s‖²_{L²(ν)} ds`: the solution's `L²`-moment bound on which the constants of Theorem 6.7
  depend (body.tex:940–941), finite for solutions in `𝒮`.
  <!-- def-review: APosteriori.freezeMoment e057858956be37013921512ea09dd506 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.freezeMoment e057858956be37013921512ea09dd506 by=claude-auditor -->

## Paper B: the grid sampling, the freezing defects and the auxiliary tuple of Appendix B (`APosteriori/SampledCand.lean`, `APosteriori/FreezingDefect.lean`, `APosteriori/DiscgapAux.lean`, `APosteriori/NodeHyps.lean`, `MVFBSDEJ/WellPosedness/Assumptions.lean`)

* `WellPosedness.tupleNorm θ = |x| + |y| + |z|_F + ‖u‖_{L²(ν)}`: the sum of the four channel norms
  of Assumption 2.3.
  <!-- def-review: MVFBSDEJ.WellPosedness.tupleNorm 9e6a9485ed012ce7eb01d59f8e1546c9 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.tupleNorm 9e6a9485ed012ce7eb01d59f8e1546c9 by=claude-auditor -->
* `Aposteriori.DiagonalLipschitzHAt ℱ P t L C`: for strongly `ℱ_t`-measurable square-integrable
  `Θ, Θ'` with laws `μ, μ'`, a.s. `|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ L(tupleNorm(Θ − Θ') +
  W₂(μ, μ'))` at time `t`: the interior bound of Assumption 2.3 at `t` over `𝒟_t`.
  <!-- retired def-review: APosteriori.DiagonalLipschitzHAt 2a89830a5d5bc13dd477268cba699c28 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- retired def-review: APosteriori.DiagonalLipschitzHAt 2a89830a5d5bc13dd477268cba699c28 by=claude-auditor -->
* `Aposteriori.sampledTuple ℱ P ν T N X Y Z U i = Θ̌ᵢ = (X_{tᵢ}, Y_{tᵢ}, Žᵢ, Ǔᵢ)`: the grid sampling
  of Definition 6.2 at the node `i`.
  <!-- def-review: APosteriori.sampledTuple 3663911781d8edaf2c7b9d0f0f70a40b by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.sampledTuple 3663911781d8edaf2c7b9d0f0f70a40b by=claude-auditor -->
* `Aposteriori.sampledIntegrand ... c i`: the row `c` of `Žᵢ` and the coordinate `c` of `Ǔᵢ`, in
  `ℝᵈ ⊕₂ L²(ν)`.
  <!-- def-review: APosteriori.sampledIntegrand 66699bd5f64469ac7cc9e3604cfd920d by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.sampledIntegrand 66699bd5f64469ac7cc9e3604cfd920d by=claude-auditor -->
* `Aposteriori.sampledCand h hτ`: the grid sampling `(X̌, Y̌, Ž, Ǔ, 0)` as a candidate on the grid
  drivers: `X̌ᵢ = X_{tᵢ}`, `Y̌ᵢ = Y_{tᵢ}`, the integrands `(Žᵢ, Ǔᵢ)` and zero martingale.
  <!-- def-review: APosteriori.sampledCand e1caf3e223d1a1dc3eb835069423bf0a by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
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
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.freezeSq 3c0bcba817eb117445f8474b5f7e3e7a by=claude-auditor -->
  <!-- def-review: APosteriori.freezeSum 398005318447c080646b1e5b0c99911c by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.freezeSum 398005318447c080646b1e5b0c99911c by=claude-auditor -->
* `Aposteriori.auxFwdStep a j = b̌_{a,j} τ + Iⱼ(σ̌, ȟ)_{a,j}` and `Aposteriori.auxBwdStep c j =
  f̌_{c,j} τ − Iⱼ(Ž_{c·,j}, Ǔ_{c,j})`, the coefficients read at `tⱼ` along the grid sampling at its
  own laws; `APosteriori.auxSampled`: `X̄ₖ = X̌₀ + ∑_{j<k} auxFwdStep`, `Ȳₖ = Y̌₀ − ∑_{j<k}
  auxBwdStep`, `Z̄ = Ž`, `Ū = Ǔ`, `M̄ = 0`: the auxiliary tuple of (B:eq:auxcont)
  (body.tex:996–1008). The increments are `HGridDrivers.incr`, `0` off the square-integrable
  `ℱⱼ`-measurable integrands; `auxSampled` is formed under the joint measurability and the square
  integrability of the coefficients along the grid sampling (`HVecTuple.EvalMemLp`), which put
  `(σ̌, ȟ)ⱼ` in that class, and `(Žⱼ, Ǔⱼ)` is in it, so the `0` is not reached there.
  <!-- def-review: APosteriori.auxFwdStep ca93831a246dca8d14ef52c223df83b6 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.auxFwdStep ca93831a246dca8d14ef52c223df83b6 by=claude-auditor -->
  <!-- def-review: APosteriori.auxBwdStep 8cdb2eed8b69cc96a9272a7405bc3de0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.auxBwdStep 8cdb2eed8b69cc96a9272a7405bc3de0 by=claude-auditor -->
  <!-- def-review: APosteriori.auxSampled bf3a508bf0f6f27403a3cbb49965084e by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.auxSampled bf3a508bf0f6f27403a3cbb49965084e by=claude-auditor -->

Verdict: faithful with representation choices (the conventions of `incr`, `uLift`, `leftLim` and
`lawP2`, not reached for the tuples of the statements).

## Paper B: the closed forms of the sine-terminal benchmark of §8.1.3 (`APosteriori/BenchmarkSineValue.lean`, `APosteriori/BenchmarkSineIntegrand.lean`, `APosteriori/BenchmarkSineRemainder.lean`, `APosteriori/BenchmarkSineCell.lean`, `APosteriori/Def33.lean`, `APosteriori/CoupledFBSDEJ/SineTailConstants.lean`, `LevyStochCalc/Poisson/ProfileCharacter.lean`)

* `LevyStochCalc.Poisson.levyCharIntegrand u x = e^{iux} − 1 − iux`, and
  `CoupledFBSDEJ.sineLevyExponent ν h σ₀ u = −u²σ₀²/2 + ∫ (e^{iuh} − 1 − iuh) dν`: the
  Lévy–Khintchine exponent `ψ(u)` of `σ₀W + ∫ h Ñ`.
  <!-- def-review: LevyStochCalc.Poisson.levyCharIntegrand edbdcb89d293b0e94f883db36e7cce30 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: LevyStochCalc.Poisson.levyCharIntegrand edbdcb89d293b0e94f883db36e7cce30 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.sineLevyExponent 9a52a1e327a70b179745b4d09781f2ea by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.sineLevyExponent 9a52a1e327a70b179745b4d09781f2ea by=claude-auditor -->
* `Aposteriori.sineStepChar ν σ₀ h₀ τ u = exp(τ ψ(u))`: the one-step characteristic factor
  `φ = E[e^{iu(σ₀ΔW + h₀ΔÑ)}]` of body.tex:1340–1343 at `u = k`.
  <!-- def-review: APosteriori.sineStepChar 2dbbd011bbfafcfea8e2a66923d2eb59 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.sineStepChar 2dbbd011bbfafcfea8e2a66923d2eb59 by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin 1` is the only coordinate, so `sineStepChar`
  means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.sineStepChar 2b3f0128ec3a6e492360217079e79aae by=claude-author -->
* `Aposteriori.sineYbar ν β₂ a ε k σ₀ h₀ T X i = A_i X_i + ε Im(Ψ_i e^{ikX_i})`, `A_i = a +
  β₂(T − t_i)`, `Ψ_i = φ^{N−i}`: the printed exact value process (body.tex:1344–1347).
  <!-- def-review: APosteriori.sineYbar 0b63037d4feea022ac42646d0fa07aea by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.sineYbar 0b63037d4feea022ac42646d0fa07aea by=claude-auditor -->
  Read again at the standard instances on `Fin`: the norms of `ℝ¹` sum over every coordinate, so
  `sineYbar` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.sineYbar f53d2f2de8c4d9833a3fc7c95a417581 by=claude-author -->
* `Aposteriori.sineRot ... X i = Ψ_i e^{ikX_i}`: the rotated character.
  <!-- def-review: APosteriori.sineRot d7971d4a7ea3159d3c96b5ee6adf717f by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.sineRot d7971d4a7ea3159d3c96b5ee6adf717f by=claude-auditor -->
  Read again at the standard instances on `Fin`: the norms of `ℝ¹` sum over every coordinate, so
  `sineRot` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.sineRot 7d2df9957c842bdb3cbae0ba2af23116 by=claude-author -->
* `Aposteriori.sineFwdIntegrand ν σ₀ h₀ = (σ₀, h₀) ∈ ℝ ⊕₂ L²(ν)` and
  `Aposteriori.brownianUnit ν j = (e_j, 0)`: the forward integrand and the Brownian unit.
  <!-- def-review: APosteriori.sineFwdIntegrand 405e6b2eda38f4f69e4edf59f76c2277 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.sineFwdIntegrand 405e6b2eda38f4f69e4edf59f76c2277 by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin 1` is the only coordinate, so
  `sineFwdIntegrand` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.sineFwdIntegrand e373c3e0431d7344226190285f3b1d1c by=claude-author -->
  <!-- def-review: APosteriori.brownianUnit 3707c2e198dfadfe8e2f0b6dedb4a50d by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.brownianUnit 3707c2e198dfadfe8e2f0b6dedb4a50d by=claude-auditor -->
* `Aposteriori.sineGammaRe ν h₀ k = cos(k h₀) − 1` and `Aposteriori.sineGammaIm ν h₀ k =
  sin(k h₀)` in `L²(ν)`: the real and imaginary parts of the jump profile `e^{ikh₀} − 1`.
  <!-- def-review: APosteriori.sineGammaRe 99305ea62fd4a2ff1d176e118b2c5566 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.sineGammaRe 99305ea62fd4a2ff1d176e118b2c5566 by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin 1` is the only coordinate, so `sineGammaRe`
  means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.sineGammaRe 6e26181ad39d24ca17f7a9ceb2c36bff by=claude-author -->
  <!-- def-review: APosteriori.sineGammaIm 99305ea62fd4a2ff5ef9e086d3792e70 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.sineGammaIm 99305ea62fd4a2ff5ef9e086d3792e70 by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin 1` is the only coordinate, so `sineGammaIm`
  means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.sineGammaIm 6e26181ad39d24ca1166ef0a94e05df6 by=claude-author -->
* `Aposteriori.sineZbar ... X i = A_{i+1}(σ₀, h₀) + εkσ₀ Re c (1, 0) + ε Im c (0, cos(kh₀) − 1) +
  ε Re c (0, sin(kh₀))`, `c = Ψ_i e^{ikX_i}`: the closed form of the integrand pair `(Z_i, U_i)`
  that the manuscript describes as "evaluated in closed form through the one-step characteristic
  function" (body.tex:1348–1349); that it is the integrand of every exact solution is
  `sec8_sine_reference`.
  <!-- def-review: APosteriori.sineZbar 18eb469130579b59fa5c6a493a9065ce by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.sineZbar 18eb469130579b59fa5c6a493a9065ce by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin 1` is the only coordinate, so `sineZbar`
  means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.sineZbar 0d2e0a84ec0db7bd891684d4725f03dc by=claude-author -->
* `Aposteriori.sineCellRem D σ₀ h₀ k τ i = e^{ikξ_i} − φ − φ(ikσ₀ΔW_i + J(γ))`, `ξ_i` the cell
  increment of `(σ₀, h₀)`, `J(γ)` the cell integral of `e^{ikh₀} − 1`; and
  `Aposteriori.sineDMbar ... X i = ε Im(Ψ_{i+1} e^{ikX_i} R_i)`: the one-step remainder and the
  closed form of the martingale increment `M_{i+1} − M_i` of the exact solution.
  <!-- def-review: APosteriori.sineCellRem 6d14f47a11e32656429f317dbc6be16d by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.sineCellRem 6d14f47a11e32656429f317dbc6be16d by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin 1` is the only coordinate, so `sineCellRem`
  means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.sineCellRem 8ce10bd6b71512a9e447a1831ecfbc86 by=claude-author -->
  <!-- def-review: APosteriori.sineDMbar 39123dbaca6cd6a0ce366762efc3da80 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.sineDMbar 39123dbaca6cd6a0ce366762efc3da80 by=claude-auditor -->
  Read again at the standard instances on `Fin`: the norms of `ℝ¹` sum over every coordinate, so
  `sineDMbar` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.sineDMbar ae2a406273c04260caf23a9014d8545d by=claude-author -->

## Paper B: the state-law case of §2.3 (`APosteriori/StateLaw.lean`, `APosteriori/StateLawTransfer.lean`)

* `Aposteriori.ofStateLaw b σ h f g`: the coefficients `ψ(t, θ, μ) = ψ̃(t, θ, μ^X)`,
  `ψ ∈ {b, σ, h, f}`, with `μ^X = margX μ` the `X`-marginal, and terminal function `g`: "restricting
  the interior law argument to `Law(X_s)`" (body.tex:189–190).
  <!-- def-review: APosteriori.ofStateLaw 0385eb2a96adbe4e7f21ae4e593b0e27 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.ofStateLaw 0385eb2a96adbe4e7f21ae4e593b0e27 by=claude-auditor -->
* `Aposteriori.StateLawBorel T b σ h f g`, with constructor `.mk`: each `(t, θ, ρ) ↦ ψ̃(t, θ, ρ)`
  Borel on `[0, T] × H × P₂(ℝⁿ)` (Euclidean `W₂`) and `(x, ρ) ↦ g(x, ρ)` Borel: the joint Borel
  measurability of §2.3 in the state-law case.
  <!-- def-review: APosteriori.StateLawBorel 27631ac09f0bbfd70000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.StateLawBorel 27631ac09f0bbfd70000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.StateLawBorel.mk dadd9cd8219df8ee0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.StateLawBorel.mk dadd9cd8219df8ee0000000000000000 by=claude-auditor -->
* `Aposteriori.StateLawLipschitzAt ℱ P t L b σ h f` and `APosteriori.StateLawLipschitz` (for a.e.
  `t ∈ [0, T]`): for strongly `ℱ_t`-measurable square-integrable `Θ, Θ'` with forward parts
  `X, X'`, a.s. `|δb̃| + |δσ̃|_F + ‖δh̃‖_{L²(ν)} + |δf̃| ≤ L(tupleNorm(Θ − Θ') + W₂(Law X, Law X'))`:
  the interior bound of Assumption 2.3 with the Wasserstein term on `P₂(ℝⁿ)`.
  <!-- def-review: APosteriori.StateLawLipschitzAt eb1c3bb4159d33f1eb79823ad7065aaa by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.StateLawLipschitzAt eb1c3bb4159d33f1eb79823ad7065aaa by=claude-auditor -->
  <!-- def-review: APosteriori.StateLawLipschitz eb1c3bb4159d33f1e74ce58e5b392a6a by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.StateLawLipschitz eb1c3bb4159d33f1e74ce58e5b392a6a by=claude-auditor -->
* `Aposteriori.StateLawOffDiagonal T L_μ b σ h f`, with constructor `.mk`:
  `‖ψ̃(t, θ, ρ) − ψ̃(t, θ, ρ')‖ ≤ L_μ W₂(ρ, ρ')` for `t ∈ [0, T]`, all `θ` and `ρ, ρ' ∈ P₂(ℝⁿ)`: the
  interior bound of Assumption C.1 in the state-law case.
  <!-- def-review: APosteriori.StateLawOffDiagonal 2e2271387018ef8e0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.StateLawOffDiagonal 2e2271387018ef8e0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.StateLawOffDiagonal.mk 7b8db69c0482c94c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.StateLawOffDiagonal.mk 7b8db69c0482c94c0000000000000000 by=claude-auditor -->
* `Aposteriori.coeffModulusSL T ψ τ`: the growth-weighted time modulus of `ψ̃` with weight
  `1 + |θ|_H + W₂(ρ, δ₀)`, `ρ ∈ P₂(ℝⁿ)`; `APosteriori.StateLawTimeRegular`: the maximum over the four
  coefficients tends to `0` as `τ → 0⁺`: Assumption 6.4 in the state-law case.
  <!-- def-review: APosteriori.coeffModulusSL 69504f77bd53202ba41e63fb1baad1e6 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.coeffModulusSL 69504f77bd53202ba41e63fb1baad1e6 by=claude-auditor -->
  <!-- def-review: APosteriori.StateLawTimeRegular 1b098935688371051c7a000dd44be0e3 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.StateLawTimeRegular 1b098935688371051c7a000dd44be0e3 by=claude-auditor -->

Verdict: faithful.

## Paper B: progressive tuples and cross-evaluation (`MVFBSDEJ/WellPosedness/Existence/WPZero.lean`, `MVFBSDEJ/WellPosedness/System/CrossEval.lean`, `MVFBSDEJ/WellPosedness/System/HilbertW2Space.lean`)

* `WellPosedness.Existence.ProgTuple ℱ P ν T X Y Z U`, with constructor `.mk`: `X, Y` adapted with
  right-continuous paths at every time, `Z` jointly and progressively measurable, `U` jointly and
  marked progressively measurable, both of finite energy on `[0, T]`: the progressive tuples along
  which `CoeffRegular` reads the coefficients.
  <!-- retired def-review: MVFBSDEJ.WellPosedness.Existence.ProgTuple f8659178ce7276550000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- retired def-review: MVFBSDEJ.WellPosedness.Existence.ProgTuple f8659178ce7276550000000000000000 by=claude-auditor -->
  <!-- retired def-review: MVFBSDEJ.WellPosedness.Existence.ProgTuple.mk 91d4cf273bd63c2c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- retired def-review: MVFBSDEJ.WellPosedness.Existence.ProgTuple.mk 91d4cf273bd63c2c0000000000000000 by=claude-auditor -->
* `WellPosedness.System.CrossEval ℱ P T C X Y Z U γ`, with constructor `.mk`: along the tuple, the
  drift, diffusion and driver processes of `C` are jointly and progressively measurable, and `γ` is
  a jointly measurable, marked progressively measurable representative of `e ↦ h(s, Θ_s, e, μ_s)`
  in `L²(ν)` for a.e. `s ∈ [0, T]`, a.s. The first part is the progressive measurability of the
  coefficient evaluations of §2.4 (body.tex:223–224; the first line of (2.5) in the well-posedness
  paper). The jump part departs from the jump half of that sentence: it asks a marked progressive
  `L²(ν)` representative at `(Θ_s, μ_s)`, weaker than the predictability of the jump coefficient at
  `(Θ⁻_s, μ⁻_s)`, which is `sec2_predictable_jump`.
  <!-- retired def-review: MVFBSDEJ.WellPosedness.System.CrossEval e1db0cc7db4708710000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- retired def-review: MVFBSDEJ.WellPosedness.System.CrossEval e1db0cc7db4708710000000000000000 by=claude-auditor -->
  <!-- retired def-review: MVFBSDEJ.WellPosedness.System.CrossEval.mk d5755d6547b57eb60000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- retired def-review: MVFBSDEJ.WellPosedness.System.CrossEval.mk d5755d6547b57eb60000000000000000 by=claude-auditor -->
* `WellPosedness.Existence.CoeffRegular ℱ P T C`: every tuple of `ProgTuple` has some `γ` with
  `CrossEval`: the progressive measurability of the coefficient evaluations along those tuples, the
  law argument being the tuple's law at each time, with the jump half weakened as in `CrossEval`.
  A tuple of `𝒮`, extended off `[0, T]` by `0` before `0` and by its value at `T` after
  (`exists_adapted_rightCont_extension`), is a `ProgTuple`, and the coefficient processes see only
  `[0, T]`.
  <!-- retired def-review: MVFBSDEJ.WellPosedness.Existence.CoeffRegular 74bd12994c7599d5fefcbcb42ba10cbe by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- retired def-review: MVFBSDEJ.WellPosedness.Existence.CoeffRegular 74bd12994c7599d5fefcbcb42ba10cbe by=claude-auditor -->
* `WellPosedness.System.P2WH.instMeasurableSpace`: the Borel σ-algebra of the Hilbert-norm
  2-Wasserstein topology on `P₂(H)`, the σ-algebra of "Borel law flows".
  <!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH.instMeasurableSpace 80bb9d815e50f42553ee1291a5da7bae by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.P2WH.instMeasurableSpace 80bb9d815e50f42553ee1291a5da7bae by=claude-auditor -->

Verdict: faithful with representation choices; the jump half of `CrossEval` and `CoeffRegular`
weaker than the printed predictability, which is `sec2_predictable_jump`.

## Paper B: the law-flow hypotheses of §2.2 (`MVFBSDEJ/WellPosedness/System/LawFlow.lean`, `MVFBSDEJ/WellPosedness/System/HilbertW2Space.lean`)

* `WellPosedness.System.CadlagPredTuple ℱ P ν T X Y Z U`, with constructor `.mk`: `X, Y` adapted
  with right-continuous paths having left limits everywhere, `Z, U` predictable (marked predictable
  for `U`), and every coordinate of finite energy on `[0, T]`: the hypotheses of Lemma A.1 of the
  well-posedness paper.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.CadlagPredTuple 36dfb143d7b151d50000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.CadlagPredTuple 36dfb143d7b151d50000000000000000 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.System.CadlagPredTuple.mk 984b72f0b09f1f3b0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.CadlagPredTuple.mk 984b72f0b09f1f3b0000000000000000 by=claude-auditor -->
* `Law.P2.toP2WH μ`: a law of finite second moment on the tuple space as a point of `P2WH`, the
  same laws with the Hilbert-norm 2-Wasserstein distance.
  <!-- def-review: MVFBSDEJ.Law.P2.toP2WH 9f66cfadccaf0b20fcfc2344d158d542 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.Law.P2.toP2WH 9f66cfadccaf0b20fcfc2344d158d542 by=claude-auditor -->

Verdict: faithful.

## Paper B: the scheme with a source and the homotopy (`APosteriori/CoupledFBSDEJ/HGridStability.lean`, `APosteriori/CoupledFBSDEJ/HGridPertHalves.lean`, `APosteriori/CoupledFBSDEJ/HGridVectorSources.lean`, `APosteriori/CoupledFBSDEJ/HGridVectorStabilityPert.lean`, `APosteriori/HVecSolves.lean`, `APosteriori/HVecHomotopy.lean`, `APosteriori/PaperSpec/AppA.lean`)

* `CoupledFBSDEJ.HPerturbation D`, with constructor and fields `χ, γ, φ, ζ`: square-integrable
  adapted perturbation data of one coordinate pair, the drift defects `χᵢ` and the
  `H`-valued forward-integrand defects `γᵢ` and the driver defects `φᵢ` (all `ℱᵢ`-measurable) and
  the `ℱ_N`-measurable terminal defect `ζ`: the source channels of (B:eq:pfwd)–(B:eq:pbwd).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation c888562a397aee0c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation c888562a397aee0c0000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.mk 230686f9404cb7870000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.mk 230686f9404cb7870000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.χ 12d6a8e7e5ea1749723a0ce1aef5d816 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.χ 12d6a8e7e5ea1749723a0ce1aef5d816 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.γ 8ade62cd51c703a9a1c93ce2046cede7 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.γ 8ade62cd51c703a9a1c93ce2046cede7 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.φ 12d6a8e7e5ea17496fb6ceae20f03551 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.φ 12d6a8e7e5ea17496fb6ceae20f03551 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.ζ 7a321bc9a643b2e2cbb0aa81b48e67c1 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.ζ 7a321bc9a643b2e2cbb0aa81b48e67c1 by=claude-auditor -->
* `HPerturbation.χv, φv, ζv`: the classes of `χᵢ, φᵢ, ζ` in `L²(P)`; `HPerturbation.eγ i =
  E‖γᵢ‖²`: the energy of the integrand defect.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.χv bbbba86c11e27f2124a42704c6cde96b by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.χv bbbba86c11e27f2124a42704c6cde96b by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.φv bbbba86c11e27f21751394ad5e9fcee2 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.φv bbbba86c11e27f21751394ad5e9fcee2 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.ζv 1e0ed0ee73768862eacbc5ea2ba6e2c9 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.ζv 1e0ed0ee73768862eacbc5ea2ba6e2c9 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.eγ 1f6f311c899de39798ac20caab7e171e by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.eγ 1f6f311c899de39798ac20caab7e171e by=claude-auditor -->
* `HPerturbation.ofHalves P Q`: the perturbation data with the forward defects `(χ, γ)` of `P` and
  the backward defects `(φ, ζ)` of `Q`.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.ofHalves fa25adcf1cf1689b2cc2ba2678339013 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HPerturbation.ofHalves fa25adcf1cf1689b2cc2ba2678339013 by=claude-auditor -->
* `HFwdPert.zero`, `HBwdPert.zero`: the zero forward and backward defects; the `Sub` instances of
  `HFwdPert`, `HBwdPert` and `HVecPert`: the componentwise differences `χ − χ'`, `γ − γ'`,
  `φ − φ'`, `ζ − ζ'` on every coordinate.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.zero 6a323baf13f96f5879a861fa4adf32b8 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.zero 6a323baf13f96f5879a861fa4adf32b8 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.zero 192dab4919a9608fbb3ff80bb79c6ab6 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.zero 192dab4919a9608fbb3ff80bb79c6ab6 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.instSub 08a096391f2e803cabc5f43d192d0418 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HFwdPert.instSub 08a096391f2e803cabc5f43d192d0418 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.instSub bf6bc499fafda2265b130fd328621803 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBwdPert.instSub bf6bc499fafda2265b130fd328621803 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.instSub ea18187ea24c2a8d6e8f25637457d6d8 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.instSub ea18187ea24c2a8d6e8f25637457d6d8 by=claude-auditor -->
* `HVecPert.fwdPert a`, `HVecPert.bwdPert c`: the perturbation data of the forward coordinate `a`
  (zero backward defects) and of the backward coordinate `c` (zero forward defects).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.fwdPert 30e87bc571fc9fa333915807631e7323 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.fwdPert 30e87bc571fc9fa333915807631e7323 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.bwdPert 2d796222a09b029f09f5f106fd71d59c by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.bwdPert 2d796222a09b029f09f5f106fd71d59c by=claude-auditor -->
* `HVecPert.pχ i = ∑ₐ E|χ_{a,i}|²`, `pγ i = ∑ₐ E‖γ_{a,i}‖²`, `pφ i = ∑_c E|φ_{c,i}|²`,
  `pζ = ∑_c E|ζ_c|²`, `pnode i = pχ i + pγ i + pφ i`, `normSq = ∑ᵢ τ pnode i`: the energies of the
  source and the perturbation norm `𝒫 = ∑ᵢ τ (E|χᵢ|² + E‖γᵢ‖² + E|φᵢ|²)` of Proposition 3.5, with
  the terminal energy `E|ζ|²` kept separate.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pχ aade8124c824ad90f88f4b16b03ce3b4 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pχ aade8124c824ad90f88f4b16b03ce3b4 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pγ aade8124c824ad905a7b2991011d585b by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pγ aade8124c824ad905a7b2991011d585b by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pφ aade8124c824ad90136e5f74c9fae9bf by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pφ aade8124c824ad90136e5f74c9fae9bf by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pζ dc32d82213097543637b279d7f4e2671 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pζ dc32d82213097543637b279d7f4e2671 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pnode aade8124c824ad90df77ed83ef75e271 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pnode aade8124c824ad90df77ed83ef75e271 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.normSq dc32d8221309754395e6b68b800d9f68 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.normSq dc32d8221309754395e6b68b800d9f68 by=claude-auditor -->
* `HVecTuple.Solves C T s Θ`, with constructor: `Θ` satisfies, almost surely, the perturbed scheme
  (B:eq:pfwd)–(B:eq:pbwd) of the coefficients `C` evaluated at the nodes along `Θ` and its laws,
  with the source `s`: `X_{i+1} = X_i + τ(b_i + χ_i) + Iᵢ(σ_i + γ_i)`,
  `Y_{i+1} = Y_i − τ(f_i − φ_i) + Iᵢ Z_i + ΔM_i`, `Y_N = g(X_N, Law X_N) + ζ`, on every
  coordinate. The sign of `φ` is the printed convention ("`+φ_i τ` against `−f'_i τ`").
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Solves 197ee4997231ef480000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Solves 197ee4997231ef480000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Solves.mk 19fd45cbeabf86b80000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Solves.mk 19fd45cbeabf86b80000000000000000 by=claude-auditor -->
* `PaperSpec.B.GridWP D C T`: for every adapted `L²` source and every `ℱ₀`-measurable `L²` initial
  datum the scheme of `C` with that source has a solution with that initial value almost surely,
  and every other such solution is at `Dπ`-distance `0` from it: "well-posed in `𝒮_π`". Choices:
  the datum ranges over every `ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)`, the form the continuation of Appendix A.3
  uses, of which the `ξ₀` of Assumption 2.2 is one instance; the drivers `D` are arbitrary
  `HGridDrivers` (broader), the paper's being `levyL2GridDriversEnl` of step `T/N`; uniqueness is
  `Dπ = 0`, equality of the states, integrands and terminal martingales almost everywhere, which
  gives the martingales at every node (`E|δMₖ|² ≤ E|δM_N|²`): the identification of `𝒮_π`.
  <!-- def-review: APosteriori.PaperSpec.GridWP 2d86e5c381b26119ef862cc6659595d7 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.GridWP 2d86e5c381b26119ef862cc6659595d7 by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin (N + 1)` is the initial node (the initial
  datum) and the sums and maxima over `Fin k` range over every coordinate and node, so `GridWP` means
  what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.PaperSpec.GridWP f9dd9f72c33683ebb11100c92e44e924 by=claude-author -->
* `Coeffs.lincomb C₀ C₁ a₀ a₁ = a₀ C₀ + a₁ C₁` componentwise (terminal function included), and
  `Coeffs.interp C₀ C₁ λ = (1 − λ) C₀ + λ C₁`: the printed `𝒢^λ = (1−λ) 𝒢_lin + λ 𝒢_sch`.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.lincomb dbf4ea45a6fe194da4a88b7e2cb6ffd0 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.lincomb dbf4ea45a6fe194da4a88b7e2cb6ffd0 by=claude-auditor -->
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.interp 88eaf8b658ef35d4fe151733dcb975f2 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.interp 88eaf8b658ef35d4fe151733dcb975f2 by=claude-auditor -->

Verdict: faithful with representation choices; `GridWP` broader in the drivers and the initial
datum.

## Paper B: the NIG mark distribution of §8.1.6 (`APosteriori/PaperSpec/Sec8NIG.lean`)

* `PaperSpec.B.nigK1 z = ∫_{t>0} e^{−z cosh t} cosh t dt`: the integral representation
  `K_ν(z) = ∫₀^∞ e^{−z cosh t} cosh(νt) dt` of the modified Bessel function of the second kind
  at `ν = 1`, valid for `z > 0`; for `z ≤ 0` the integrand is not integrable and the value is the
  Bochner convention `0`, which no statement uses (the density evaluates it at `α|e| > 0`).
  <!-- def-review: APosteriori.PaperSpec.nigK1 29fbc050c7ff42ca607330a3fe9624a8 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.nigK1 29fbc050c7ff42ca607330a3fe9624a8 by=claude-auditor -->
* `PaperSpec.B.nigDensity α δ e = (δα/π) K₁(α|e|)/|e|` for `e ≠ 0` and `0` at `e = 0`: the
  printed density of `ν₀` (body.tex:1455).
  <!-- def-review: APosteriori.PaperSpec.nigDensity b36ac5132ab71a9c9d7a5320830f0f20 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.nigDensity b36ac5132ab71a9c9d7a5320830f0f20 by=claude-auditor -->
* `PaperSpec.B.nigMeasure α δ`: Lebesgue measure with that density, the printed `ν₀` on
  `ℝ∖{0}` as a measure on `ℝ` without mass at `0`.
  <!-- def-review: APosteriori.PaperSpec.nigMeasure ea818ead5580ae3c1d03dbf78bd99253 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.nigMeasure ea818ead5580ae3c1d03dbf78bd99253 by=claude-auditor -->
* `PaperSpec.B.nigMixDensity α a v = a (2πv³)^{−1/2} exp(aα − a²/(2v) − α²v/2)` for `v > 0` and
  `0` otherwise: the inverse-Gaussian density `(λ/(2πv³))^{1/2} exp(−λ(v − μ)²/(2μ²v))` with mean
  `μ = a/α` and shape `λ = a²`.
  <!-- def-review: APosteriori.PaperSpec.nigMixDensity b36ac5132ab71a9cb7c82b4e70b402a7 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.nigMixDensity b36ac5132ab71a9cb7c82b4e70b402a7 by=claude-auditor -->
* `PaperSpec.B.nigMixMeasure α a`: Lebesgue measure with that density, the law of `V` in the
  printed mixture at `a = δτ`.
  <!-- def-review: APosteriori.PaperSpec.nigMixMeasure ea818ead5580ae3c0a921123e2496c78 by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.nigMixMeasure ea818ead5580ae3c0a921123e2496c78 by=claude-auditor -->

## Paper B: monotonicity in the state-law case (`APosteriori/PaperSpec/Sec2StateLawMono.lean`)

* `PaperSpec.B.stateLawPairing G b̃ σ̃ h̃ f̃ t θ θ' ρ ρ'`:
  `⟨δb̃, Gᵀ δy⟩ + ⟨δσ̃, Gᵀ δz⟩_F + ⟨−δf̃, G δx⟩ + ∫_E ⟨δh̃(e), Gᵀ δu(e)⟩ ν(de)`, each coefficient at
  `(t, θ, ρ)` and `(t, θ', ρ')` with `ρ, ρ'` laws on `ℝⁿ`: the pairing of (2.7) with `pairing27`'s
  form and channel conventions.
  <!-- def-review: APosteriori.PaperSpec.stateLawPairing 0ac199eab3e31ab7661dc06f32fdcf3a by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.stateLawPairing 0ac199eab3e31ab7661dc06f32fdcf3a by=claude-auditor -->
* `PaperSpec.B.StateLawMono27At ℱ P t G β₁ β₂ b̃ σ̃ h̃ f̃`: for all `(Θ, μ), (Θ', μ') ∈ 𝒟_t`, the
  state-law pairing at `(Θ, Law X)`, `(Θ', Law X')` is integrable and its expectation is at most
  the right-hand side of `Mono27At`, word for word: (2.7) at `t` in the state-law case.
  <!-- def-review: APosteriori.PaperSpec.StateLawMono27At 080fa0aaa41d9b2c6b34c4b1a3c5827b by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.PaperSpec.StateLawMono27At 080fa0aaa41d9b2c6b34c4b1a3c5827b by=claude-auditor -->
* `PaperSpec.B.StateLawAssumption25 ℱ P T G α β₁ β₂ b̃ σ̃ h̃ f̃ g`, with constructor `.mk`: the
  fields of `Assumption25` with `C.g` replaced by `g` (terminal inequality, unchanged), the interior
  inequality replaced by `StateLawMono27At` at almost every `t ∈ [0, T]`, and the admissible
  constants: Assumption 2.5 in the state-law case.
  <!-- def-review: APosteriori.PaperSpec.StateLawAssumption25 e588e40dc01111270000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.PaperSpec.StateLawAssumption25 e588e40dc01111270000000000000000 by=claude-auditor -->
  <!-- def-review: APosteriori.PaperSpec.StateLawAssumption25.mk f20613a92f2c4d8f0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.PaperSpec.StateLawAssumption25.mk f20613a92f2c4d8f0000000000000000 by=claude-auditor -->

Verdict: faithful.

## Paper B: the benchmark with nonlinear mean dependence of §8.2.2 (`APosteriori/BenchmarkMean.lean`, `APosteriori/NonlinearMean.lean`)

* `Coeffs.addMeanDriver C φ`: the coefficients `C` with the driver `f(t, θ, μ) + φ(m_X(μ))`,
  `m_X(μ)` the state channel of the mean of the tuple law (`tupleMean`), and the drift, diffusion,
  jump coefficient and terminal function of `C` unchanged. It is the "added law term" of §8.2.2
  (`body.tex:1617`) for an arbitrary `φ : ℝⁿ → ℝᵐ`; the law enters only through the state mean,
  which along a diagonal input is `𝔼X`.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.addMeanDriver 478ffe6a08b15a6065190c3a2e00e4db by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.addMeanDriver 478ffe6a08b15a6065190c3a2e00e4db by=claude-auditor -->
* `benchMeanCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀ φ = (benchCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀).addMeanDriver φ`:
  the linear benchmark of §8.1.1 with the driver `β₂ G x + c̄ G m_X(μ) + φ(m_X(μ))`.
  <!-- def-review: APosteriori.benchMeanCoeffs 3473ccc0d657e87e53db72fc9b06fb3e by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.benchMeanCoeffs 3473ccc0d657e87e53db72fc9b06fb3e by=claude-auditor -->
* `nonlinMeanDriver λ`: `x ↦ λ tanh(x₀ / (1/2)) e₀` on `ℝ¹`, the added term `λ tanh(m/0.5)` of
  §8.2.2 (`body.tex:1612`) as a map `ℝ¹ → ℝ¹`.
  <!-- def-review: APosteriori.nonlinMeanDriver cf2b65ca114df297405474fe9567e774 by=claude-author -->
  Review by claude-auditor: faithful.
  <!-- def-review: APosteriori.nonlinMeanDriver cf2b65ca114df297405474fe9567e774 by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin 1` is the only coordinate, so
  `nonlinMeanDriver` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.nonlinMeanDriver cf2b65ca114df2977cd728d304bdb133 by=claude-author -->
* `nonlinMeanCoeffs ν λ` (finite `ν`):
  `benchMeanCoeffs ν 1 (1/5) (1/5) (1/5) 1 1 (σ₀ = 1/2) (h₀ = 1/2) (nonlinMeanDriver λ)`, that is
  `b = 0.2m − y`, `σ = 0.5 − z`, `h = 0.5 − u`, `f = x + 0.2m + λ tanh(m/0.5)` and
  `g(x, ρ) = x + 0.2 𝔟(ρ)`, `m` the state mean of the tuple law and `𝔟(ρ)` the barycentre of the
  terminal law: the printed benchmark entry by entry (`body.tex:1608–1613`). `h₀ = 1/2` is the
  constant function in `L²(ν)`, which needs `ν` finite; unit-rate Poisson noise is `ν = δ` of mass
  one.
  <!-- def-review: APosteriori.nonlinMeanCoeffs 76b675b654ee63b45137a5df25ca70ee by=claude-author -->
  Review by claude-auditor: faithful with representation choices.
  <!-- def-review: APosteriori.nonlinMeanCoeffs 76b675b654ee63b45137a5df25ca70ee by=claude-auditor -->
  Read again at the standard instances on `Fin`: `0 : Fin 1` is the only coordinate, so
  `nonlinMeanCoeffs` means what the entry above reads; the reading stands.
  <!-- def-review: APosteriori.nonlinMeanCoeffs 03ca6b6f1c0a0835eaeb2c02f6a1d17f by=claude-author -->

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
<!-- def-review: APosteriori.PaperSpec.TwoSourceStability b9e12a3d1c923658d51d553f40f8908b by=claude-author -->
Review by claude-auditor: faithful with representation choices.
<!-- def-review: APosteriori.PaperSpec.TwoSourceStability b9e12a3d1c923658d51d553f40f8908b by=claude-auditor -->
Read again at the standard instances on `Fin`: `0 : Fin (N + 1)` is the initial node (the initial
datum) and the sums and maxima over `Fin k` range over every coordinate and node, so
`TwoSourceStability` means what the entry above reads; the reading stands.
<!-- def-review: APosteriori.PaperSpec.TwoSourceStability b9e12a3d1c923658b5c6429d0ca690d0 by=claude-author -->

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
  <!-- retired def-review: APosteriori.SolutionS 327523dba68d2a760000000000000000 by=claude-author source=B:sec2:solution-class@1ce2ea72e18ca183186de067fd3e04e9c65e7bd6ec8a00a119a575a53c9d88b4 -->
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
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Dpi 28470905c599335c5b1506cd4a7e96ba by=claude-author source=B:sec3:Spi@f0c12060c44e02bfafc1a9e6decca72d6529acaefba23c3de3196d63e65695c5 -->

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
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi 9d339a46aa27739b306889a8f666d864 by=claude-author source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->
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
* `APosteriori.auxSampled`: `X̄ₖ = X̌₀ + Σ_{j<k} auxFwdStep`, `Ȳₖ = Y̌₀ − Σ_{j<k} auxBwdStep`, `Z̄ =
  Ž`, `Ū = Ǔ`, `M̄ = 0`: the auxiliary tuple of (7.1), a candidate, its interior law `μ̄ᵢ` the law
  of its node state. It is formed under the square integrability of the coefficients along the
  sampling, which puts the integrands of the steps in the domain of the increments, so their `0`
  branch is not reached.
  <!-- def-review: APosteriori.auxSampled bf3a508bf0f6f27403a3cbb49965084e by=claude-author source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->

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
  <!-- retired def-review: APosteriori.benchCoeffs b488f235b1b4b5d3609884ab063da8cf by=claude-author source=B:tab:setup@76fe58c3f54983a9c86d6b8f2739d01f8d8b2d6e2523acbb71b61a02329db8d1 -->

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
  <!-- retired def-review: APosteriori.TrainBatch 20bde4b5641d2b320000000000000000 by=claude-author source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->
* `TrainBatch.resY C T b i c ω = Y_{c,i+1} − Y_{c,0} + ∑_{j ≤ i} (f(tⱼ, Θⱼ, μ̂ⱼ)_c τ −
  Iⱼ(Z_{c·,j}, U_{c,j}))`: the backward residual path (3.7) with `M̂ ≡ 0`, the coefficients at the
  same-batch laws. Without the term `−M̂_{i+1}` the whole backward variation that the driver and the
  stochastic integrals do not carry stays in the path: "any remaining backward variation then
  appears in `C_i^Y`".
  <!-- retired def-review: APosteriori.TrainBatch.resY 373bea195632aeacffce2d24729b49e9 by=claude-author source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->
* `TrainBatch.estimator C T μ ξ₀`: the estimator (3.8) of the batch built from `resX` and `resY`,
  so the batch is scored with `M̂ ≡ 0`; its other conventions (the average over the particles,
  the same-batch laws) are those of the training-batch section above.
  <!-- retired def-review: APosteriori.TrainBatch.estimator 90c7da7cd6a80a0b5335617081dba260 by=claude-author source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->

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
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi 9d339a46aa27739b306889a8f666d864 by=claude-author source=B:sec9:heldout-loss@ded25ce12d0c90484cc7570d9f7885922b1712fa09ef8945ab03a8170318603a -->

Verdict: faithful.

## Definitions read at `0f005307`

The definitions of the definition claims whose passages changed at the re-pin to `0f005307`, read
by `claude-auditor` beside every passage of that revision that names them.

* `APosteriori.auxBwdStep` (`B:sec7:aux-tuple`). Reading at `0f005307`. B:sec7:aux-tuple
  (body.tex 822–840): (5.4) defines ΔȲᵢ := −f̌ᵢ τ + Žᵢ ΔWᵢ + ∫_E Ǔᵢ ΔÑᵢ, with f̌ᵢ the driver at tᵢ
  along Θ̌ᵢ at its own law. The definition: `auxBwdStep h hτ c j ω` = τ · f(t_j, Θ̌_j(ω),
  Law Θ̌_j)_c − I_j(Ž_{c·,j}, Ǔ_{c,j})(ω), with I_j the `incr` of the grid drivers applied to the
  integrand of `sampledCand` on the backward coordinate c (row c of Ž_j, coordinate c of Ǔ_j). It
  is minus the printed increment on coordinate c; `auxSampled` subtracts it, so Ȳ carries the
  printed increment. Representation choices: the sign convention; coordinatewise storage; the zero
  branch of `incr`, never taken for this square-integrable ℱ_{t_j}-measurable integrand. Since the
  earlier reading: relocation; unchanged. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.auxBwdStep 8cdb2eed8b69cc96a9272a7405bc3de0 by=claude-auditor source=B:sec7:aux-tuple@d307da62d24513c29d1c46ea4c92bf59993783193b99c847dd0986616131d8f2 -->

* `APosteriori.auxFwdStep` (`B:sec7:aux-tuple`). Reading at `0f005307`. B:sec7:aux-tuple
  (body.tex 822–840): (5.4) defines ΔX̄ᵢ := b̌ᵢ τ + σ̌ᵢ ΔWᵢ + ∫_E ȟᵢ ΔÑᵢ, the coefficients read at
  tᵢ along the sampled tuple Θ̌ᵢ at its own law μ̌ᵢ (829), not along Θ̄. The definition:
  `auxFwdStep h hτ a j ω` = τ · b(t_j, Θ̌_j(ω), Law Θ̌_j)_a + I_j((σ_{a·}, h_a)(t_j, Θ̌_j,
  Law Θ̌_j))(ω), with τ = T/N the step of `levyL2GridDriversEnl` and I_j its `incr`: an
  ℱ_{t_{j+1}}-measurable representative of z · ΔW_j + ∫_E u ΔÑ_j over (t_j, t_{j+1}] for a
  square-integrable ℱ_{t_j}-measurable integrand, and 0 otherwise. Coordinate a of σ̌_j ΔW_j +
  ∫ ȟ_j ΔÑ_j is exactly I_j applied to (row a of σ̌_j, coordinate a of ȟ_j). There is no feedback
  through X̄. Representation choices: coordinatewise storage; the zero branch of `incr`, never taken
  under the hypotheses `hI`, `hJ` with which `auxSampled` uses the step, and where the printed
  increment is undefined anyway. Since the earlier reading: relocation ((7.1) → (5.4)); unchanged.
  Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.auxFwdStep ca93831a246dca8d14ef52c223df83b6 by=claude-auditor source=B:sec7:aux-tuple@d307da62d24513c29d1c46ea4c92bf59993783193b99c847dd0986616131d8f2 -->

* `APosteriori.auxSampled` (`B:sec7:aux-tuple`). Reading at `0f005307`. B:sec7:aux-tuple
  (body.tex 822–840): Θ̄ is defined by Z̄ = Ž, Ū = Ǔ, M̄ = 0, X̄₀ = X̌₀, Ȳ₀ = Y̌₀ and the increments
  (5.4); no terminal condition is imposed. The definition: `auxSampled h hτ hJ hI` is the bare
  candidate over `levyL2GridDriversEnl` with X̄_{a,k} = X̌_{a,0} + Σ_{j<k} `auxFwdStep` a j,
  Ȳ_{c,k} = Y̌_{c,0} − Σ_{j<k} `auxBwdStep` c j, the integrands of `sampledCand` (so (Z̄, Ū) =
  (Ž, Ǔ)) and M̄ = 0; `auxSampled_X_zero`, `auxSampled_Y_zero`, `auxSampled_Z`, `auxSampled_M`
  record the printed initial values and channels. Telescoping gives exactly ΔX̄ᵢ and ΔȲᵢ of (5.4).
  The arguments `hJ` (joint Borel coefficients, §2.2) and `hI` (the coefficients along Θ̌ square
  integrable) enter only the proof fields (X̄, Ȳ square integrable and adapted), so Θ̄ ∈ 𝒮_π; the
  value does not depend on them. `hI` holds under Assumption 2.3 when ω(τ) < ∞
  (`HVecTuple.evalMemLp_of_timeModulus_lt_top`), the hypothesis of Lemma B.1, which reads Θ̄. The
  interior law of Θ̄ (μ̄ᵢ at 7bff188a) is not printed at this revision and is not encoded beyond
  `lawP2` of the node state where a use needs it. Representation choices: coordinatewise storage,
  the L² cell increments, the proof arguments `hI`, `hJ`. Since the earlier reading: relocation,
  and μ̄ᵢ is no longer printed; the object is unchanged. Verdict: faithful with representation
  choices.
  <!-- def-review: APosteriori.auxSampled 99d8076223e5269d0720d603e2c97f64 by=claude-auditor source=B:sec7:aux-tuple@d307da62d24513c29d1c46ea4c92bf59993783193b99c847dd0986616131d8f2 -->

* `APosteriori.sampledCand` (`B:sec7:aux-tuple`). Reading at `0f005307`. B:sec7:aux-tuple
  (body.tex 822–840): Θ̌ = (X̌, Y̌, Ž, Ǔ, 0) is the sampled candidate of Definition 5.2, "which
  belongs to 𝒮_π by conditional Jensen's inequality" (822–824); the coefficients b̌ᵢ, σ̌ᵢ, ȟᵢ, f̌ᵢ
  are evaluated at Θ̌ᵢ and its own law (829). The definition: for a solution `h` of (1.1) in 𝒮
  over the enlarged filtration `enlJoint 𝒢₀ D h𝒢₀` (`SolutionSEnl`) and τ = T/N > 0, `sampledCand
  h hτ` is the bare candidate (`HVecCand`, an element of 𝒮_π: square-integrable adapted states at
  the N + 1 nodes, square-integrable ℱ_{tᵢ}-measurable integrands at the N steps, an admissible
  martingale with M₀ = 0) over `levyL2GridDriversEnl` with X̌_{a,i} = X_a(tᵢ), Y̌_{c,i} = Y_c(tᵢ),
  integrand (row c of Žᵢ, coordinate c of Ǔᵢ) ∈ ℝᵈ ⊕₂ L²(ν) on the backward coordinate c, and
  M̌ = 0. Membership in 𝒮_π is carried by the proof fields: `memLp_Z` from `memLp_zCell` and
  `memLp_uCell` (the L²-contraction of the conditional cell average, i.e. conditional Jensen),
  adaptedness from the conditional expectation at ℱ_{tᵢ}, and the zero martingale admissible.
  `nodeState_sampledCand` identifies its node state with `sampledTuple`, and
  `evalB/evalS/evalF_sampledCand` show that the coefficients read along it are b, (σ, h), f at
  (tᵢ, Θ̌ᵢ, Law Θ̌ᵢ), the printed evaluation. Representation choices: the integrand channel stored
  per backward coordinate through the isometry `integrandCoordEquiv`; admissibility as the
  martingale property plus orthogonality to every increment Iᵢ U of a square-integrable
  ℱ_{tᵢ}-measurable integrand (equivalent to the conditional identities of Definition 3.3); Θ any
  solution in 𝒮 (the passage's Θ is the unique one). Since the earlier reading: relocation from
  §7 to the proof of Proposition 5.5; the object is unchanged. Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.sampledCand e1caf3e223d1a1dc3eb835069423bf0a by=claude-auditor source=B:sec7:aux-tuple@d307da62d24513c29d1c46ea4c92bf59993783193b99c847dd0986616131d8f2 -->

* `APosteriori.sampledTuple` (`B:sec7:aux-tuple`). Reading at `0f005307`. B:sec7:aux-tuple
  (body.tex 822–840, the opening of the proof of Proposition 5.5): Θ̌ = (X̌, Y̌, Ž, Ǔ, 0) is the
  sampled candidate of Definition 5.2 (X̌ᵢ = X_{tᵢ}, Y̌ᵢ = Y_{tᵢ}, Žᵢ = τ⁻¹ Eᵢ ∫_{tᵢ}^{tᵢ₊₁} Z_s ds,
  Ǔᵢ = τ⁻¹ Eᵢ ∫_{tᵢ}^{tᵢ₊₁} U_s ds, Eᵢ = E[· | ℱ_{tᵢ}] on the enlarged basis of §2.1, Bochner
  conditional expectations), with node tuple Θ̌ᵢ := (X̌ᵢ, Y̌ᵢ, Žᵢ, Ǔᵢ) and law μ̌ᵢ := Law(Θ̌ᵢ),
  i < N. This declaration is the node tuple. The definition: `sampledTuple ℱ P ν T N X Y Z U i ω`
  is the point (X_{tᵢ}(ω), Y_{tᵢ}(ω), Žᵢ(ω), Ǔᵢ(ω)) of `TupleH ν n m d` = ℝⁿ × ℝᵐ × ℝ^{m×d} ×
  L²(ν; ℝᵐ), with tᵢ = `gridPt T N i` = i·T/N, Žᵢ = `zCell` = (t_{i+1} − tᵢ)⁻¹ P[∫_{[tᵢ, tᵢ₊₁]} Z_s
  ds | ℱ_{tᵢ}] (the m × d matrix, Frobenius norm) and Ǔᵢ = `uCell` the same Bochner conditional
  cell average of the L²(ν; ℝᵐ) class of U_s. The states are read at the node, not at left limits,
  as printed. The law μ̌ᵢ is not part of this definition: it is `lawP2 P` of the tuple where the
  coefficients are read (`evalB`/`evalS`/`evalF` along `sampledCand`), equal to Law(Θ̌ᵢ) since the
  tuple is square integrable for i < N (`memLp_sampledTuple`). Representation choices: the tuple
  space with Euclidean, Frobenius and L²(ν) channels; the cell integral as a Bochner integral over
  the closed cell (endpoints Lebesgue-null; junk only on the P-null set where s ↦ Z_s(ω) is not
  integrable); filtration and measure as parameters (the enlarged filtration at the use in
  `sampledCand`); indices i ≥ N lie outside the printed range, carry junk, and no use reaches them.
  Since the earlier reading: the construction moved from §7 ((7.1), body.tex 987–1006) into the
  proof of Proposition 5.5 ((5.4)); the node tuple and its law read as before. Verdict: faithful
  with representation choices.
  <!-- def-review: APosteriori.sampledTuple 3663911781d8edaf2c7b9d0f0f70a40b by=claude-auditor source=B:sec7:aux-tuple@d307da62d24513c29d1c46ea4c92bf59993783193b99c847dd0986616131d8f2 -->

* `APosteriori.CoupledFBSDEJ.HVecCand.Epi` (`B:def:Epi`, `B:eq:intro-epi`,
  `B:sec3:candidate-evaluation`, `B:sec9:heldout-loss`). Reading at `0f005307`. B:def:Epi
  (body.tex 541–553, Definition 3.7): with r₀ˣ = X̂₀ − ξ₀, r_Tʸ = Ŷ_N − g(X̂_N, Law X̂_N),
  Cˣᵢ = X̂_{i+1} − X̂₀ − Σ_{j≤i}(b̂ⱼτ + σ̂ⱼΔWⱼ + ∫_E ĥⱼ ΔÑⱼ) and
  Cʸᵢ = Ŷ_{i+1} − Ŷ₀ + Σ_{j≤i}(f̂ⱼτ − ẐⱼΔWⱼ − ∫_E Ûⱼ ΔÑⱼ) − M̂_{i+1}, the estimator is
  Eπ = E|r₀ˣ|² + E|r_Tʸ|² + max_{0≤i≤N−1} E|Cˣᵢ|² + max_{0≤i≤N−1} E|Cʸᵢ|². B:eq:intro-epi
  (body.tex 50–56, (1.3)): the same four terms for "any square-integrable adapted candidate with
  an admissible orthogonal-martingale component" (33–39), Cˣ and Cʸ being the accumulated defects
  in the forward and backward equations. B:sec3:candidate-evaluation (body.tex 532–539): Eπ is
  defined for every Θ̂ ∈ 𝒮_π, which need not satisfy (3.1)–(3.2), with b̂ᵢ, σ̂ᵢ, ĥᵢ, f̂ᵢ evaluated
  along Θ̂ at its own law μ̂ᵢ = Law(X̂ᵢ, Ŷᵢ, Ẑᵢ, Ûᵢ). B:sec9:heldout-loss (body.tex 1858–1861):
  only its last sentence uses Eπ — "the own-law score Eπ also detects forward defects", i.e. Eπ
  contains the forward path Cˣ read at the candidate's own laws. The definition: for a bare
  candidate Θ (`HVecCand`: X, Y square integrable and ℱᵢ-measurable at the nodes, integrands
  (Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν) square integrable and ℱᵢ-measurable, M with M₀ = 0 a.s., martingale
  increments orthogonal to every increment Iᵢ U), coefficients C, horizon T and datum ξ₀,
  `Epi` = Σₐ E(X_{a,0} − ξ₀ₐ)² + Σ_c E(Y_{c,N} − g(X_N, Law X_N)_c)² + max_{i<N} Σₐ E(resX)²
  + max_{i<N} Σ_c E(resY)², where `resX`, `resY` are Cˣ, Cʸ with `cum … (i+1)` = Σ_{j≤i}, the
  coefficients read at t_j = jT/N, at the node state Θⱼ = (Xⱼ, Yⱼ, Zⱼ, Uⱼ) ∈ H and at `lawP2` of
  Θⱼ (the full-tuple law), g at Law X_N; there is no scheme hypothesis on Θ. Representation
  choices: squared Euclidean norms as coordinate sums; (Z, U) paired per backward row through
  `integrandCoordEquiv`; Iⱼ is the abstract L² increment step of the drivers D (the Brownian plus
  compensated-Poisson increment for `levyL2GridDriversEnl`); the step weight is the drivers'
  D.τ while the coefficient times are jT/N, so the definition is the paper's when D.τ = T/N, as in
  every statement that uses it; `D.incr` is 0 on an integrand that is not square integrable and
  ℱⱼ-measurable, and the Bochner integral of a non-integrable square is 0, so where the paper's Eπ
  is +∞ the Lean value is a finite junk value — unreachable under the joint Borel measurability of
  §2.2 with the node Lipschitz bounds; ξ₀ is any function; N ≥ 1. Since the earlier reading the
  passages moved (Definition 3.7 at 541–553) and the held-out paragraph was shortened; the content
  read here is unchanged. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi a7f7ee61e5ea851a63d6b8aed4cc89c4 by=claude-auditor source=B:def:Epi@e11b8fe2d2979a9d09203fbdd6de9c0403120bfaa1df43bc483beeb135ad6790 source=B:sec3:candidate-evaluation@9d4b0581dcf51753e9587f2e5888190f7c24ea286dd83154d1765399d618d6c4 source=B:sec9:heldout-loss@e6678d8c1af75acea37223826abbe27ce34950465f9ba30114e05713856736a4 source=B:eq:intro-epi@cc34a5faed942e1ddb1fb77307609e7939a0112c04d5b3fb49f90db29b316388 -->

* `APosteriori.TrainBatch.loss` (`B:sec9:heldout-loss`). Reading at `0f005307`.
  B:sec9:heldout-loss (body.tex 1858–1861): for the linear and inventory neural studies the
  consistency loss 𝓛 of §6.2 is re-evaluated on one held-out batch (1849–1851); 𝓛 keeps the
  terminal residual of Eπ^plug and replaces its largest mean-square cumulative backward defect by
  the τ⁻¹-weighted sum of local defects (1859–1860). 𝓛 is defined at 1329–1334:
  𝓛 = E|Ŷ_N − g(X̂_N, ρ̂_N)|² + Σᵢ τ⁻¹ E|Ŷ_{i+1} − Ŷᵢ + f̂ᵢτ − ẐᵢΔWᵢ − ∫_E ÛᵢΔÑᵢ|², with f̂ᵢ at the
  same-batch empirical tuple law μ̂ᵢ and g at the same-batch empirical law ρ̂_N (1335–1337), and
  no forward term and no orthogonal martingale. The definition: for a batch of B ≥ 1 particles
  (states, integrands (Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν), and a realised increment map w ↦ I⁽ᵇ⁾ᵢ w per
  particle and step) and a measure μ, `loss` = (1/B) Σ_b (Σ_c ∫ (Y⁽ᵇ⁾_{c,N} − g(X⁽ᵇ⁾_N, ρ̂_N)_c)² dμ
  + (T/N)⁻¹ Σᵢ Σ_c ∫ (ρ⁽ᵇ⁾_{i,c})² dμ), ρ⁽ᵇ⁾_{i,c} = Y_{c,i+1} − Y_{c,i} + (T/N) f(tᵢ, Θ⁽ᵇ⁾ᵢ, μ̂ᵢ)_c
  − I⁽ᵇ⁾ᵢ(Z_{c·,i}, U_{c,i}), μ̂ᵢ and ρ̂_N the empirical laws of the batch, valued in [0, ∞].
  Representation choices: the printed E is the batch average (1/B) Σ_b, the extra ∫ dμ being the
  identity at the Dirac mass of a realised batch (an outer expectation otherwise); the increment
  map is a free field, the paper's z·ΔW + ∫ u dΔÑ when the batch carries its realised increments;
  τ⁻¹ is (ofReal(T/N))⁻¹, ∞ only for T ≤ 0; on the held-out batch the empirical laws are those of
  that batch (the passage does not say which laws the re-evaluation uses). Since the earlier
  reading only the surrounding sentences changed. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.TrainBatch.loss f1f8942aed68ab2e5f2013ce06cc5524 by=claude-auditor source=B:sec9:heldout-loss@e6678d8c1af75acea37223826abbe27ce34950465f9ba30114e05713856736a4 -->

## The definitions that fix the instances of the witnesses, read at `0f005307`

The data-carrying definitions that the witness theorems use to exhibit their instances and that no
statement uses, read by `claude-auditor` against the instance each witness is meant to exhibit.

* `APosteriori.CoupledFBSDEJ.HVecPert.zero`: the vector perturbation data
  `⟨fun _ => HFwdPert.zero, fun _ => HBwdPert.zero⟩`: on every forward coordinate the drift
  defects `χᵢ` and the `H`-valued integrand defects `γᵢ` (which carry the paper's `γᵢ` row and
  `ηᵢ` coordinate) are `0`, and on every backward coordinate the driver defects `φᵢ` and the
  terminal defect `ζ` are `0`: the zero perturbation data of the perturbed scheme (3.3)–(3.4)
  (body.tex:479–493). Used by `sec4_hypotheses` (the witness of Proposition 3.5, Theorems 3.6 and
  4.1, Lemma A.1 and Appendix A.3) for the exact discrete solution of the reported benchmark
  read as the scheme perturbed by zero data, "Proposition 3.5 with zero perturbation data" in
  the proof of Theorem 3.6 (body.tex:526–527). Verdict: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.zero 47ee44e2f7bbace5cd96c55ffe1d5751 by=claude-auditor -->

* `APosteriori.Spec.benchYAbsYCoeffs`: `(benchCoeffs ν 1 ā c̄ Ḡ β₁ β₂ σ₀ h₀).perturb
  (yAbsYPerturbAt T)`, i.e. on `n = m = 1`, `G = 1`: `b = ā m_X(μ) − β₁ y + 1_{t = T/2} y|y|`,
  `σ = σ₀ − β₁ z`, `h = h₀ − β₁ u`, `f = β₂ x + c̄ m_X(μ)`, `g(x, ρ) = x + Ḡ 𝔟(ρ)`, as its
  docstring says (`G⁺G` and `Gᵀ` are the identity at `G = 1`). Used by
  `rem_nodewise_redefine_exceptional_hypotheses`, `rem_nodewise_redefined_hypotheses_hypotheses`
  and `rem_nodewise_choices_model_hypotheses` (claims of Remark 3.2, body.tex:369–396) at the
  reported parameters `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2`, `T = 1`, `ν = δ₀`
  (Table 1) for coefficients that meet Assumptions 2.2–2.5 `dt`-a.e. but fail the interior
  conditions on the nonempty null set `{1/2}`, and that agree with the benchmark off it. The
  `y|y|` modification is a Lean-side example: the manuscript at 0f005307 prints no such system
  (see Findings). Verdict: faithful.
  <!-- def-review: APosteriori.Spec.benchYAbsYCoeffs 87139634b57dc3d6f75de60b8b58fe4d by=claude-auditor -->

* `APosteriori.Spec.yAbsYPerturbAt`: the coefficient system on `n = m = 1` with
  `p_b(t, θ, μ) = 1_{t = T/2} y|y|` (`y = θ.2.1 0`) and `p_σ = p_h = p_f = 0`, `p_g = 0`; through
  `Coeffs.perturb` only its interior part is added, the terminal function of the baseline is
  kept. Used through `benchYAbsYCoeffs` by the three Remark 3.2 witnesses above, and directly in
  the proof of `rem_nodewise_choices_model_hypotheses` (the drifts differ at `t = 1/2`,
  `θ = (0, 1, 0, 0)`), for the `y|y|` drift term at `t = T/2 = 1/2`. Verdict: faithful.
  <!-- def-review: APosteriori.Spec.yAbsYPerturbAt 76d65be687906db7ff971a0af511aec2 by=claude-auditor -->

* `APosteriori.chiInf`: the real function `e ↦ e (1 + (√2/2) cos(π e))` on all of `ℝ`: the
  driving profile `χ_∞(e) = e χ(e)` of §6.1.5 (body.tex:1162), with `χ(e) = 1 + (√2/2) cos(π e)`
  of §6.1.4 (body.tex:1118); only its values on `(0, 1]` matter for `ν_∞`. Used through `h0Inf`
  by `sec8_infmark_integrand_hypotheses` and `sec8_infmark_truncated_scoring_hypotheses`, and in
  the proof of the former, for the jump profile of the infinite-activity benchmark at `Λ = 1`.
  Verdict: faithful.
  <!-- def-review: APosteriori.chiInf 29fbc050c7ff42caf68d55f44485074a by=claude-auditor -->

* `APosteriori.h0Inf`: for `Λ` and `h ∈ ℝⁿ`, the class in `L²(ν_∞; ℝⁿ)` of `e ↦ χ_∞(e) h`, with
  `ν_∞ = nuInf Λ`: the jump field `h₀ χ_∞(e)` of the infinite-activity benchmark (the form
  `h(e) = h₀ χ(e) − β₁ U(e)` of §6.1.4 with `χ_∞` in place of `χ`, body.tex:1118, 1162–1167),
  passed as the `L²` floor `h₀` of `benchCoeffs`; the manuscript's scalar `h₀` is the vector `h`.
  Used by `sec8_infmark_integrand_hypotheses` (`h = 1`) and
  `sec8_infmark_truncated_scoring_hypotheses` (`h = 1/2`, the printed `h₀ = 0.5`, and its
  restriction to `(η, ∞)`), at `Λ = 1`, for the jump floor of §6.1.5 whose exact integrand is
  `A_{i+1} h₀ / (1 + β₁ A_{i+1}) χ_∞`. Verdict: faithful with representation choices (profile
  folded into the `L²` floor; vector `h`).
  <!-- def-review: APosteriori.h0Inf 140908e6a2accc61c6d7bca33b2f685c by=claude-auditor -->

* `APosteriori.gridBrownianSq`: `Ψᵢ(ω) = (ΔWᵢʲ(ω))² − τ` with
  `ΔWᵢʲ = Wʲ_{(i+1)τ} − Wʲ_{iτ}` (`gridDW`), the same `τ` as mesh and as subtracted constant.
  Used by `lem_kw_hypotheses` and `sec3_kw_unique_hypotheses` (at `τ = 1`, `i = 0`, `j = 0`) for a
  non-trivial `R ∈ L²(ℱ_{t₁})` with `E₀[R] = 0` as in Lemma 3.4 (body.tex:446–451), and, through
  `gridBrownianSqMart`, in the proofs of `sec8_Mmode_hypotheses` and `def_Dpi_norm_hypotheses`
  for the M-mode increments `ε(2τ)^{-1/2}((ΔWᵢ⁽¹⁾)² − τ)e₁` of §6.1.1 (body.tex:980–981), taken
  with amplitude `1`. Verdict: faithful.
  <!-- def-review: APosteriori.gridBrownianSq 58e686f20f263f72e5997a5dc51a9687 by=claude-auditor -->

* `APosteriori.largeJumpFeature`: for `Λ`, `η` and `j ∈ ℕ`, the class in `L²(ν_∞)` of
  `1_{(η, ∞)} qⱼ`, `qⱼ(e) = e φⱼ(e)` (`weightedFeature`), the weighted feature restricted to the
  marks above the cutoff (on `ν_∞`, carried by `(0, 1]`, this is `1_{(η, 1]} qⱼ`). Used by
  `sec8_infmark_completion_hypotheses` at `Λ = 1`, `η = 10⁻³`, `j < 4` on the cell `(t₁, t₂]` of
  `N = 20` steps, for the compensated increments `Lⱼ = ∫ 1_{(η,∞)} qⱼ ΔÑ₁` of the explicitly
  simulated marks `e > η` (body.tex:1171–1182) that the Gaussian completion `τ Σ(η)` completes.
  Verdict: faithful.
  <!-- def-review: APosteriori.largeJumpFeature baf1546af2b229d54835c3f73becafc4 by=claude-auditor -->

* `APosteriori.zeroBatch`: the `TrainBatch` over `Ω = PUnit`, `ν = δ₀`, `B = N = n = m = d = 1`
  whose states `X`, `Y`, integrands `Z` and realised increment maps `w ↦ I w` are all `0`: one
  particle at the origin on one step, as its docstring says. Used by
  `sec8_training_bound_hypotheses` (witness of (6.1) and `Eπ^train ≤ max(1, T) 𝓛`, §6.2.1,
  body.tex:1325–1352) with the benchmark at `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 0`,
  `T = 1`, `ξ₀ = 0`, for a forward-simulated training batch of the linear benchmark. The zero map
  is an attainable realised increment there (`ΔW = 0` and one mark in the cell: at `τ = 1`,
  `∫ u dΔÑ = u(0)(ΔN − τ) = 0`). Verdict: faithful.
  <!-- def-review: APosteriori.zeroBatch badcec660b4319f8bde4f1aeaf5934c7 by=claude-auditor -->

* `MVFBSDEJ.WellPosedness.Existence.affineCoeffs`: on `TupleH ν n n d`, `b = −β₁ y`,
  `σ = σ_c − β₁ z`, `h = h_c − β₁ u`, `f = β₂ x`, `g(x, ρ) = x` (defined in the dependency,
  `.lake/packages/MVFBSDEJWellPosedness/MVFBSDEJ/WellPosedness/Existence/AffineExample.lean`):
  Example 5.1(i) of the well-posedness paper, broader than its printed `n = d = 1` and with
  unrestricted reals `β₁, β₂`. Used by `MVFBSDEJ.Acceptance.rem_affine_hypotheses`, the witness
  of `sec2_additive_branch` (claim `B:sec2:rsz-reduction`, body.tex:304–307, citing Remark 2.10
  of the well-posedness paper), at `n = d = 1`, `β₁ = β₂ = 1`, `σ_c = 0`, `h_c = 0`, `ν = δ₀`,
  `G = 1`, `α = 1`, for a `U`-dissipative model on the `β₁ > 0` branch with `ν ≠ 0`. Verdict:
  faithful with representation choices (general `n = m` and `d`; the instance is the printed
  case).
  <!-- retired def-review: MVFBSDEJ.WellPosedness.Existence.affineCoeffs 79b8f5d22ca305705c5f63bf3e931a89 by=claude-auditor -->

* `MVFBSDEJ.WellPosedness.System.Coeffs.addTimeDrift`: for `C` and `φ : ℝ → ℝⁿ`, the
  coefficients with drift `b(t, θ, μ) + φ(t)` and `σ, h, f, g` of `C`, as its docstring says
  (defined in this repository, `APosteriori/TimeDrift.lean`, in the dependency's namespace).
  Used by `lem_freezing_error_hypotheses` with `C` the reported benchmark (`ā = c̄ = Ḡ = 1/5`,
  `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2`, `ν = δ₀`, `T = 1`) and `φ = 1_{[1/2, 1]}(t) e₁`, for a
  coefficient meeting the hypotheses of Lemma B.1 (Assumptions 2.2–2.3, a solution in `𝒮`,
  `ω(τ) ≤ 1 < ∞`, appendices.tex:719–722) that fails Assumption 5.4. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs.addTimeDrift 666b78c0f9712f692963888b5f93a496 by=claude-auditor -->

## Definitions read at `3abc637a`

Each definition whose passage changed at the re-pin to `3abc637a`, or which a statement read at
that revision depends on and which changed or is new, is read by `claude-auditor` against the object
the passages define or use, in the two rounds of readings of that revision (`rereads.md`,
"Readings at `3abc637a`"); a definition read in both rounds carries its second reading.
`Convention31`, whose hash is unchanged, is read again against the convention as `3abc637a` prints
it. The passage of `B:sec3:Spi` was trimmed to lines 391–409 after the first-round readings of
`HVecCand` and `HVecCand.Dpi`, which read lines 391–413; the markers record the digest of the
passage as pinned.

* `APosteriori.CoupledFBSDEJ.HVecCand` (`B:sec3:Spi`). Reading at `3abc637a`. B:sec3:Spi (body.tex
  391–413): S²(π; ℝʲ) is the ℱ_{tᵢ}-adapted (Vᵢ)_{i≤N} with max_{0≤i≤N} E|Vᵢ|² < ∞; H²_W(π), H²_N(π)
  are the ℱ_{tᵢ}-adapted (Zᵢ)_{i<N} in ℝ^{m×d} and (Uᵢ)_{i<N} in L²(ν; ℝᵐ) with ∑_{i=0}^{N−1} τ
  E|·|² < ∞; M²(π) is the M ∈ S²(π; ℝᵐ) admissible in the sense of Definition 3.3 (lines 381–387:
  adapted, square integrable, M₀ = 0, Eᵢ[ΔMᵢ] = 0, Eᵢ[ΔMᵢ ΔWᵢᵀ] = 0, Eᵢ[ΔMᵢ (∫ a ΔÑᵢ)ᵀ] = 0 for
  every square-integrable ℱ_{tᵢ}-measurable L²(ν)-integrand a); 𝒮_π is the product, with squared
  norm max E|Xᵢ|² + max E|Yᵢ|² + ∑ τ(E|Zᵢ|²_F + E‖Uᵢ‖²) + max E|Mᵢ|²; the closing display asserts
  max_{0≤i≤N} E|Mᵢ|² = E|M_N|² on M²(π). ℱ is the standing basis of §2.1 (usual augmentation of W, N
  and an independent ℱ₀). `HVecCand D n m` is a structure over abstract grid drivers D: X : Fin n →
  Fin (N+1) → Ω → ℝ, Y : Fin m → Fin (N+1) → Ω → ℝ, Z : Fin m → Fin N → Ω → H, M : Fin m → Fin (N+1)
  → Ω → ℝ, each MemLp 2 and strongly measurable for the node σ-algebra D.ℱ i (Zᵢ for the left node),
  M₀ = 0 a.e., E[M_{i+1} − Mᵢ | ℱᵢ] = 0 a.e., and ⟪Iᵢ U, M_{i+1} − Mᵢ⟫_{L²} = 0 for every U ∈ L²(ℱᵢ;
  H). At D = levyL2GridDriversEnl (node σ-algebras enlJoint at iτ, H = ℝᵈ ⊕₂ L²(ν), Iᵢ(z, u) =
  z·ΔWᵢ + ∫ u ΔÑᵢ extended to ℱ_{tᵢ}-measurable integrands) the c-th integrand is (row c of Zᵢ,
  coordinate c of Uᵢ); on finitely many nodes, finite second moment at each node is the max/sum
  finiteness; and the martingale and orthogonality fields are Definition 3.3 for square-integrable M
  (the step is local, so unconditional orthogonality to every Iᵢ U with U ℱ_{tᵢ}-measurable is the
  conditional identities; `isAdmissible_iff`). So `HVecCand` at those drivers is 𝒮_π. Representation
  choices: coordinatewise storage; (Z, U) paired per backward coordinate; admissibility in its
  unconditional-orthogonality form; strong measurability for the augmented node σ-algebras (Uᵢ
  strongly measurable as an L²(ν)-valued variable); abstract drivers whose instance is the
  enlarged-basis grid with τ = T/N; no norm of a single candidate (only the norm of a difference,
  `HVecCand.Dpi`). The closing assertion max E|Mᵢ|² = E|M_N|² is not carried by the claim's
  definition clause (see Findings). Since `0f005307` the index ranges are written out, "M₀ = 0" left
  the set-builder of M²(π) (it is inside Definition 3.3) and "martingality gives" was dropped from
  the closing identity, now displayed; the object is unchanged. Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand 02853f9d3b6e75680000000000000000 by=claude-auditor source=B:sec3:Spi@8e0a5777442f3ca8a5a3d047c5fda37a669078ef89c832c3e815ec6ceec31e97 -->

* `APosteriori.CoupledFBSDEJ.HVecCand.Dpi` (`B:eq:Dpi`, `B:sec3:Spi`). Reading at `3abc637a`.
  B:eq:Dpi (body.tex 23–46): on the uniform grid tᵢ = iτ, τ = T/N, with Θ^π the exact solution of
  the Euler scheme (M^π the orthogonal-martingale term of the discrete Kunita–Watanabe
  decomposition) and Θ̂ "a square-integrable adapted candidate", Dπ := max_{0≤i≤N} E|X̂ᵢ − X^πᵢ|² +
  max_{0≤i≤N} E|Ŷᵢ − Y^πᵢ|² + ∑_{i=0}^{N−1} τ(E|Ẑᵢ − Z^πᵢ|²_F + E‖Ûᵢ − U^πᵢ‖²_{L²(ν)}) + E|M̂_N −
  M^π_N|². B:sec3:Spi (391–413) gives the squared 𝒮_π norm, whose martingale term is max E|Mᵢ|²,
  equal to E|M_N|² on M²(π). `Dpi Θ Θ'` is the sup' over k ∈ Fin (N+1) of ∑ₐ ∫(X_{a,k} − X'_{a,k})²,
  the same for Y, plus ∑_{i : Fin N} D.τ ∑_c ∫‖Z_{c,i} − Z'_{c,i}‖²_H, plus ∑_c ∫(M_{c,N} −
  M'_{c,N})². At H = ℝᵈ ⊕₂ L²(ν) the integrand term is E|δZᵢ|²_F + E‖δUᵢ‖²_{L²(ν;ℝᵐ)}
  (`Dpi_eq_fst_add_snd`). The paper's Dπ is `Dpi Θ̂ Θπ.cand` with Θπ an exact discrete solution;
  against B:sec3:Spi it is ‖Θ − Θ'‖²_{𝒮_π} with the martingale term in terminal form (admissibility
  is linear, so δM ∈ M²(π)); the max form is the separate clause `def_Dpi_norm` (B:sec3:Dpi-norm).
  Representation choices: a function of two candidates, the exact solution supplied by the
  statements; domain `HVecCand`, i.e. candidates in 𝒮_π with admissible M̂ and M̂₀ = 0 — the intro
  sentence at this revision says only "square-integrable adapted candidate" (at `0f005307` it added
  "with an admissible orthogonal-martingale component M̂"), so the 𝒮_π domain is read from §3 (lines
  501–504 and 531–532, Dπ = ‖Θ̂ − Θ^π‖²_{𝒮_π}), as the scope note says; the weight is D.τ (T/N at
  `levyL2GridDriversEnl`); squared Euclidean norms are coordinate sums; every square is integrable
  by the MemLp fields, so no junk value. Docstring "((1.2))" is the right number. Verdict: faithful
  with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Dpi 6bf4d69a3da6b15ac324193278c37387 by=claude-auditor source=B:sec3:Spi@8e0a5777442f3ca8a5a3d047c5fda37a669078ef89c832c3e815ec6ceec31e97 source=B:eq:Dpi@67990ae40ad5c7e58dd83f7edea3333704d1d485902866a8ae60c29cb5ffbfc5 -->

* `APosteriori.CoupledFBSDEJ.HVecCand.Epi` (`B:def:Epi`, `B:eq:intro-epi`,
  `B:sec3:candidate-evaluation`, `B:sec9:heldout-loss`). Reading at `3abc637a`. B:def:Epi (body.tex
  510–522, Definition 3.7): r₀ˣ = X̂₀ − ξ₀, r_Tʸ = Ŷ_N − g(X̂_N, Law X̂_N), Cᵢˣ = X̂_{i+1} − X̂₀ −
  ∑_{j=0}^{i}(b̂ⱼτ + σ̂ⱼΔWⱼ + ∫ĥⱼΔÑⱼ), Cᵢʸ = Ŷ_{i+1} − Ŷ₀ + ∑_{j=0}^{i}(f̂ⱼτ − ẐⱼΔWⱼ − ∫ÛⱼΔÑⱼ) −
  M̂_{i+1}, and Eπ = E|r₀ˣ|² + E|r_Tʸ|² + max_{0≤i≤N−1}E|Cᵢˣ|² + max_{0≤i≤N−1}E|Cᵢʸ|².
  B:sec3:candidate-evaluation (501–508): Eπ is defined for any Θ̂ ∈ 𝒮_π, which need not satisfy
  (3.1)–(3.2), with b̂ᵢ, σ̂ᵢ, ĥᵢ, f̂ᵢ evaluated along Θ̂ at its own law μ̂ᵢ = Law(X̂ᵢ, Ŷᵢ, Ẑᵢ, Ûᵢ)
  (at the node tᵢ, Convention 3.1). B:eq:intro-epi (48–54): the same four terms with max_{i<N}, Cˣ
  and Cʸ the accumulated defects in the forward and backward equations. B:sec9:heldout-loss
  (1828–1831): the own-law Eπ also detects forward defects. `Epi C T ξ₀` is ∑ₐ∫(X_{a,0} − ξ₀ₐ)² +
  ∑_c∫(Y_{c,N} − g(X_N, Law X_N)_c)² + the sup' over i ∈ Fin N of ∑ₐ∫(resX i a)² and of ∑_c∫(resY i
  c)², with resX i a = X_{a,i+1} − X_{a,0} − ∑_{j≤i}(τ b_{a,j} + Iⱼ(σ_{a·}, h_a)ⱼ) and resY i c =
  Y_{c,i+1} − Y_{c,0} + ∑_{j≤i}(τ f_{c,j} − Iⱼ Z_{c,j}) − M_{c,i+1} (`cum … i.succ` sums j ≤ i);
  `evalB`/`evalS`/`evalF` read C at gridPt T N j = jT/N, at the node state (Xⱼ, Yⱼ, Zⱼ, Uⱼ) and at
  its `lawP2`, the image law since the node state is square integrable; g is read at X_N and its
  law. There is no scheme hypothesis on Θ, and the forward terms r₀ˣ, Cˣ are at the candidate's own
  (exact) laws, which is what line 1831 restates. Representation choices: coordinate sums for
  squared norms; the candidate in `HVecCand` (𝒮_π); node times from (T, N) and weight D.τ, equal
  when D = `levyL2GridDriversEnl` with τ = T/N as in every statement; ξ₀ a free function; junk
  values (`D.incr` is 0 for a non-adapted or non-L² evaluation, ∫ of a non-integrable square is 0)
  unreachable under the joint Borel measurability of §2.2 and Assumptions 2.2–2.3, which make the
  evaluations adapted and square integrable. Since `0f005307` Definition 3.7 is renamed ("A
  posteriori estimator", "the a posteriori estimator is") and §3.3 became §3.2; the formula and the
  other three passages are unchanged. Docstring "(Definition 3.7)" is the right number. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi a7f7ee61e5ea851a63d6b8aed4cc89c4 by=claude-auditor source=B:def:Epi@929f6767b47bc647123b4aa587c8a1ff71d66e3d0004f5fb4a3f186b0b05fa58 source=B:sec3:candidate-evaluation@9d4b0581dcf51753e9587f2e5888190f7c24ea286dd83154d1765399d618d6c4 source=B:sec9:heldout-loss@e6678d8c1af75acea37223826abbe27ce34950465f9ba30114e05713856736a4 source=B:eq:intro-epi@cc34a5faed942e1ddb1fb77307609e7939a0112c04d5b3fb49f90db29b316388 -->

* `APosteriori.CoupledFBSDEJ.HVecPert` (`B:sec3:perturbation-norm`). Reading at `3abc637a`.
  B:sec3:perturbation-norm (body.tex 466–470): "Write δXᵢ := X^πᵢ − X′ᵢ, with analogous notation for
  the remaining components and coefficient differences", and 𝒫 := ∑_{i=0}^{N−1} τ E[|χᵢ|² +
  |γᵢ|²_F + ‖ηᵢ‖²_{L²(ν)} + |φᵢ|²]. The data are those of lines 446–452: square-integrable
  ℱ_{tᵢ}-measurable χᵢ ∈ ℝⁿ, γᵢ ∈ ℝ^{n×d}, ηᵢ ∈ L²(ν; ℝⁿ), φᵢ ∈ ℝᵐ, and ζ ∈ L²(Ω, ℱ_T; ℝᵐ).
  `HVecPert D n m` holds, per forward coordinate, an `HFwdPert` (χ : Fin N → Ω → ℝ and γ : Fin N → Ω
  → H, MemLp 2, strongly measurable for D.ℱ i) and, per backward coordinate, an `HBwdPert` (φ : Fin
  N → Ω → ℝ, MemLp 2, D.ℱ i-measurable; ζ : Ω → ℝ, MemLp 2, D.ℱ N-measurable). At
  `levyL2GridDriversEnl` D.ℱ N is the enlarged σ-algebra at Nτ = T and γ_{a,i} = (row a of γᵢ,
  coordinate a of ηᵢ) ∈ ℝᵈ ⊕₂ L²(ν). So `HVecPert` is exactly the data of 446–452. The δ sentence is
  notation that `HVecPert` does not carry; it enters the statements as the argument order of `Dpi`,
  which is symmetric. Representation choices: coordinatewise storage, the isometric (γ, η) pairing,
  generic drivers, steps indexed by Fin N. Since `0f005307` the data are introduced before the
  perturbed solution ("Let … be square-integrable ℱ_{tᵢ}-measurable perturbations, and let ζ … be a
  terminal perturbation"), and the δ sentence reads "analogous notation" and "Define 𝒫"; the content
  is unchanged. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert 02853f9d3b6e75680000000000000000 by=claude-auditor source=B:sec3:perturbation-norm@3f28c61d07e130d1fae6c6c0a5fdc34fd8127fe902c5a50d7a9c8de2fe457f9f -->

* `APosteriori.CoupledFBSDEJ.HVecPert.normSq` (`B:sec3:perturbation-norm`). Reading at `3abc637a`.
  B:sec3:perturbation-norm (body.tex 467–470) defines 𝒫 = ∑_{i=0}^{N−1} τ E[|χᵢ|² + |γᵢ|²_F +
  ‖ηᵢ‖²_{L²(ν)} + |φᵢ|²], with no terminal term. `normSq` is ∑_{i : Fin N} D.τ · pnode i, pnode i =
  ∑ₐ ‖χ_{a,i}‖²_{L²(P)} + ∑ₐ E‖γ_{a,i}‖²_H + ∑_c ‖φ_{c,i}‖²_{L²(P)}; at H = ℝᵈ ⊕₂ L²(ν) the middle
  term is E[|γᵢ|²_F + ‖ηᵢ‖²_{L²(ν;ℝⁿ)}], and D.τ = τ. Every datum is MemLp 2, so no expectation
  takes a junk value; ζ is left out, as printed (the statements add E|ζ|² beside 𝒫). The formula is
  unchanged since `0f005307` (only "We measure … by their squared discrete L²-in-time norm" became
  "Define"). Verdict: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.normSq dc32d8221309754395e6b68b800d9f68 by=claude-auditor source=B:sec3:perturbation-norm@3f28c61d07e130d1fae6c6c0a5fdc34fd8127fe902c5a50d7a9c8de2fe457f9f -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.Follows` (`B:eq:dbwd`, `B:eq:dfwd`, `B:eq:pbwd`,
  `B:eq:pfwd`). Reading at `3abc637a`. B:eq:dfwd and B:eq:dbwd (body.tex 313–335): along the
  discrete solution the coefficients are evaluated at the grid nodes, μ^πᵢ = Law(X^πᵢ, Y^πᵢ, Z^πᵢ,
  U^πᵢ), ψᵢ = ψ(tᵢ, X^πᵢ, Y^πᵢ, Z^πᵢ, U^πᵢ, μ^πᵢ) for ψ ∈ {b, σ, f}, hᵢ(e) likewise, and the
  terminal value is g(X^π_N, Law X^π_N). B:eq:pfwd and B:eq:pbwd (446–465): the perturbed solution
  Θ′ ∈ 𝒮_π is evaluated at μ′ᵢ = Law(X′ᵢ, Y′ᵢ, Z′ᵢ, U′ᵢ), ψ′ᵢ and h′ᵢ(e) at (tᵢ, Θ′ᵢ, μ′ᵢ), and its
  terminal value is g(X′_N, Law X′_N) + ζ. `Follows C T` asks the tuple's coefficient fields to
  equal, for every node i < N and coordinate, `evalB` (b at gridPt T N i, the node state and its
  `lawP2`), `evalS` ((row a of σ, coordinate a of h) at the same arguments), `evalF`, and, for the
  terminal field, `evalG` = g(X_N, Law X_N). Applied to Θ^π it is the evaluation of (3.1)–(3.2);
  applied to Θ′ it is that of (3.3)–(3.4), the terminal ζ being added by `IsPerturbedScheme`.
  Representation choices: coordinatewise fields through `integrandCoordEquiv`; equality of functions
  everywhere rather than a.s.; T a parameter, matched to the drivers' τ = T/N in every statement;
  the law as `lawP2` of the square-integrable node state; pointwise coefficient representatives
  evaluated at the nodes, as Convention 3.1 fixes. Since `0f005307` the perturbed evaluation is
  displayed (μ′ᵢ, ψ′ᵢ, h′ᵢ) before the perturbed scheme; the evaluations are the same. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Follows f3cf380e467350bf0000000000000000 by=claude-auditor source=B:eq:dfwd@f0bc99a2bf86734c8e4e5a2e67c1f07eabe83a10065237b69d61587fe9d4a35e source=B:eq:dbwd@f0bc99a2bf86734c8e4e5a2e67c1f07eabe83a10065237b69d61587fe9d4a35e source=B:eq:pfwd@05a2df825df247f067b42fa70502f87deb90c59a40b0dd4941872fbc43effeb8 source=B:eq:pbwd@05a2df825df247f067b42fa70502f87deb90c59a40b0dd4941872fbc43effeb8 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme` (`B:eq:pbwd`, `B:eq:pfwd`). Reading at
  `3abc637a`. B:eq:pfwd and B:eq:pbwd (body.tex 446–465): given the data of 446–452, a perturbed
  discrete solution Θ′ = (X′, Y′, Z′, U′, M′) ∈ 𝒮_π, evaluated at its own law, satisfies at each
  grid step ΔX′ᵢ = b′ᵢτ + σ′ᵢΔWᵢ + ∫h′ᵢΔÑᵢ + χᵢτ + γᵢΔWᵢ + ∫ηᵢΔÑᵢ and ΔY′ᵢ = −f′ᵢτ + Z′ᵢΔWᵢ +
  ∫U′ᵢΔÑᵢ + ΔM′ᵢ + φᵢτ, with Y′_N = g(X′_N, Law X′_N) + ζ; no initial condition is imposed.
  `IsPerturbedScheme Θ' pert` asks every forward coordinate a to satisfy X_{i+1} = Xᵢ + τ(bᵢ + χᵢ) +
  Iᵢ(sᵢ + γᵢ) a.e., and every backward coordinate c to satisfy Y_{i+1} = Yᵢ − τ(fᵢ − φᵢ) + Iᵢ Zᵢ +
  (M_{i+1} − Mᵢ) a.e. and Y_N = g + ζ a.e., for all i : Fin N. With Iᵢ linear and sᵢ + γᵢ =
  (σ′_{a·} + γ_{a·}, h′_a + η_a), this is the printed vector scheme coordinatewise; Θ′ : HVecTuple
  carries 𝒮_π membership (admissible M′); `Follows` (assumed beside it in the statements) ties b, s,
  f, g to the own-law evaluation. Representation choices: a conjunction of coordinate relations;
  increments through a.e.-equal ℱ_{t_{i+1}}-measurable representatives; the data's measurability
  carried by `HVecPert`. Since `0f005307` the passage is reordered (data, then the evaluation
  display, then "satisfies, at each grid step"); the relations are unchanged. Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme 27273a8711f3bddb0000000000000000 by=claude-auditor source=B:eq:pfwd@05a2df825df247f067b42fa70502f87deb90c59a40b0dd4941872fbc43effeb8 source=B:eq:pbwd@05a2df825df247f067b42fa70502f87deb90c59a40b0dd4941872fbc43effeb8 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme` (`B:eq:dbwd`, `B:eq:dfwd`). Reading at `3abc637a`.
  B:eq:dfwd and B:eq:dbwd (body.tex 313–335): for i = 0, …, N−1 the exact Euler solution satisfies
  ΔX^πᵢ = bᵢτ + σᵢΔWᵢ + ∫hᵢΔÑᵢ with X^π₀ = ξ₀, and ΔY^πᵢ = −fᵢτ + Z^πᵢΔWᵢ + ∫U^πᵢΔÑᵢ + ΔM^πᵢ with
  Y^π_N = g(X^π_N, Law X^π_N), the coefficients evaluated at the nodes along the solution at its own
  law. `IsScheme` asks every forward coordinate to satisfy X_{i+1} = Xᵢ + τbᵢ + Iᵢ sᵢ a.e. and every
  backward coordinate to satisfy Y_{i+1} = Yᵢ − τfᵢ + Iᵢ Zᵢ + (M_{i+1} − Mᵢ) a.e. and Y_N = g a.e.,
  for all i : Fin N, with the tuple's own coefficient fields. That is the relational part of
  (3.1)–(3.2): X₀ = ξ₀ and the identification of the fields with the coefficients (`Follows`) are
  not in `IsScheme`, and `DiscreteSolution`, the proposition meaning "exact discrete solution", adds
  both; the docstring claims neither. Representation choices: coordinate relations; increments
  through a.e.-equal representatives; the terminal condition through the g field. Since `0f005307`
  the preamble is shortened ("The exact Euler solution satisfies"); the relations are unchanged.
  Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme 87fe96b42e7ea1640000000000000000 by=claude-auditor source=B:eq:dfwd@f0bc99a2bf86734c8e4e5a2e67c1f07eabe83a10065237b69d61587fe9d4a35e source=B:eq:dbwd@f0bc99a2bf86734c8e4e5a2e67c1f07eabe83a10065237b69d61587fe9d4a35e -->

* `APosteriori.IsAdmissible` (`B:def:incr-adm`). Reading at `3abc637a`. B:def:incr-adm (body.tex
  374–388, Definition 3.3): with ΔWᵢ = W_{t_{i+1}} − W_{tᵢ}, ΔÑᵢ(de) = Ñ((tᵢ, t_{i+1}], de) and
  Eᵢ = E[· | ℱ_{tᵢ}] on the uniform grid (313–316) and the basis of §2.1, "an adapted
  square-integrable process M = (Mᵢ)_{i=0}^N with M₀ = 0 is admissible if, at each grid step and
  for every square-integrable ℱ_{tᵢ}-measurable L²(ν)-integrand a of compatible dimension,
  Eᵢ[ΔMᵢ] = 0, Eᵢ[ΔMᵢΔWᵢᵀ] = 0, Eᵢ[ΔMᵢ(∫_E a ΔÑᵢ)ᵀ] = 0"; 𝕄²(π) (397) is the class of such M.
  `IsAdmissible D h𝒢₀ hind₀ hτ M`, for a scalar M : Fin (n+1) → Ω → ℝ on n steps of size τ, has
  four fields: memLp (each Mᵢ ∈ L²), adapted (each Mᵢ strongly measurable for enlJoint 𝒢₀ D at
  iτ), zero (M₀ = 0 a.s.) and incr (for each i : Fin n, IsAdmissibleIncr at step i of
  M_{i+1} − Mᵢ: square integrable, measurable at (i+1)τ, Eᵢ-centred, and Eᵢ-orthogonal to each
  ΔWᵢʲ and to ∫a ΔÑᵢ for every square-integrable a : Ω → L²(ν; ℝ) measurable at iτ). The object is
  Definition 3.3's class of admissible processes, coordinatewise. Representation choices: scalar
  coordinates (an ℝᵐ-valued M is admissible iff each coordinate is: the matrix identities hold iff
  each entry does, and an a of dimension k contributes its k scalar coordinates); the grid as τ > 0
  with n steps (τ = T/N in use); "adapted" to the node σ-algebras of the enlarged filtration (the
  usual augmentation of §2.1); M₀ = 0 a.s.; the identities a.s.; ∫a ΔÑᵢ for random a as the
  L²-extended cell increment (gridJump; `gridJump_indicator_ae_eq` for indicator a). The
  integrability and measurability fields inside incr repeat what memLp and adapted give. Finding
  that prompted the change (g2: neither adaptedness nor square integrability, so the predicate held
  of processes the definition excludes; docstring "an admissible orthogonal martingale" overstating
  the term): resolved; both fields are added, as that reading proposed, and the docstring now reads
  "An admissible process (Definition 3.3): M is square integrable and adapted to the node
  σ-algebras, M₀ = 0, and every increment Mᵢ₊₁ − Mᵢ is admissible", which is the term. No
  proposition in `APosteriori/PaperSpec` uses `IsAdmissible`; the candidate space reads Definition
  3.3 through its own fields, equivalent by `isAdmissible_iff`. The module docstring of
  `APosteriori/Def33.lean` still describes the predicate as it was (Findings). Since `0f005307`
  Definition 3.3 no longer prints the conditional increment identities and "for every i" became "at
  each grid step"; the admissibility conditions are unchanged. Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.IsAdmissible e658e66fff524a440000000000000000 by=claude-auditor source=B:def:incr-adm@387c4464741c1ecb38dc0014569f8e47ea4b875a88679608512d3d18b733dbb7 -->

* `APosteriori.IsAdmissible.mk` (`B:def:incr-adm`, as the constructor of
  `APosteriori.IsAdmissible`). Reading at `3abc637a`. The constructor takes memLp (∀ i, Mᵢ ∈ L²),
  adapted (∀ i, Mᵢ strongly measurable at iτ), zero (M₀ = 0 a.s.) and incr (∀ i : Fin n,
  IsAdmissibleIncr at step i of M_{i+1} − Mᵢ) and returns `IsAdmissible D h𝒢₀ hind₀ hτ M`; read
  with the structure above against Definition 3.3 (body.tex 374–388), its arguments are exactly the
  definition's requirements (adapted, square integrable, M₀ = 0, the three conditional identities
  at each step), so it builds admissibility certificates exactly for the processes the definition
  admits. Finding that prompted the change (g2: the constructor asked neither adaptedness nor
  square integrability): resolved. Verdict: faithful with representation choices (those of
  `APosteriori.IsAdmissible`).
  <!-- def-review: APosteriori.IsAdmissible.mk d8c1044b52e8835d0000000000000000 by=claude-auditor -->

* `APosteriori.IsAdmissibleIncr` (`B:def:incr-adm`). Reading at `3abc637a`. B:def:incr-adm
  (body.tex 374–388): the per-step identities Eᵢ[ΔMᵢ] = 0, Eᵢ[ΔMᵢΔWᵢᵀ] = 0, Eᵢ[ΔMᵢ(∫a ΔÑᵢ)ᵀ] = 0
  for every square-integrable ℱ_{tᵢ}-measurable L²(ν)-integrand a, imposed on the increments of an
  adapted square-integrable M, hence on ΔMᵢ ∈ L²(Ω, ℱ_{t_{i+1}}); Lemma 3.4 (body.tex 429:
  "ΔM ∈ L²(Ω, ℱ_{t_{i+1}}; ℝᵐ) is admissible") and the witness after it (438–443, "a nonzero
  admissible increment") use the word for one increment in this sense. `IsAdmissibleIncr i ΔM`
  has five fields: memLp (ΔM ∈ L²), stronglyMeasurable (for enlJoint 𝒢₀ D at (i+1)τ),
  condExp_eq_zero (Eᵢ[ΔM] = 0 a.s.), condExp_mul_gridDW (Eᵢ[ΔM ΔWᵢʲ] = 0 a.s. for each j) and
  condExp_mul_gridJump (Eᵢ[ΔM ∫a ΔÑᵢ] = 0 a.s. for every a : Ω → L²(ν; ℝ), MemLp 2 and strongly
  measurable at iτ). The object: ΔM is an admissible increment at step i exactly when it is the
  i-th increment of an admissible process (take M_k = 0 for k ≤ i and M_k = ΔM for k > i;
  conversely every increment of an `IsAdmissible` process is `IsAdmissibleIncr`). Representation
  choices: scalar coordinates (as for `IsAdmissible`), the identities a.s., the L²-extended
  ∫a ΔÑᵢ, the grid as τ and the step index. Finding that prompted the change (g2: no square
  integrability and no ℱ_{t_{i+1}}-measurability, so that e.g. the non-integrable 1/|ΔWᵢ¹| met all
  three identities through Lean's convention E[f | ·] = 0 for non-integrable f): resolved; both
  fields are added, the conditional expectations are now of integrable functions, and the
  predicate is Lemma 3.4's "ΔM ∈ L²(Ω, ℱ_{t_{i+1}}) admissible". The docstring matches the term.
  Its uses: IsKWDecomp (lem_kw), which repeats the two fields, and sec3_orthogonal_witness, which
  through this predicate now asserts the ℱ_{t_{i+1}}-measurability of its witness. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.IsAdmissibleIncr 58d7444b5c5e20bf0000000000000000 by=claude-auditor source=B:def:incr-adm@387c4464741c1ecb38dc0014569f8e47ea4b875a88679608512d3d18b733dbb7 -->

* `APosteriori.IsAdmissibleIncr.mk` (`B:def:incr-adm`, as the constructor of
  `APosteriori.IsAdmissibleIncr`). Reading at `3abc637a`. The constructor takes memLp,
  stronglyMeasurable (at (i+1)τ), condExp_eq_zero, condExp_mul_gridDW (every j) and
  condExp_mul_gridJump (every square-integrable a measurable at iτ) and returns
  `IsAdmissibleIncr D h𝒢₀ hind₀ hτ i ΔM`; read with the structure above against Definition 3.3 and
  Lemma 3.4 (body.tex 374–388, 429), its arguments are exactly the domain ΔM ∈ L²(Ω, ℱ_{t_{i+1}})
  and the three printed identities. Finding that prompted the change (g2, as for the structure):
  resolved. Verdict: faithful with representation choices (those of
  `APosteriori.IsAdmissibleIncr`).
  <!-- def-review: APosteriori.IsAdmissibleIncr.mk 03e80c5646db2e810000000000000000 by=claude-auditor -->

* `APosteriori.PaperSpec.ContinuousSolution` (`B:eq:mvfbsdej`, `B:sec2:solution-class`). Reading at
  `3abc637a`. B:eq:mvfbsdej (body.tex 8–21): system (1.1) driven by W and the independent
  compensated Ñ of σ-finite intensity dt ν(de), with b, σ, f at (Θ_s, μ_s), h at (Θ_s⁻, μ_s⁻) and
  the terminal value g(X_T, Law(X_T)), as read for SolutionSEnl. B:sec2:solution-class (body.tex
  185–197): a solution of (1.1) satisfies the equations and lies in 𝒮. The definition:
  ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U is ∃ γ, SolutionSEnl D h𝒢₀ hind₀ T C (the
  coordinates of ξ₀) X Y Z U γ. Representation choices: those of SolutionSEnl; the representative of
  the jump coefficient existential — two jointly measurable representatives satisfying jump_rep
  agree dP ⊗ ds ⊗ ν-a.e., so their compensated integrals agree a.s. and the ∃ adds no freedom; ξ₀ :
  Ω → ℝⁿ unconstrained, its F₀-measurability and square integrability being Assumption 2.2 rather
  than part of the solution notion. Neither broader nor narrower under the standing assumptions.
  Verdict: faithful with representation choices. What changed: as for SolutionSEnl; the verdict
  stands.
  <!-- def-review: APosteriori.PaperSpec.ContinuousSolution 3220c6ff72b9eb824e24c66c984ccbe2 by=claude-auditor source=B:sec2:solution-class@77412f9456a3182c733bf1a794b9b604d7c1770d3a684ce0a1f3026d1c945c4d source=B:eq:mvfbsdej@874d28d8527c19cf1587050283560e38df7c03f89fed8b6b25d587beca16d030 -->

* `APosteriori.PaperSpec.DiscreteSolution` (`B:eq:dbwd`, `B:eq:dfwd`). Reading at `3abc637a`.
  B:eq:dfwd and B:eq:dbwd (body.tex 313–335): the grid π = {tᵢ = iτ}_{i=0}^N, τ = T/N; Θ^π the exact
  discrete solution; for i = 0, …, N−1, (3.1) ΔX^πᵢ = bᵢτ + σᵢΔWᵢ + ∫hᵢΔÑᵢ, X^π₀ = ξ₀, and (3.2)
  ΔY^πᵢ = −fᵢτ + Z^πᵢΔWᵢ + ∫U^πᵢΔÑᵢ + ΔM^πᵢ, Y^π_N = g(X^π_N, Law X^π_N), with ψᵢ, hᵢ at (tᵢ, X^πᵢ,
  Y^πᵢ, Z^πᵢ, U^πᵢ, μ^πᵢ), μ^πᵢ the law of the node tuple.
  `DiscreteSolution D h𝒢₀ hind₀ T N hτ C ξ₀ Θ` (N ≥ 1, hτ : 0 < T/N) is, for Θ an `HVecTuple` over
  `levyL2GridDriversEnl … hτ N`, `Θ.IsScheme ∧ Θ.Follows C T ∧ ∀ a, X_{a,0} = ξ₀ₐ a.s.`: the Euler
  relations on every coordinate, the coefficient fields equal to C at gridPt T N i (= iτ), the node
  state and its law (g at X_N and its law), and the initial condition. Θ : HVecTuple puts Θ^π in 𝒮_π
  (adapted, square integrable, admissible M^π). At this revision the §3 preamble no longer says that
  M^π is the Kunita–Watanabe orthogonal martingale (0f005307 said so, and that (Z^πᵢ, U^πᵢ, ΔM^πᵢ)
  is the KW decomposition of ΔY^πᵢ + fᵢτ by Lemma 3.4); the 𝒮_π reading now comes from Theorem 3.6
  (lines 489–493, "a unique solution Θ^π ∈ 𝒮_π") and the intro (lines 31–32), and it is needed:
  without admissible M^π, (3.2) would not determine (Z^π, U^π, M^π). Representation choices:
  coordinatewise halves; coefficient values tied by `Follows`; unconditional orthogonality of ΔM
  (equivalent to Definition 3.3 for square-integrable M); a.s. relations; ξ₀ a free function (forced
  a.e. equal to an ℱ₀-measurable L² variable by the X₀ fields). The docstring (initial and terminal
  conditions explicit) matches the term. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.DiscreteSolution 519db5cc57109103c5cbb4ad21be4b05 by=claude-auditor source=B:eq:dfwd@f0bc99a2bf86734c8e4e5a2e67c1f07eabe83a10065237b69d61587fe9d4a35e source=B:eq:dbwd@f0bc99a2bf86734c8e4e5a2e67c1f07eabe83a10065237b69d61587fe9d4a35e -->

* `APosteriori.PaperSpec.GridWPAt` (definition; used by `lem_contstep`: `B:lem:contstep`,
  `B:app:wp`). Reading at `3abc637a`. The object is "E_λ is well-posed in 𝒮_π for every
  square-integrable adapted source" (Lemma A.1, 567–568; "with sources", 613–616). Well-posed
  means a unique solution in 𝒮_π (Theorem 3.6, 489–494; 576–577, 612) of the scheme
  (3.1)–(3.2), with the source in the perturbation slots of (3.3)–(3.4) and initial value the
  datum.
  The definition: for every s ∈ `HVecPert` there is a tuple Θ (`HVecTuple`) such that
  - Θ.Solves C T s holds and X₀ = ξ a.s.;
  - every Θ′ that solves the same scheme with X′₀ = ξ a.s. has Dπ(Θ, Θ′) = 0.
  Its terms:
  - `HVecPert` consists of χᵢ, γᵢ, φᵢ square integrable and ℱ_{tᵢ}-measurable and ζ square
    integrable and ℱ_T-measurable. At the Lévy driver, row a of γᵢ is the pair (γᵢ, ηᵢ).
  - A tuple (`HVecTuple`) is an element of 𝒮_π: square-integrable adapted states and integrands,
    and M admissible with M₀ = 0.
  - Θ.Solves C T s is ΔX = (b + χ)τ + Iᵢ(S + γ), where S is the forward integrand (σ, h)
    evaluated along the node states at their laws; ΔY = −(f − φ)τ + IᵢZ + ΔM; Y_N = g + ζ.
  Representation choices:
  - Uniqueness is Dπ = 0: a.s. equality of X_k, Y_k (k ≤ N), Z_i, U_i (i < N) and M_N, and so
    of every M_k, by admissibility of the difference.
  - The coefficient-value fields stored in a tuple are idle: Solves reads C along the state.
  - Solves asks the evaluated forward integrand to have a square-integrable ℱ_{tᵢ}-measurable
    version. Under the joint Borel and node Lipschitz hypotheses in force where it is used, this
    is automatic.
  - Nothing is required of ξ itself; `lem_contstep` adds L² and ℱ₀-measurability.
  Verdict: faithful with representation choices. This is new since the earlier reading: it
  replaces the all-data `GridWP` in `lem_contstep`, and `GridWP` remains. The docstring matches
  the term.
  <!-- def-review: APosteriori.PaperSpec.GridWPAt 160c8e02d92ad31e36f316d34c39696f by=claude-auditor -->

* `APosteriori.PaperSpec.dpiWith` (definition; same claims). Reading at `3abc637a`.
  The object is the true discrete error (1.2) (body.tex 40–46) of the §1 candidate against the
  exact Euler solution:
  Dπ = max_{0≤i≤N}E|X̂_i − X̄_i|² + max_{0≤i≤N}E|Ŷ_i − Ȳ_i|²
       + ∑_{i=0}^{N−1}τ(E|Ẑ_i − Z̄_i|²_F + E‖Û_i − Ū_i‖²) + E|M̂_N − M̄_N|².
  The definition has the same four terms, with the integrand term as ∑_c E‖(δZ_c, δU_c)‖² in
  ℝᵈ ⊕₂ L²(ν), which is |δZ|²_F + ‖δU‖²_{L²(ν;ℝᵐ)}, and the martingale term as
  E|M̂_N − M′_N|². It equals `HVecCand.Dpi` at M̂ = Θ.M.
  Representation choices:
  - The definition follows (1.2), which reads M̂ only at N.
  - For a non-admissible M̂ this differs from ‖Θ̂ − Θ̄‖²_{𝒮_π} (whose term is max_i E|M_i|²),
    so the identity at 531–532 holds only in 𝒮_π. That is the printed object, and it is what the
    counterexample exploits.
  Verdict: faithful with representation choices. The definition is new, and its docstring
  matches the term ((1.2)).
  <!-- retired def-review: APosteriori.PaperSpec.dpiWith e88c16931f5b42da3fd78c719e76d14b by=claude-auditor -->

* `APosteriori.PaperSpec.epiWith` (definition; same claims). Reading at `3abc637a`.
  The object is the estimator (1.3) (body.tex 49–52), equal to (3.8) of Definition 3.7 (518–520),
  for the §1 candidate with a square-integrable adapted M̂:
  Eπ = E|X̂₀ − ξ₀|² + E|Ŷ_N − g(X̂_N, Law X̂_N)|² + max_{0≤i≤N−1}E|C^X_i|² + max_{0≤i≤N−1}E|C^Y_i|².
  The definition is the sum over coordinates of these four terms. C^X is `HVecCand.resX`
  ((3.6), independent of M̂), C^Y is `resYWith`, and g is evaluated at X_N and its law
  (`evalG`). The maxima are over `Fin N` (`NeZero N`). It equals `HVecCand.Epi` at M̂ = Θ.M.
  Representation choices: squared Euclidean norms as sums over coordinates; the datum ξ₀
  coordinatewise.
  Verdict: faithful with representation choices. The definition is new, and its docstring
  matches the term ((1.3)).
  <!-- retired def-review: APosteriori.PaperSpec.epiWith 223c52295158a7ae77745bf0001295f5 by=claude-auditor -->

* `APosteriori.PaperSpec.resYWith` (definition; used by `thm_discrete_printed`,
  `thm_eff_printed`: `B:abstract`, `B:intro:equiv`, `B:eq:intro-equiv`). Reading at `3abc637a`.
  The object is the cumulative backward residual (3.7) of Definition 3.7 (body.tex 515),
  C^Y_i = Ŷ_{i+1} − Ŷ₀ + ∑_{j=0}^{i}(f̂_j τ − Ẑ_jΔW_j − ∫Û_jΔÑ_j) − M̂_{i+1}, for i < N, with
  f̂_j evaluated along the candidate at its own law μ̂_j (507–508). The tuple is the §1 candidate
  whose M̂ is only square integrable and adapted.
  The definition, on the backward coordinate c, is Y_{c,i+1} − Y_{c,0} plus `cum` over j < i + 1
  of [τ f(t_j, Θ_j, Law Θ_j)_c − I_j(Z_{c,j}, U_{c,j})], minus M̂_{c,i+1}. Here Θ_j is the node
  state (X_j, Y_j, Z_j, U_j), and I_j(z, u) = z·ΔW_j + ∫u ΔÑ_j. It equals `HVecCand.resY` at
  M̂ = Θ.M (`resYWith_eq`).
  Representation choices:
  - It is computed per coordinate.
  - I_j is `HGridDrivers.incr`, which is 0 for an integrand that is not L² and
    ℱ_{t_j}-measurable. The default never fires here, since Z of Θ ∈ 𝒮_π is.
  - The coefficients do not see M̂.
  Verdict: faithful with representation choices. The definition is new, and its docstring
  matches the term (Definition 3.7).
  <!-- retired def-review: APosteriori.PaperSpec.resYWith 39f004d5b51c024b8baf08b1c744b73f by=claude-auditor -->

* `APosteriori.SolutionS` (`B:sec2:solution-class`). Reading at `3abc637a`. B:sec2:solution-class
  (body.tex 185–197): S²(0, T; ℝʲ) = {V càdlàg adapted : sup_{t≤T} E|V_t|² < ∞}, H²_W = {Z
  predictable : E∫_0^T |Z_t|²_F dt < ∞}, H²_N = {U predictable : E∫_0^T ‖U_t‖²_{L²(ν)} dt < ∞}, and
  Θ = (X, Y, Z, U) is a solution of (1.1) if it satisfies the equations and lies in 𝒮 = S²(ℝⁿ) ×
  S²(ℝᵐ) × H²_W × H²_N. The definition: SolutionS D ℱ hℱW hℱN T C ξ₀ X Y Z U γ extends
  PaperWeakSolution and adds sup_{t ∈ [0, T]} E|X_t|² < ∞ and sup_{t ∈ [0, T]} E|Y_t|² < ∞.
  PaperWeakSolution asks: X, Y adapted at each t ∈ [0, T], every path right-continuous on [0, T),
  left limits on (0, T] a.s., E∫_0^T |·|² dt < ∞; each Z_{kj} predictable and each U_k marked
  predictable (𝒫 ⊗ ℰ-measurable, 𝒫 the predictable σ-algebra), of finite energy on [0, T] and zero
  off it; the drift, diffusion and driver processes along Θ (at Θ_s and lawP2 Θ_s) jointly and
  progressively measurable with finite energy; γ jointly measurable, marked progressively
  measurable, of finite marked energy, representing h(s, Θ_s⁻, ·, μ_s⁻) in L²(ν) for a.e. s ∈ [0,
  T], a.s.; both identities of (1.1) at every t ∈ [0, T] on one full-measure set, with a càdlàg
  version of each Brownian integral. Representation choices: coordinate families; càdlàg as
  everywhere right-continuity with a.s. left limits, invariant under indistinguishability; the
  energy fields of X and Y, implied by the sup-E bounds; U predictable as a 𝒫 ⊗ ℰ-measurable
  function of (ω, t, e), the "predictable representatives" of §2.1 (146–147); zero off [0, T]; the
  admissibility fields (measurability and finite energy of the coefficient processes, the
  representative γ) are the conditions under which the integrals of (1.1) exist, and under the
  standing joint Borel measurability and Assumptions 2.2–2.3 they hold for every Θ ∈ 𝒮 (Lipschitz
  bound against the pair (0, δ₀) of 𝒟_s plus the origin values) — without those standing assumptions
  the finite energy of b and f along Θ would ask more than the existence of the dt-integrals; the
  filtration is a parameter. Under the standing assumptions neither broader nor narrower. Verdict:
  faithful with representation choices. What changed: "square-integrable solution" became "solution"
  and "solves" became "satisfies"; the class 𝒮 is unchanged; the verdict stands.
  <!-- retired def-review: APosteriori.SolutionS 327523dba68d2a760000000000000000 by=claude-auditor source=B:sec2:solution-class@77412f9456a3182c733bf1a794b9b604d7c1770d3a684ce0a1f3026d1c945c4d -->

* `APosteriori.SolutionSEnl` (`B:eq:mvfbsdej`, `B:sec2:solution-class`). Reading at `3abc637a`.
  B:eq:mvfbsdej (body.tex 8–21; line 8 begins with the end of the previous sentence): jump systems
  driven by a Brownian motion W and an independent compensated Poisson random measure Ñ with
  σ-finite intensity dt ν(de) (8–10); the display (1.1), X_t = ξ₀ + ∫_0^t b(s, Θ_s, μ_s)ds + ∫_0^t
  σ(s, Θ_s, μ_s)dW_s + ∫_0^t∫_E h(s, Θ_s⁻, e, μ_s⁻)Ñ(ds, de) and Y_t = g(X_T, Law(X_T)) + ∫_t^T f(s,
  Θ_s, μ_s)ds − ∫_t^T Z_s dW_s − ∫_t^T∫_E U_s(e)Ñ(ds, de) (11–18); Θ_t := (X_t, Y_t, Z_t, U_t), μ_t
  := Law(Θ_t), U_t an L²(ν)-valued random variable, h at the predictable tuple Θ_s⁻ and its law μ_s⁻
  (19–21). B:sec2:solution-class (body.tex 185–197): a solution satisfies the equations and lies in
  𝒮 (as read for SolutionS). The definition: SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ is SolutionS
  over ℱ = enlJoint 𝒢₀ D h𝒢₀, with the proofs that each W^j is an ℱ-Brownian motion and N an
  ℱ-Poisson random measure (from hind₀, 𝒢₀ independent of the driver's filtration). Its identities
  are (1.1) with b, σ, f at tupleAt X Y Z U s and its lawP2, the jump integrand γ representing h at
  tupleAt (leftLimProc X) (leftLimProc Y) Z U s and its lawP2, g at X_T and its lawP2, the Brownian
  integrals of the rows of σ and of Z against W, and the compensated integrals against N.
  Representation choices: those of SolutionS; the driver a LevyDriver with ν σ-finite, countable
  generation an instance from §2.1; γ a parameter (ContinuousSolution makes it existential); law
  flows lawP2 at every time with a Dirac junk value off L², where §2.1 reads them dt-a.e.; ∫_0^t ds
  as the integral over [0, t]. Neither broader nor narrower under the standing assumptions. Verdict:
  faithful with representation choices. What changed: B:eq:mvfbsdej is textually unchanged;
  B:sec2:solution-class only renamed "square-integrable solution" to "solution"; the verdict stands.
  <!-- def-review: APosteriori.SolutionSEnl fee486406b67239e72ff65534864243f by=claude-auditor source=B:sec2:solution-class@77412f9456a3182c733bf1a794b9b604d7c1770d3a684ce0a1f3026d1c945c4d source=B:eq:mvfbsdej@874d28d8527c19cf1587050283560e38df7c03f89fed8b6b25d587beca16d030 -->

* `APosteriori.contErr` (`B:def:Dc`). Reading at `3abc637a`. B:def:Dc (body.tex 715–729, Definition
  5.1), measured against the unique solution Θ ∈ 𝒮 of (1.1) on the standing basis (lines 710–713):
  Dc := max_{0≤i≤N−1} sup_{t∈[tᵢ,t_{i+1}]}(E|X̂ᵢ − X_t|² + E|Ŷᵢ − Y_t|²) + E|X̂_N − X_T|² + E|Ŷ_N −
  Y_T|² + ∑_{i=0}^{N−1} E∫_{tᵢ}^{t_{i+1}}(|Ẑᵢ − Z_t|²_F + ‖Ûᵢ − U_t‖²_{L²(ν)}) dt + E|M̂_N|²; the
  last term is the error of M̂ against the continuous counterpart 0. `contErr T X Y Z U Θ` is, in
  [0, ∞], ⨆_{i : Fin N} ⨆_{t ∈ [tᵢ, t_{i+1}]} of (∫⁻‖X̂ᵢ − X_t‖² + ∫⁻‖Ŷᵢ − Y_t‖²) + ∫⁻‖X̂_N −
  X_T‖² + ∫⁻‖Ŷ_N − Y_T‖² + ∑_{i : Fin N} ∫⁻_ω ∫⁻_{[tᵢ,t_{i+1}]}(‖Ẑᵢ − Z_t‖²_F + ‖Ûᵢ −
  U_t‖²_{L²(ν;ℝᵐ)}) dt + ∑_c ∫⁻ M̂_{c,N}², with tᵢ = gridPt T N i (`i + 1` taken in ℕ), (Ẑᵢ, Ûᵢ) the
  candidate's integrand state, Z_t through `zMat` and U_t through `uFib`. Term by term this is
  (5.1). Representation choices: values in [0, ∞]; the solution as coordinate functions supplied by
  the statements; the candidate any `HVecCand` over generic drivers, grid times from (T, N); closed
  cells for the time integrals; `uFib` = 0 off L²(ν), a dt⊗dP-null set for U ∈ H²_N; single sup of
  the sum, as printed. The closing PRP sentence (725–727) is attributed by the scope note to
  B:sec2:prp-enlargement and B:sec:contres. Since `0f005307` only "∑_i" became "∑_{i=0}^{N−1}".
  Docstring "(Definition 5.1)" is the right number. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.contErr 024df5d2d23de1e6bdee2f17fa8cabba by=claude-auditor source=B:def:Dc@050cf35f190a34e756c320cea958a8003d5e78f10b5f9874b76bfb17fb784197 -->

* `APosteriori.gridDW` (`B:def:incr-adm`). Reading at `3abc637a`. B:def:incr-adm (body.tex 376–378)
  writes ΔWᵢ := W_{t_{i+1}} − W_{tᵢ} for the d-dimensional Brownian motion of §2.1 on the grid tᵢ =
  iτ. `gridDW D τ i j ω` is Wʲ((i+1)τ, ω) − Wʲ(iτ, ω) for the coordinate Brownian motion D.W.W j of
  the Lévy driver (gridNode τ k = kτ): the j-th coordinate of ΔWᵢ, pathwise. Indices i ≥ N give
  increments beyond the horizon that no use reaches. Since `0f005307` "For i = 0, …, N−1 write"
  became "Write" and the conditional identities of the increments were deleted; the increment itself
  is unchanged. Verdict: faithful.
  <!-- def-review: APosteriori.gridDW 58e686f20f263f72b85bd6affb403ff9 by=claude-auditor source=B:def:incr-adm@387c4464741c1ecb38dc0014569f8e47ea4b875a88679608512d3d18b733dbb7 -->

* `APosteriori.gridJump` (`B:def:incr-adm`). Reading at `3abc637a`. B:def:incr-adm (body.tex
  376–387) writes ΔÑᵢ(de) := Ñ((tᵢ, t_{i+1}], de) and uses ∫_E a ΔÑᵢ for every square-integrable
  ℱ_{tᵢ}-measurable L²(ν)-integrand a. `gridJump D h𝒢₀ hind₀ hτ i ha ham`, for a : Ω → L²(ν) with
  MemLp a 2 P and strongly measurable for enlJoint at iτ, is (a representative of) Iᵢ(0, a), the
  jump component of the increment step of `levyL2GridDriversEnl`: the continuous linear extension of
  1_B u ↦ 1_B ∫_{(tᵢ,t_{i+1}]}∫ u dÑ (B ℱ_{tᵢ}-measurable, u ∈ L²(ν)) to such integrands
  (`gridJump_indicator_ae_eq`). That is the compensated integral of an ℱ_{tᵢ}-measurable random mark
  profile over the cell. Representation choices: scalar a (compatible dimension coordinatewise); the
  L²-limit construction; the value as a representative of an L² class; the integrability and
  measurability of a passed as proofs. Unchanged since `0f005307` except that Definition 3.3 no
  longer prints the conditional identities. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.gridJump 1c23eed8ed7d2cc3b8eff7a23f2f4913 by=claude-auditor source=B:def:incr-adm@387c4464741c1ecb38dc0014569f8e47ea4b875a88679608512d3d18b733dbb7 -->

* `APosteriori.gridPt` (`B:eq:dbwd`, `B:eq:dfwd`). Reading at `3abc637a`. B:eq:dfwd and B:eq:dbwd
  (body.tex 313–316) fix the uniform grid π := {tᵢ := iτ}_{i=0}^N, τ := T/N, and evaluate the
  scheme's coefficients at the nodes tᵢ. `gridPt T N i` is i·(T/N): t₀ = 0, t_N = T, consecutive
  nodes τ apart, and it equals gridNode (T/N) i, the node of `levyL2GridDriversEnl` at τ = T/N. Junk
  outside the paper's range: N = 0 puts every node at 0 (T/0 = 0), and i > N gives nodes beyond T,
  which no use reaches. Since `0f005307` the grid is displayed rather than inline; it is unchanged.
  Verdict: faithful.
  <!-- def-review: APosteriori.gridPt ec0979baedac5e59e16cf05cacc9e0f7 by=claude-auditor source=B:eq:dfwd@f0bc99a2bf86734c8e4e5a2e67c1f07eabe83a10065237b69d61587fe9d4a35e source=B:eq:dbwd@f0bc99a2bf86734c8e4e5a2e67c1f07eabe83a10065237b69d61587fe9d4a35e -->

* `APosteriori.levyL2GridDriversEnl` (`B:eq:dbwd`, `B:eq:dfwd`). Reading at `3abc637a`. B:eq:dfwd
  and B:eq:dbwd (body.tex 313–335) drive the scheme on the uniform grid tᵢ = iτ, τ = T/N, by ΔWᵢ and
  ∫_E · ΔÑᵢ over each cell, read on the standing basis of §2.1 (usual augmentation of the filtration
  of W, N and an independent ℱ₀). `levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ n` takes a Lévy driver
  (d-dimensional Brownian motion and a Poisson random measure of intensity dt ν(de), ν σ-finite,
  independent) and an initial σ-algebra 𝒢₀ independent of the driver's whole filtration; its node
  σ-algebras are enlJoint 𝒢₀ D h𝒢₀ (iτ) (right-continuous version of t ↦ ℱ^{W,N}_t ⊔ 𝒢₀, augmented
  by the null sets), its step is τ, and its increment step at node i is the L² extension of the cell
  map (z, u) ↦ z·ΔWᵢ + ∫_{(iτ,(i+1)τ]}∫ u dÑ to square-integrable ℱ_{tᵢ}-measurable integrands in ℝᵈ
  ⊕₂ L²(ν), with ‖Iᵢ U‖² = τ‖U‖², orthogonal to the past and ℱ_{t_{i+1}}-measurable. Representation
  choices: the grid given by τ > 0 and the step count, with τ = T/N as the instance; scalar
  increments per output coordinate; the step recording the isometry and orthogonality of the genuine
  increment. Since `0f005307` the §3 preamble is shortened (the Bochner sentence is gone); the
  drivers are unchanged. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.levyL2GridDriversEnl 2b04e66632c6e5f83ef800d8a28fdb63 by=claude-auditor source=B:eq:dfwd@f0bc99a2bf86734c8e4e5a2e67c1f07eabe83a10065237b69d61587fe9d4a35e source=B:eq:dbwd@f0bc99a2bf86734c8e4e5a2e67c1f07eabe83a10065237b69d61587fe9d4a35e -->

* `LevyStochCalc.Driver.LevyDriver` (`B:sec2:basis`). Reading at `3abc637a`. B:sec2:basis (body.tex
  125–144): on [0, T] a filtered probability space (Ω, F, (F_t)_{t≥0}, P) carries a d-dimensional
  Brownian motion W and a Poisson random measure N(dt, de) on [0, T] × E independent of W (125–127),
  with intensity dt ν(de) over a σ-finite, countably generated mark space (E, ℰ, ν), so that L²(ν;
  ℝᵐ) is separable, and compensated measure Ñ := N − dt ν (128–130). For LevyDriver the passage
  contributes lines 125–130; the filtration (131–135) is read under enlJoint and the notation
  (137–144) under tupleAt, leftLimProc and lawP2. The definition: LevyDriver P d ν bundles a
  MultidimBrownianMotion P d (d real Brownian motions, jointly independent as path-valued variables,
  a.s. jointly continuous, jointly measurable in (t, ω), W_s = 0 a.s. for s < 0, Gaussian increments
  for 0 ≤ s < t), a PoissonRandomMeasure P ν on ℝ × E with intensity Leb|[0,∞) ⊗ ν (Poisson counts
  on sets of finite intensity, independent counts on disjoint sets, past/future independence;
  atomicity is derived, not a field), ν σ-finite as an instance, and the independence of σ(W¹, …,
  W^d) from σ(N(B) : B measurable). Representation choices: the driver lives on the whole time axis,
  of which only [0, T] is used (a driver on [0, T] extends to all times on a product extension
  without changing any law); the filtration is not part of the driver (it is enlJoint), and that W
  is an (F_t)-Brownian motion and N an (F_t)-Poisson measure is proved for enlJoint under hind₀
  rather than assumed; countable generation of ℰ is an instance hypothesis of the statements, not a
  field; Ñ is not a field and enters only through the compensated integrals built on N. With these,
  neither broader nor narrower than lines 125–130. Verdict: faithful with representation choices.
  What changed: lines 125–130 are textually those of 0f005307 (there 130–135); the revision rewrote
  only the F₀ and predictable-representation sentences and the last notation sentence, none about
  the driver. The earlier verdict ("faithful") agrees in substance; I list the all-time axis and the
  instance hypothesis as representation choices.
  <!-- def-review: LevyStochCalc.Driver.LevyDriver 62718398086e79200000000000000000 by=claude-auditor source=B:sec2:basis@d617c6369644043ab28520e5e2c5301a248b117c34fe4f0f14e8d624cb8a50fc -->

* `MVFBSDEJ.Law.lawP2` (`B:sec2:basis`, `B:sec2:difference-notation`). Reading at `3abc637a`.
  B:sec2:basis (body.tex 125–144): μ_t := Law(Θ_t) and μ_s⁻ := Law(Θ_s⁻) (142–143).
  B:sec2:difference-notation (body.tex 211–231): pairs of 𝒟_t carry μ = Law(Θ) (Definition 2.1, used
  at 211 and 219), and for X_T, X′_T ∈ L²(Ω, F_T; ℝⁿ), δg_T := g(X_T, Law(X_T)) − g(X′_T, Law(X′_T))
  (227–231). The definition: lawP2 P Θ is the element of P2 F whose underlying measure is the image
  P.map Θ when MemLp Θ 2 P (square integrable and a.e. strongly measurable), and the Dirac mass at 0
  otherwise. Representation choices: a total map with a junk value off L²; on every argument at
  which the passages take a law (the L² tuples of 𝒟_t, X_T ∈ L², Θ_t and Θ_t⁻ of a solution at a.e.
  t) it is the image law; in continuous time the junk branch is reached only on a dt-null set of
  times, which §2.1's dt-a.e. reading of the law flows (146–150) allows. Verdict: faithful with
  representation choices. What changed: the difference notation no longer names the "induced
  terminal laws ρ, ρ′" and writes Law(X_T), Law(X′_T) directly, and lines 142–144 were reworded;
  same objects; the verdict stands.
  <!-- def-review: MVFBSDEJ.Law.lawP2 ed84cd1114f294f90f45b5f95750d4cf by=claude-auditor source=B:sec2:basis@d617c6369644043ab28520e5e2c5301a248b117c34fe4f0f14e8d624cb8a50fc source=B:sec2:difference-notation@1dcd2083ac3f62024b40c0165f0b258fd8ae56875a79d6c5615eb7d3e5c291cc -->

* `MVFBSDEJ.WellPosedness.Enlarged.enlJoint` (`B:sec2:basis`). Reading at `3abc637a`. B:sec2:basis
  (body.tex 125–144): the standing filtration is the usual augmentation of that generated by W, N
  and an independent F₀ (131–133); it retains the predictable representation property (133–134,
  claim B:sec2:prp-enlargement), and Assumptions 2.2–2.5 are imposed on it (135). The definition:
  enlJoint 𝒢₀ D h𝒢₀ = augFiltration ((initJoint 𝒢₀ D h𝒢₀).rightCont) P, whose value at t is aug(⋂_{s
  > max t 0} (D.filtration s ⊔ 𝒢₀)): the ambient-measurable sets differing by a P-null set from a
  set of the right-continuous version. Representation choices: right limit first, then null sets,
  which equals the textbook ⋂_{s>t} σ(G_s ∪ 𝒩) because adding null sets commutes with countable
  decreasing intersections (take the lim sup of the approximating sets); the null sets are those of
  the ambient σ-algebra, not of its completion (the passage does not make F complete, and every
  object of the statements is F-measurable); ℝ-indexed and frozen at its time-0 value for t ≤ 0; the
  independence of 𝒢₀ is the separate hypothesis hind₀. That is the usual augmentation the passage
  names, neither broader nor narrower. Verdict: faithful with representation choices. What changed:
  only the wording of lines 131–134 (the augmentation sentence, and the predictable representation
  property now said of "the resulting filtration", replacing the two sentences about the driver's
  own filtration and the independence of F₀); the filtration meant is unchanged and the earlier
  verdict stands.
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.enlJoint c9ac55281f8264f87e82c4bf9bff8a94 by=claude-auditor source=B:sec2:basis@d617c6369644043ab28520e5e2c5301a248b117c34fe4f0f14e8d624cb8a50fc -->

* `MVFBSDEJ.WellPosedness.Enlarged.initJoint` (`B:sec2:basis`). Reading at `3abc637a`. B:sec2:basis
  (body.tex 125–144): the filtration is the usual augmentation of the filtration generated by W, N
  and an independent initial σ-algebra F₀, which carries any auxiliary randomness used to construct
  the candidate (131–133); Assumptions 2.2–2.5 are imposed on this enlarged basis (135). initJoint
  is the generated, un-augmented filtration of lines 131–132. The definition: initJoint 𝒢₀ D h𝒢₀ is
  the pointwise join t ↦ D.filtration t ⊔ 𝒢₀, where D.filtration t = (⨆_j σ(W^j_s : s ≤ t)) ⊔ σ(N(B)
  : B ⊆ (−∞, t] × E measurable) and 𝒢₀ is any sub-σ-algebra of the ambient one (h𝒢₀ : 𝒢₀ ≤ mΩ).
  Representation choices: ℝ-indexed, only t ≥ 0 entering (enlJoint freezes it before 0); 𝒢₀ plays F₀
  and is constant in time; its independence from the driver is the hypothesis hind₀ : Indep 𝒢₀ (⨆ t,
  D.filtration t) P of the statements, not part of initJoint; the augmentation is left to enlJoint.
  It is the filtration generated by W, N and F₀, neither broader nor narrower. Verdict: faithful
  with representation choices. What changed: the sentence now reads "of that generated by W, N" and
  lost "including random initialisation and training or regression samples"; neither changes the
  generated filtration, and the earlier verdict stands.
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-auditor source=B:sec2:basis@d617c6369644043ab28520e5e2c5301a248b117c34fe4f0f14e8d624cb8a50fc -->

* `MVFBSDEJ.WellPosedness.Spec.Assumption23` (`B:ass:lip`, `B:sec2:difference-notation`). Reading at
  `3abc637a`. B:ass:lip (Assumption 2.3, body.tex 246–258): there is L ≥ 0 such that, for dt-a.e. t
  ∈ [0, T] and all (Θ, μ), (Θ′, μ′) ∈ 𝒟_t, a.s. |δb| + |δσ|_F + ‖δh‖ + |δf| ≤ L(|δX| + |δY| + |δZ|_F
  + ‖δU‖ + W₂(μ, μ′)), and for all X_T, X′_T ∈ L²(Ω, F_T; ℝⁿ), a.s. |δg_T| ≤ L(|δX_T| + W₂(Law(X_T),
  Law(X′_T))), W₂ the 2-Wasserstein distance. B:sec2:difference-notation (body.tex 211–231) supplies
  𝒟_t, the single null set of times for all pairs (215–216) and δΘ, δψ, δh, δX_T, δg_T. The
  definition: Assumption23 ℱ P T L C is 0 ≤ L ∧ LipInterior (∀ᵐ t ∈ [0, T], LipInteriorAt ℱ P t L C,
  the time null set outside the pair quantifiers) ∧ LipTerminal ℱ P T L C.g, one L for both.
  Representation choices: "there is L" as the parameter L with a nonnegativity field, the
  existential taken at the use sites; W₂ on P₂(ℋ) of the Hilbert norm (w2H), a reading since the
  passage names no norm on ℋ (see LipInteriorAt), and on P₂(ℝⁿ) of the Euclidean norm; L² elements
  as strongly measurable representatives; ℱ a parameter (enlJoint at the use sites). Neither broader
  nor narrower under that reading. Verdict: faithful with representation choices. Docstring: the
  terminal field cites "(2.6)" (see Findings). What changed: B:ass:lip says "all" for "every pair"
  and W₂(Law(X_T), Law(X′_T)) for W₂(ρ, ρ′); §2.2 dropped "Hilbert"; the verdict stands.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23 5ad9199da021d4760000000000000000 by=claude-auditor source=B:ass:lip@99fb5f496925bba29e79f42868400e40c955403774417c3ccb1b04caabccfecf source=B:sec2:difference-notation@1dcd2083ac3f62024b40c0165f0b258fd8ae56875a79d6c5615eb7d3e5c291cc -->

* `MVFBSDEJ.WellPosedness.Spec.Assumption25` (`B:ass:mono`, `B:sec2:difference-notation`). Reading
  at `3abc637a`. B:ass:mono (Assumption 2.5, body.tex 276–295): for all X_T, X′_T ∈ L²(Ω, F_T; ℝⁿ),
  E⟨δg_T, GδX_T⟩ ≥ αE|GδX_T|²; for dt-a.e. t ∈ [0, T] and all pairs of 𝒟_t, E[⟨δb, GᵀδY⟩ + ⟨δσ,
  GᵀδZ⟩_F + ⟨−δf, GδX⟩ + ∫_E⟨δh(e), GᵀδU(e)⟩ν(de)] ≤ −β₁E[|GᵀδY|² + |GᵀδZ|²_F + ‖GᵀδU‖²] −
  β₂E|GδX|²; α, β₁, β₂ ≥ 0, α + β₁ > 0, β₁ + β₂ > 0, β₁ > 0 if m < n, and α, β₂ > 0 if m > n (G the
  matrix of Assumption 2.4). B:sec2:difference-notation (body.tex 211–231) supplies 𝒟_t, the single
  null set and the differences. The definition: Assumption25 ℱ P T G α β₁ β₂ C has three fields:
  terminal, for all strongly ℱ_T-measurable square-integrable X_T, X′_T, ω ↦ ⟨g(X_T, lawP2 X_T) −
  g(X′_T, lawP2 X′_T), G(X_T − X′_T)⟩ is integrable with integral ≥ α∫‖G(X_T − X′_T)‖²; interior, ∀ᵐ
  t ∈ [0, T], Mono27At ℱ P t G β₁ β₂ C; constants, Constants n m α β₁ β₂, exactly the printed sign
  and rank clauses. Representation choices: G, α, β₁, β₂ as parameters; integrability of both
  pairings required explicitly (presupposed by the printed expectations, automatic under Assumption
  2.3); L² elements as representatives; the time null set outside the pair quantifier, as lines
  215–216 say. Verdict: faithful with representation choices. Docstring: cites "(2.7)" in the
  declaration and in its interior field (see Findings). What changed: B:ass:mono is unchanged; the
  difference notation writes Law(X_T), Law(X′_T) directly; the verdict stands.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25 a0fc1ba9071e126c0000000000000000 by=claude-auditor source=B:ass:mono@458c704c50984b796906ae68737de457547bce62e9f2e88ec0a742d4f7b0d280 source=B:sec2:difference-notation@1dcd2083ac3f62024b40c0165f0b258fd8ae56875a79d6c5615eb7d3e5c291cc -->

* `MVFBSDEJ.WellPosedness.Spec.JointBorel` (`B:sec2:coefficients`). Reading at `3abc637a`.
  B:sec2:coefficients (body.tex 153–180): "All five coefficients are deterministic and jointly Borel
  measurable in their displayed arguments" (174–175), the arguments being [0, T] × ℋ × P₂(ℋ) for b,
  σ, h, f and ℝⁿ × P₂(ℝⁿ) for g (164–173). The definition: JointBorel T C asks p ↦ ψ(p.1, p.2.1,
  p.2.2) to be measurable from the Borel σ-algebra of [0, T] × TupleH × TupleP2WH to the Borel
  σ-algebra of the target, for ψ ∈ {b, σ, h, f} (h into L²(ν; ℝⁿ)), and (x, ρ) ↦ g(x, ρ) from the
  Borel σ-algebra of ℝⁿ × P2W ℝⁿ, the laws carrying the W₂ topology (of the Hilbert norm on ℋ, of
  the Euclidean norm on ℝⁿ). Representation choices: P₂ with the W₂ topology, the standard one,
  which the passage does not name; the W₂ topologies of all product norms on ℋ coincide, so the
  Borel sets do not depend on the norm the passage leaves unnamed; the Borel σ-algebra of the
  product topology, which equals the product of the Borel σ-algebras since every factor is separable
  and metrizable; [0, T] as a subtype. "Deterministic" is carried by Coeffs having no sample
  argument. Verdict: faithful with representation choices. Docstring: cites "(2.3)", a number of the
  well-posedness paper with no counterpart at 3abc637a (see Findings). What changed: the sentence
  lost "As in [CWP]" and reads "jointly Borel measurable in their displayed arguments"; the
  requirement is the same. The earlier verdict was "faithful"; I record the W₂ topology as a
  reading, now that ℋ's norm is no longer printed, without any change of substance.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel 6f73c7a1734b55b30000000000000000 by=claude-auditor source=B:sec2:coefficients@09ad10197260939f5f4404a0a608467168d1158f2e55d3a3e551db0f4434d189 -->

* `MVFBSDEJ.WellPosedness.Spec.LipInteriorAt` (`B:sec2:difference-notation`). Reading at `3abc637a`.
  B:sec2:difference-notation (body.tex 211–231): interior coefficient differences are evaluated
  between pairs of 𝒟_t (211); θ is a point of ℋ and Θ a random tuple (211–213); one null set of
  times serves every pair (215–216, claim B:sec2:single-null-set); for (Θ, μ), (Θ′, μ′) ∈ 𝒟_t, δΘ =
  Θ − Θ′ by channels, δψ = ψ(t, Θ, μ) − ψ(t, Θ′, μ′) for ψ ∈ {b, σ, f}, and δh(e) = h(t, Θ, e, μ) −
  h(t, Θ′, e, μ′) (218–226). The inequality built from them is the interior clause of Assumption 2.3
  (247–252): a.s. |δb| + |δσ|_F + ‖δh‖ + |δf| ≤ L(|δX| + |δY| + |δZ|_F + ‖δU‖ + W₂(μ, μ′)), W₂ "the
  2-Wasserstein distance" (257). The definition: LipInteriorAt ℱ P t L C: for all p, p′ ∈
  diagonalInputs at t, a.s. ‖δb‖ + ‖δσ‖ + ‖δh‖ + ‖δf‖ ≤ L(‖δX‖ + ‖δY‖ + ‖δZ‖ + ‖δU‖ + w2H(p.2,
  p′.2)), the coefficients at t, the σ and Z channels Euclidean on index pairs (Frobenius), h and U
  in L²(ν). Representation choices: W₂ on P₂(ℋ) is w2H, the Wasserstein distance of the Hilbert norm
  (|x|² + |y|² + |z|²_F + ‖u‖²)^{1/2}; the passage no longer names a norm on ℋ, and this is the
  reading consistent with Lemma 2.6's printed bound, any other product norm changing W₂ by a factor
  at most 2 and L accordingly (see Findings); the time quantifier and its single null set are
  outside, in LipInterior; L² elements as representatives. Verdict: faithful with representation
  choices. What changed: line 211 lost "with their laws coupled by the synchronous realisation of
  Lemma 2.6", the measurability sentences were deleted, and §2.2 dropped "Hilbert"; the last makes
  the Hilbert-norm W₂ a reading rather than a printed choice. The earlier verdict was "faithful".
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInteriorAt 5ad9199da021d476f2be26fbc20e44ad by=claude-auditor source=B:sec2:difference-notation@1dcd2083ac3f62024b40c0165f0b258fd8ae56875a79d6c5615eb7d3e5c291cc -->

* `MVFBSDEJ.WellPosedness.Spec.LipTerminal` (`B:sec2:difference-notation`). Reading at `3abc637a`.
  B:sec2:difference-notation (body.tex 211–231): for X_T, X′_T ∈ L²(Ω, F_T; ℝⁿ), δX_T := X_T − X′_T
  and δg_T := g(X_T, Law(X_T)) − g(X′_T, Law(X′_T)) (227–231). The bound built from them is the
  terminal clause of Assumption 2.3 (253–257): a.s. |δg_T| ≤ L(|δX_T| + W₂(Law(X_T), Law(X′_T))), on
  P₂(ℝⁿ) with the Euclidean norm of §2.2. The definition: LipTerminal ℱ P T L g: for all X_T, X′_T :
  Ω → ℝⁿ strongly ℱ_T-measurable and square integrable, a.s. ‖g(X_T, lawP2 X_T) − g(X′_T, lawP2
  X′_T)‖ ≤ L(‖X_T − X′_T‖ + w2P(lawP2 X_T, lawP2 X′_T)), w2P the W₂ distance of the Euclidean norm.
  Representation choices: L² elements as strongly measurable representatives (equivalent, the
  condition being almost sure and the laws invariant under a.e. change); g passed as a function
  rather than through Coeffs. Verdict: faithful with representation choices. Docstring: cites
  "(2.6)" (see Findings). What changed: the laws are written Law(X_T), Law(X′_T) instead of the
  "induced terminal laws ρ, ρ′"; same bound; the earlier verdict ("faithful") stands in substance.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipTerminal ba56bc4929aee90fc20042d257c95726 by=claude-auditor source=B:sec2:difference-notation@1dcd2083ac3f62024b40c0165f0b258fd8ae56875a79d6c5615eb7d3e5c291cc -->

* `MVFBSDEJ.WellPosedness.Spec.Mono27At` (`B:sec2:difference-notation`). Reading at `3abc637a`.
  B:sec2:difference-notation (body.tex 211–231): differences between pairs of 𝒟_t (211) and δΘ, δψ,
  δh(e) at the time t (218–226); the condition built from them is the interior inequality of
  Assumption 2.5 (281–289): for all (Θ, μ), (Θ′, μ′) ∈ 𝒟_t, E[⟨δb, GᵀδY⟩ + ⟨δσ, GᵀδZ⟩_F + ⟨−δf, GδX⟩
  + ∫_E⟨δh(e), GᵀδU(e)⟩ν(de)] ≤ −β₁E[|GᵀδY|² + |GᵀδZ|²_F + ‖GᵀδU‖²] − β₂E|GδX|². The definition:
  Mono27At ℱ P t G β₁ β₂ C: for all p, p′ ∈ diagonalInputs at t, ω ↦ pairing27 G C t (p.1 ω) (p′.1
  ω) p.2 p′.2 is integrable and its integral is at most −β₁∫(‖GᵀδY‖² + ‖(Gᵀ ⊗ I_d)δZ‖² +
  ‖GᵀδU‖²_{L²(ν)}) − β₂∫‖GδX‖². Representation choices: integrability of the pairing is required
  explicitly (the printed expectation presupposes it, and under the interior Lipschitz bound it
  holds for L² inputs); GᵀδU the markwise image in L²(ν); L² elements as representatives; the time
  quantifier is outside, in Assumption25. Verdict: faithful with representation choices. Docstring:
  cites "(2.7)" (see Findings). What changed: as for LipInteriorAt, nothing that bears on this
  fixed-time condition; the verdict stands.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Mono27At f8eb12ff2eed71b8d19f4b54d2691948 by=claude-auditor source=B:sec2:difference-notation@1dcd2083ac3f62024b40c0165f0b258fd8ae56875a79d6c5615eb7d3e5c291cc -->

* `MVFBSDEJ.WellPosedness.Spec.pairing27` (`B:sec2:difference-notation`). Reading at `3abc637a`.
  B:sec2:difference-notation (body.tex 211–231): θ denotes a point of ℋ (211–213); δΘ by channels,
  δψ for ψ ∈ {b, σ, f} and δh(e) (218–226); the expression they enter is the left side of the
  interior inequality of Assumption 2.5 (284–285), ⟨δb, GᵀδY⟩ + ⟨δσ, GᵀδZ⟩_F + ⟨−δf, GδX⟩ +
  ∫_E⟨δh(e), GᵀδU(e)⟩ν(de). The definition: pairing27 G C t θ θ′ μ μ′ = ⟨b(t, θ, μ) − b(t, θ′, μ′),
  Gᵀ(y − y′)⟩ + ⟨σ(t, θ, μ) − σ(t, θ′, μ′), (Gᵀ ⊗ I_d)(z − z′)⟩ + ⟨−(f(t, θ, μ) − f(t, θ′, μ′)), G(x
  − x′)⟩ + ∫_E ⟨h(t, θ, μ)(e) − h(t, θ′, μ′)(e), Gᵀ(u(e) − u′(e))⟩ ν(de), at points θ, θ′ and laws
  μ, μ′, with the printed signs. Representation choices: the Frobenius pairing as the Euclidean
  inner product on index pairs, GᵀδZ by the Kronecker product Gᵀ ⊗ I_d acting column by column; the
  mark integral taken through representatives of the L²(ν) classes, a Bochner integral of an
  integrable product (Cauchy–Schwarz) that does not depend on the representatives. Verdict:
  faithful. Docstring: cites "(2.7)" (see Findings). What changed: nothing in the revision touches
  δΘ, δψ or δh(e); the verdict stands.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.pairing27 3951ca541ad316db35cf5a08ab3dce91 by=claude-auditor source=B:sec2:difference-notation@1dcd2083ac3f62024b40c0165f0b258fd8ae56875a79d6c5615eb7d3e5c291cc -->

* `MVFBSDEJ.WellPosedness.System.Coeffs` (`B:sec2:coefficients`). Reading at `3abc637a`.
  B:sec2:coefficients (body.tex 153–180): the interior coefficients may depend on the law of the
  full tuple; ℋ := ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ) with the Euclidean, Frobenius and L²(ν) channel
  norms (153–163); b, σ, h, f : [0, T] × ℋ × P₂(ℋ) → ℝⁿ, ℝ^{n×d}, L²(ν; ℝⁿ), ℝᵐ and g : ℝⁿ × P₂(ℝⁿ)
  → ℝᵐ (164–173), all five deterministic and jointly Borel (174–175); h(t, θ, μ)(e) = h(t, θ, e, μ),
  so that h(s, Θ_s⁻, μ_s⁻)(e) = h(s, X_{s−}, Y_{s−}, Z_s, U_s, e, μ_s⁻) (175–180). The definition:
  Coeffs ν n m d is a structure of five functions, b : ℝ → TupleH → P2 TupleH → ℝⁿ, σ into
  EuclideanSpace ℝ (Fin n × Fin d), h into Lp (ℝⁿ) 2 ν, f into ℝᵐ, and g : ℝⁿ → P2 ℝⁿ → ℝᵐ, with no
  sample argument and no measurability field (that is JointBorel). Representation choices: time over
  ℝ, of which only [0, T] enters; ℝ^{n×d} as the Euclidean space on index pairs (Frobenius norm); P₂
  as P2 over TupleH's max norm, the same set of laws as for any equivalent norm on ℋ; h an L²(ν)
  class whose pointwise reading h(t, θ, e, μ) is the coercion to a representative, the jointly
  measurable representative along a solution being γ of the solution notion. The five maps, their
  domains and targets are exactly the printed ones. Verdict: faithful with representation choices.
  What changed: §2.2 prints the channel norms instead of "Hilbert product space", says
  "deterministic and jointly Borel measurable" without the citation, and writes the representative
  identity as h(s, Θ_s⁻, μ_s⁻)(e) = …; the maps and their types are unchanged; the verdict stands.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs fd49e3c7112f41550000000000000000 by=claude-auditor source=B:sec2:coefficients@09ad10197260939f5f4404a0a608467168d1158f2e55d3a3e551db0f4434d189 -->

* `MVFBSDEJ.WellPosedness.System.TupleH` (`B:sec2:basis`). Reading at `3abc637a`. B:sec2:basis
  (body.tex 125–144): a solution has X_t ∈ ℝⁿ, Y_t ∈ ℝᵐ, Z_t ∈ ℝ^{m×d}, U_t ∈ L²(ν; ℝᵐ) (137–141),
  L²(ν; ℝᵐ) being separable for the σ-finite, countably generated mark space (128–129). The same
  product is ℋ of §2.2 (153–163), with the Euclidean norm on each ℝʲ, |z|²_F = Σ z²_ij and ‖u‖² =
  ∫_E |u(e)|² ν(de); no norm on ℋ itself is printed. The definition: TupleH ν n m d = EuclideanSpace
  ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ
  (Fin m)) 2 ν, that is ℝⁿ × ℝᵐ × ℝ^{m×d} (the Frobenius norm as the Euclidean norm on index pairs)
  × L²(ν; ℝᵐ), normed by the maximum of the four channel norms, with the product of the Borel
  σ-algebras (Borel on L² by a scoped instance). Representation choices: the max norm on ℋ,
  equivalent to the Hilbert norm (|x|² + |y|² + |z|²_F + ‖u‖²)^{1/2} within a factor 2, so L²(Ω; ℋ),
  P₂(ℋ) and the W₂ topology are the same for both; where the W₂ distance on P₂(ℋ) enters Assumption
  2.3 the Lean uses the separate Hilbert-norm W₂ (w2H); the product σ-algebra is Borel(ℋ) under the
  passage's countable generation. The four channels and their norms are exactly the printed ones.
  Verdict: faithful with representation choices. What changed: §2.2 no longer calls ℋ a "Hilbert
  product space" and prints the channel norms instead; the earlier remark that the max norm stands
  in for "the Hilbert norm" of the paper now reads: the passage fixes no norm on ℋ, and the max norm
  is one equivalent choice (see Findings). The verdict stands.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleH fd49e3c7112f415532925681da98a93f by=claude-auditor source=B:sec2:basis@d617c6369644043ab28520e5e2c5301a248b117c34fe4f0f14e8d624cb8a50fc -->

* `MVFBSDEJ.WellPosedness.System.diagonalInputs` (`B:def:diag`). Reading at `3abc637a`. B:def:diag
  (Definition 2.1, body.tex 199–209): for fixed t ∈ [0, T], a diagonal input at time t is a pair (Θ,
  μ) with Θ ∈ L²(Ω, F_t; ℋ) and μ = Law(Θ) ∈ P₂(ℋ); such pairs form 𝒟_t = {(Θ, Law(Θ)) : Θ ∈ L²(Ω,
  F_t; ℋ)} ⊂ L²(Ω, F_t; ℋ) × P₂(ℋ), over the standing basis of §2.1 and the ℋ of §2.2. The
  definition: diagonalInputs ν n m d ℱ P t = {p : (Ω → TupleH) × P2 TupleH | p.1 strongly
  ℱ_t-measurable ∧ MemLp p.1 2 P ∧ p.2 = lawP2 P p.1}. Representation choices: elements of L²(Ω,
  F_t; ℋ) as their strongly F_t-measurable square-integrable representatives, so 𝒟_t is a set of
  maps and one L² class has many members; every condition quantified over 𝒟_t is almost sure or in
  expectation and lawP2 depends only on the a.e. class, so quantifying over representatives is
  equivalent; the filtration ℱ and t ∈ ℝ are parameters (ℱ = enlJoint and t ∈ [0, T] at the use
  sites); Law is lawP2, the image law on these L² maps. Neither broader nor narrower. Verdict:
  faithful with representation choices. What changed: the definition was re-set (Θ ∈ L²(Ω, F_t; ℋ)
  and μ = Law(Θ) ∈ P₂(ℋ) in a display, without "on the standing basis, together with its own law");
  same object; the verdict stands.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.diagonalInputs fcf89264f7b3c575afbaf0b8c6eade06 by=claude-auditor source=B:def:diag@1708c7bec77cc3cdb38ac7f047e80788dda87dadbbc9266c52180ee3da174e24 -->

* `MVFBSDEJ.WellPosedness.System.leftLimProc` (`B:sec2:basis`). Reading at `3abc637a`. B:sec2:basis
  (body.tex 125–144): Θ_s⁻ := (X_{s−}, Y_{s−}, Z_s, U_s) (143), the left limits of the càdlàg state
  and value with the integrands unchanged, at which the jump coefficient is evaluated (143–144). The
  definition: leftLimProc X i s ω = Function.leftLim (r ↦ X_i(r, ω)) s, Mathlib's left limit:
  lim_{r↑s} X_i(r, ω) when it exists, and X_i(s, ω) otherwise. Representation choices: the fallback
  X_i(s, ω) applies only to paths without a left limit at s, a null set for the solution class (left
  limits a.s. on (0, T]); at s = 0 the limit is taken along r < 0, where X is unconstrained, instead
  of the convention X_{0−} = X_0 — a single Lebesgue-null time, invisible to the dt-a.e. coefficient
  identities and to the compensated integral (N has a.s. no atom at time 0). Verdict: faithful with
  representation choices. Docstring: states lim_{r↑s} X_r(ω) without the fallback branch (see
  Findings). What changed: the sentence on the jump coefficient (143–144) was reworded; the
  definition of Θ_s⁻ is unchanged; the verdict stands.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-auditor source=B:sec2:basis@d617c6369644043ab28520e5e2c5301a248b117c34fe4f0f14e8d624cb8a50fc -->

* `MVFBSDEJ.WellPosedness.System.tupleAt` (`B:sec2:basis`). Reading at `3abc637a`. B:sec2:basis
  (body.tex 125–144): Θ_t := (X_t, Y_t, Z_t, U_t) with law μ_t := Law(Θ_t), and Θ_s⁻ := (X_{s−},
  Y_{s−}, Z_s, U_s) with law μ_s⁻ := Law(Θ_s⁻), the jump coefficient being evaluated at (Θ_s⁻, μ_s⁻)
  (142–144); the channels take values in ℝⁿ, ℝᵐ, ℝ^{m×d}, L²(ν; ℝᵐ) (137–141). The definition:
  tupleAt ν X Y Z U s ω is the point of TupleH with the coordinate vectors (X_{i,s}(ω))_i and
  (Y_{k,s}(ω))_k, the entries Z_{k,s}(ω)_j over index pairs (k, j), and uLift ν of e ↦ (U_{k,s}(ω,
  e))_k, which is its L²(ν; ℝᵐ) class when square integrable and 0 otherwise; Θ⁻ is tupleAt ν
  (leftLimProc X) (leftLimProc Y) Z U s. Representation choices: coordinate processes (X : Fin n → ℝ
  → Ω → ℝ, U stored pointwise in the mark) lifted into ℋ; the value 0 for a mark function outside
  L²(ν), reached for U ∈ ℍ²_N only on a dt ⊗ dP-null set of (s, ω), which the dt-a.e. reading of
  coefficient identities and law flows in §2.1 (146–150) allows. Neither broader nor narrower.
  Verdict: faithful with representation choices. Docstring: omits the value 0 off L²(ν) (see
  Findings). What changed: lines 143–144 now say "The jump coefficient is evaluated at (Θ_s⁻, μ_s⁻)"
  for "at which the jump coefficient is evaluated"; same content; the verdict stands.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.tupleAt 5c7223a86c8e2dcd94922741f04aaf78 by=claude-auditor source=B:sec2:basis@d617c6369644043ab28520e5e2c5301a248b117c34fe4f0f14e8d624cb8a50fc -->

* `APosteriori.Spec.Convention31` (definition; in the closure of `conv_nodewise_not_implied` and of
  every statement that assumes or concludes the convention; the convention is B:conv:nodewise).
  Reading at `3abc637a`. B:conv:nodewise (body.tex 337–343, Convention 3.1), first sentence
  (338–340): "The discrete scheme uses fixed pointwise Borel representatives of b, σ, h, f at the
  grid nodes tᵢ, chosen so that the Lipschitz and monotonicity inequalities hold at every grid node
  with grid-independent constants"; the inequalities are the interior ones of Assumption 2.3
  (246–252: for all (Θ, μ), (Θ′, μ′) ∈ 𝒟_t, a.s. |δb| + |δσ|_F + ‖δh‖ + |δf| ≤ L(|δX| + |δY| +
  |δZ|_F + ‖δU‖ + W₂(μ, μ′))) and of Assumption 2.5 (281–289: E[⟨δb, G*δY⟩ + ⟨δσ, G*δZ⟩_F +
  ⟨−δf, GδX⟩ + ∫⟨δh, G*δU⟩dν] ≤ −β₁E[|G*δY|² + |G*δZ|²_F + ‖G*δU‖²] − β₂E|GδX|²), which the
  assumptions require only for dt-a.e. t; the grid is π = {tᵢ = iτ}_{i=0}^N, τ = T/N (313–316),
  and the scheme evaluates the interior coefficients at tᵢ, i = 0, …, N − 1 (319–335; so does the
  estimator of Definition 3.7). The definition: `Convention31 ℱ P T N G L β₁ β₂ C` holds when, for
  every i < N, LipInteriorAt ℱ P (iT/N) L C (the interior bound of Assumption 2.3 at the fixed time
  tᵢ, over 𝒟_{tᵢ}: ℱ_{tᵢ}-measurable square-integrable tuples with their laws, a.s., W₂ that of the
  Hilbert norm of ℋ) and Mono27At ℱ P (iT/N) G β₁ β₂ C (the interior inequality of Assumption 2.5
  at tᵢ over 𝒟_{tᵢ}, the pairing integrable). It is the convention's requirement on a fixed
  coefficient system C, with representation choices: (i) the nodes are t₀, …, t_{N−1}, the
  coefficient-evaluation nodes, not t_N = T; "every grid node" read literally adds the interior
  conditions at T, which no discrete formula uses and which Remark 3.2 also leaves out (348–349:
  "Convention 3.1 then holds at every coefficient evaluation time tᵢ < T"); the choice weakens the
  convention as a hypothesis (the discrete statements become stronger) and strengthens its negation
  in conv_nodewise_not_implied; (ii) the constants L, G, β₁, β₂ are parameters, grid-independent in
  that every statement using the convention fixes them before N (Proposition 3.5 and Theorems 3.6
  and 4.1 pass those of Assumptions 2.3 and 2.5, Remark 3.2's clauses pass L̂, the benchmark
  clauses Remark D.1's), with no sign condition attached; that the consumers take the assumptions'
  constants is the reading recorded in `definitions.md` (Remark 3.2 keeps β₁, β₂ and replaces L by
  L̂; the constant lists name L, α, β₁, β₂), and the new wording "grid-independent constants" (at
  `0f005307`: "constants uniform in the grid") does not change it; (iii) "fixed pointwise
  representatives" as the coefficient functions C themselves (a Coeffs value is a pointwise map;
  the continuous model sees C only up to dt-null sets, rem_nodewise_choices_model), "Borel" being
  not a field of the definition but the hypothesis JointBorel T C beside it in every statement;
  (iv) the expectation in the monotonicity inequality is required to exist, as in Assumption 2.5's
  formalisation; (v) the terminal inequalities carry no time, are no node conditions, and come with
  Assumptions 2.3 and 2.5. The docstring and the module docstring match the term and now paraphrase
  the convention as printed at `3abc637a` ("chosen so that … with grid-independent constants, which
  is needed because Assumptions 2.3 and 2.5 hold only dt-a.e."), with the node and constant choices
  argued as above; the stale paraphrase of the earlier wording noted in g3a is gone. Since
  `0f005307` (the earlier definition reading): the convention said the scheme "evaluates" the
  representatives, that the a.e. conditions "do not by themselves imply" the node conditions, and
  that the discrete results "use representatives satisfying the relevant inequalities at every grid
  node, with constants uniform in the grid"; it now says the representatives are "chosen so that"
  the inequalities hold "at every grid node with grid-independent constants". The requirement is
  the same, and so is the definition. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.Spec.Convention31 87d0979b1fd4e9510000000000000000 by=claude-auditor -->

## Definitions read at `8d96ee2b`

Each definition whose passage changed at the re-pin to `8d96ee2b`, which a definition entry names
anew, or which a statement read at that revision depends on and which is new, is read by
`claude-auditor` against the object the passages define or use, in the two rounds of readings of
that revision (`rereads.md`, "Readings at `8d96ee2b`").

* `APosteriori.CoupledFBSDEJ.HVecCand.Dpi` (`B:eq:Dpi`, `B:sec3:Spi`). Reading at `8d96ee2b`.
  B:eq:Dpi (body.tex 23–47): on the uniform grid tᵢ = iτ, τ = T/N, with Θ^π = (X^π, Y^π, Z^π,
  U^π, M^π) the exact solution of the forward–backward Euler scheme (M^π the orthogonal-martingale
  term of the discrete Kunita–Watanabe decomposition) and Θ̂ "a square-integrable adapted
  candidate with an admissible orthogonal-martingale component (Definition 3.3)", the true
  discrete error is Dπ := max_{0≤i≤N} E|X̂ᵢ − X^πᵢ|² + max_{0≤i≤N} E|Ŷᵢ − Y^πᵢ|²
  + Σ_{i=0}^{N−1} τ(E|Ẑᵢ − Z^πᵢ|²_F + E‖Ûᵢ − U^πᵢ‖²_{L²(ν)}) + E|M̂_N − M^π_N|².
  B:sec3:Spi (body.tex 398–416): 𝒮_π = S²(π; ℝⁿ) × S²(π; ℝᵐ) × H²_W(π) × H²_N(π) × M²(π) (the
  last the admissible M with M₀ = 0) with squared norm max E|Xᵢ|² + max E|Yᵢ|²
  + Σ τ(E|Zᵢ|²_F + E‖Uᵢ‖²) + max_{0≤i≤N} E|Mᵢ|²; Dpi is that norm at a difference, with the
  martingale term in the terminal form E|δM_N|², equal to the printed maximum by lines 417–420
  (the separate clause B:sec3:M-energy; admissibility is linear, so δM ∈ M²(π)). The Lean object:
  for Θ, Θ' ∈ `HVecCand D n m` (X, Y, M square integrable and ℱₖ-measurable at the nodes,
  integrands Z_{c,i} ∈ H square integrable and ℱᵢ-measurable, M₀ = 0 a.s., E[ΔMᵢ | ℱᵢ] = 0 and
  ⟪Iᵢ U, ΔMᵢ⟫ = 0 for every square-integrable ℱᵢ-measurable U),
  Dpi Θ Θ' = sup'_{k ≤ N} Σₐ E(X_{a,k} − X'_{a,k})² + sup'_{k ≤ N} Σ_c E(Y_{c,k} − Y'_{c,k})²
  + Σ_{i<N} D.τ Σ_c E‖Z_{c,i} − Z'_{c,i}‖²_H + Σ_c E(M_{c,N} − M'_{c,N})². Norms: squared
  Euclidean norms as coordinate sums; at the Lévy integrand space H = ℝᵈ ⊕₂ L²(ν) (`WithLp 2`, the
  L² product) the integrand term is E|δZᵢ|²_F + E‖δUᵢ‖²_{L²(ν; ℝᵐ)} (`Dpi_eq_fst_add_snd`), the
  printed channel norms, so each node term is the squared Hilbert product norm of ℋ; the maximum
  norm of `TupleH` does not enter. Representation choices: a function of two candidates, the
  paper's Dπ being `Dpi Θ̂ Θπ.cand` with Θπ an exact solution supplied by the statements
  (`IsScheme`, `Follows C T`, X₀ = ξ₀); the weight is the drivers' step D.τ, which is T/N at
  `levyL2GridDriversEnl … (hτ : 0 < T / N) N`, the drivers every clause uses; the integrands are
  paired per backward row in ℝᵈ ⊕₂ L²(ν) through `integrandCoordEquiv`; every square is integrable
  by the `MemLp` fields, so no junk value is reached. The identification of M^π as the
  Kunita–Watanabe orthogonal term (lines 31–32) is not part of the definition: it follows from
  (3.2) and the uniqueness of Lemma 3.4 (B:lem:kw), as the scope note says (see Findings 1).
  Changed since the reading at `3abc637a`: the introduction now names the admissible
  orthogonal-martingale component (lines 37–38), so the `HVecCand` domain is read off (1.2)
  itself rather than only from §3; the Lean term is unchanged. Docstring ("((1.2))", the formula)
  matches the term and the number. Audit b1–b8: no finding names it (b1 read it: no defect).
  Witness: none (definition clause). Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Dpi 6bf4d69a3da6b15ac324193278c37387 by=claude-auditor source=B:sec3:Spi@8e0a5777442f3ca8a5a3d047c5fda37a669078ef89c832c3e815ec6ceec31e97 source=B:eq:Dpi@d76fbbd57600443503a8752e09b98dbd0829ee91c126e624974b74cda8990662 -->

* `APosteriori.CoupledFBSDEJ.HVecCand.Epi` (`B:sec3:candidate-evaluation`, `B:def:Epi`,
  `B:eq:intro-epi`, `B:sec9:heldout-loss`). Reading at `8d96ee2b`. B:sec3:candidate-evaluation
  (body.tex 509–512): the estimator is defined for any Θ̂ ∈ 𝒮_π, which need not satisfy the
  scheme (3.1)–(3.2); b̂ᵢ, σ̂ᵢ, ĥᵢ, f̂ᵢ are the coefficients evaluated along Θ̂ at its own law
  μ̂ᵢ = Law(X̂ᵢ, Ŷᵢ, Ẑᵢ, Ûᵢ) (at tᵢ, by the pattern of lines 331–341 and 461–466). B:def:Epi
  (body.tex 514–526, Definition 3.7): r₀ˣ = X̂₀ − ξ₀, r_Tʸ = Ŷ_N − g(X̂_N, Law X̂_N),
  Cˣᵢ = X̂_{i+1} − X̂₀ − Σ_{j≤i}(b̂ⱼτ + σ̂ⱼΔWⱼ + ∫_E ĥⱼ ΔÑⱼ),
  Cʸᵢ = Ŷ_{i+1} − Ŷ₀ + Σ_{j≤i}(f̂ⱼτ − ẐⱼΔWⱼ − ∫_E Ûⱼ ΔÑⱼ) − M̂_{i+1}, and
  Eπ = E|r₀ˣ|² + E|r_Tʸ|² + max_{0≤i≤N−1} E|Cˣᵢ|² + max_{0≤i≤N−1} E|Cʸᵢ|². B:eq:intro-epi
  (body.tex 49–55, (1.3)): the same four terms with max_{i<N}, Cˣ and Cʸ "the accumulated defects
  of the candidate in the forward and backward equations". B:sec9:heldout-loss (body.tex
  1826–1829): of this paragraph only "The own-law score Eπ also detects forward defects" (1829)
  concerns Eπ: Eπ contains r₀ˣ and Cˣ read at the candidate's own laws. The Lean object: for a
  candidate Θ ∈ `HVecCand D n m` over drivers with integrands in ℝᵈ ⊕₂ L²(ν), `C : Coeffs ν n m d`,
  T and ξ₀ : Fin n → Ω → ℝ, Epi = Σₐ E(X_{a,0} − ξ₀ₐ)² + Σ_c E(Y_{c,N} − g(X_N, Law X_N)_c)²
  + sup'_{i<N} Σₐ E(resX i a)² + sup'_{i<N} Σ_c E(resY i c)², with
  resX i a = X_{a,i+1} − X_{a,0} − Σ_{j≤i}(D.τ b_{a,j} + Iⱼ(σ_{a·}, h_a)ⱼ) and
  resY i c = Y_{c,i+1} − Y_{c,0} + Σ_{j≤i}(D.τ f_{c,j} − Iⱼ Z_{c,j}) − M_{c,i+1} (`cum … i.succ`
  sums j ≤ i), the coefficients from `evalB`/`evalS`/`evalF` of `Θ.toTuple` at
  gridPt T N j = jT/N, at the node state and its `lawP2` (the image law of the full tuple), and g
  at X_N and Law X_N (`evalG`); Θ carries no scheme hypothesis. Norms: squared Euclidean norms as
  coordinate sums; no norm on `TupleH` enters. Representation choices: N ≥ 1 (`NeZero N`); Iⱼ is
  the abstract L² step of the drivers, the Brownian plus compensated-Poisson increment over
  (tⱼ, tⱼ₊₁] at `levyL2GridDriversEnl`, whose D.τ is T/N (the weight D.τ and the times jT/N agree
  only there, which is every use); the definition is total: `HGridDrivers.incr` is 0 on an
  integrand that is not square integrable and ℱⱼ-measurable, and the Bochner integral of a
  non-integrable square is 0, so where the paper's Eπ is +∞ or undefined the Lean value is a
  finite junk value; the joint Borel measurability with the node Lipschitz and terminal bounds,
  which the statements assume, exclude that branch (`Epi_apostOf_follower`); ξ₀ is any coordinate
  function. The held-out sentence is read, as the scope note says, as its definitional content;
  its formal content, Eπ ≥ E|r₀ˣ|² + maxᵢ E|Cˣᵢ|² (so a nonzero forward defect makes Eπ
  positive), is immediate from the nonnegative summands and no clause states it (Findings 2).
  Changed since the reading at `3abc637a`: only line numbers (509–512, 514–526, 49–55,
  1826–1829); the content is the same. Docstring (Definition 3.7, the formula) matches the term
  and the number; so do those of `resX`, `resY`. Audit b1–b8: no finding names it (b1 and b2 read
  it: no defect). Witness: none (definition clause). Verdict: faithful with representation
  choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi a7f7ee61e5ea851a63d6b8aed4cc89c4 by=claude-auditor source=B:def:Epi@929f6767b47bc647123b4aa587c8a1ff71d66e3d0004f5fb4a3f186b0b05fa58 source=B:sec3:candidate-evaluation@f0b90278a08b99c51d3ffd827e0e8ce54f5be660a85691f9b83381139ddbb7a6 source=B:sec9:heldout-loss@e6678d8c1af75acea37223826abbe27ce34950465f9ba30114e05713856736a4 source=B:eq:intro-epi@cc34a5faed942e1ddb1fb77307609e7939a0112c04d5b3fb49f90db29b316388 -->

* `APosteriori.CoupledFBSDEJ.HVecCand.EpiPlug` (`B:sec3:zero-M-scoring`). Reading at `8d96ee2b`.
  B:sec3:zero-M-scoring as above; the scores of §6.2 are Eπ^plug(ϱ^A), and Proposition C.2
  (appendices.tex 804–811) defines Eπ^plug(ϱ) as (3.8) with μ̂_i replaced by ϱ_i in every interior
  coefficient evaluation and Law X̂_N by ϱ_N in the terminal datum. The definition:
  Σ_a E|X_{a,0} − ξ_{0,a}|² + Σ_c E|Y_{c,N} − g(X_N, ρ)_c|² + max_{i<N} Σ_a E|Cˣ_{a,i}(ϱ)|² +
  max_{i<N} Σ_c E|Cʸ_{c,i}(ϱ)|², with `resXAt`, `resYAt` reading b, (σ, h), f at (t_j, Θ_j, ϱ_j);
  at the candidate's own laws it is `Epi` by `rfl` (`EpiPlug_lawFlow`). Representation choices:
  ϱ : Fin N → P₂(H), ρ ∈ P₂(ℝⁿ); coordinate sums for squared norms; M̂ ≡ 0 enters through the
  candidate, as for `resYAt`. Since the audit (b6 Finding 1): resolved, as for `resYAt`. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.EpiPlug bc771bf150222c6d03d370f8249cef71 by=claude-auditor source=B:sec3:zero-M-scoring@d85bc9b6166ac19c96b614bc4ffdaf141d0093de461b8e4c16a8fc0d79b5a5ca -->

* `APosteriori.CoupledFBSDEJ.HVecCand.resYAt` (`B:sec3:zero-M-scoring`). Reading at `8d96ee2b`.
  B:sec3:zero-M-scoring (body.tex 1258 col 31 to 1260 col 83): "These solvers learn only
  (Ŷ, Ẑ, Û); X̂ is generated by the forward recursion, and scoring sets M̂ ≡ 0 as in Definition
  3.7, so any remaining backward variation appears in C_i^Y"; the score is Eπ^plug(ϱ^A) (1248,
  1251–1252; Table 3, "M̂ ≡ 0"). The definition: Cʸ_i(ϱ) = Y_{c,i+1} − Y_{c,0} +
  Σ_{j≤i} (τ f(t_j, Θ_j, ϱ_j)_c − I_j(Z_{c·,j}, U_{c,j})) − M_{c,i+1}, i.e. (3.7) with ϱ_j in the
  interior coefficient as Proposition C.2 prescribes and −M̂_{i+1} as Definition 3.7 prints it. At
  a candidate with M ≡ 0 (sec8_split_rollout, _c1 produce one) the path is
  Ŷ_{i+1} − Ŷ_0 + Σ_{j≤i}(f̂_jτ − Ẑ_jΔW_j − ∫Û_jΔÑ_j), so all backward variation not carried by
  (Ẑ, Û) appears in Cʸ, as printed. Representation choices: the convention M̂ ≡ 0 is not built into
  the definition but is the evaluation at a candidate with M = 0, as the scope note says;
  coordinatewise; τ = D.τ; I_j through `D.incr`, the genuine increment for the square-integrable
  adapted integrands of an `HVecCand`. Since the audit (b6 Finding 1, COVERAGE GAP: the entry
  pinned the training estimator) the entry pins the scoring estimator's backward path, read at a
  candidate with M = 0; and its number is now §6.2 (b6 Finding 6, its part on this claim):
  resolved. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resYAt 968a215001062602e91339b3a09bd556 by=claude-auditor source=B:sec3:zero-M-scoring@d85bc9b6166ac19c96b614bc4ffdaf141d0093de461b8e4c16a8fc0d79b5a5ca -->

* `APosteriori.CoupledFBSDEJ.HVecCand.toTuple` (`B:sec3:candidate-evaluation`). Reading at
  `8d96ee2b`. B:sec3:candidate-evaluation (body.tex 509–512): as in the `Epi` entry; the passage
  prints no object corresponding to `toTuple`. The Lean object: the vector tuple with the
  candidate's X, Y, Z, M and their measurability, M₀ = 0, martingale and orthogonality fields, and
  zero coefficient fields b, s, f, g. It is plumbing that lets the evaluations defined on
  `HVecTuple` act on a candidate: `nodeState`, `evalB`, `evalS`, `evalF`, `evalG` read only X, Y
  and Z (`xAt`, `yAt`, `zuAt`), never the zero fields, so the coefficients along the candidate are
  those of C at its own state and laws. Representation choice: the zero fields are placeholders
  and never enter Eπ (the follower, `HVecCand.follower`, carries the coefficient values of C).
  Norms: none. Docstring matches the term. Audit b1–b8: no finding names it (b2 checked that the
  zero fields do not leak). Witness: none (definition clause). Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.toTuple 525c8cb32cec566a3653a96cb3fb17e0 by=claude-auditor source=B:sec3:candidate-evaluation@f0b90278a08b99c51d3ffd827e0e8ce54f5be660a85691f9b83381139ddbb7a6 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.evalB` (`B:sec3:candidate-evaluation`). Reading at
  `8d96ee2b`. B:sec3:candidate-evaluation (body.tex 509–512): b̂ᵢ = b(tᵢ, X̂ᵢ, Ŷᵢ, Ẑᵢ, Ûᵢ, μ̂ᵢ) with
  μ̂ᵢ the candidate's own law. The Lean object: evalB C T i a ω =
  (C.b (gridPt T N i) (nodeState i ω) (lawP2 μ (nodeState i)))_a for i < N, tᵢ = iT/N.
  Representation choices: the coordinate a of ℝⁿ; `lawP2` is the image law because the node
  state is square integrable (`memLp_nodeState`), so its δ₀ fallback is not reached; the node
  time iT/N is the paper's tᵢ for drivers of step T/N; C is read pointwise at the node, the
  representative of Convention 3.1. Norms: none. Docstring matches. Audit b1–b8: no finding names
  it (b2: no defect). Witness: none (definition clause). Verdict: faithful with representation
  choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalB ef6fb23f8deb1e5a04f0e0554bdba48f by=claude-auditor source=B:sec3:candidate-evaluation@f0b90278a08b99c51d3ffd827e0e8ce54f5be660a85691f9b83381139ddbb7a6 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.evalF` (`B:sec3:candidate-evaluation`). Reading at
  `8d96ee2b`. B:sec3:candidate-evaluation (body.tex 509–512): f̂ᵢ = f(tᵢ, X̂ᵢ, Ŷᵢ, Ẑᵢ, Ûᵢ, μ̂ᵢ). The
  Lean object: evalF C T i c ω = (C.f (gridPt T N i) (nodeState i ω) (lawP2 μ (nodeState i)))_c.
  Representation choices: as for `evalB` (coordinate c of ℝᵐ; image law; node time iT/N).
  Norms: none. Docstring matches. Audit b1–b8: no finding names it (b2: no defect). Witness: none
  (definition clause). Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalF ebc4dc6ceb82f33ab6785977b1edff47 by=claude-auditor source=B:sec3:candidate-evaluation@f0b90278a08b99c51d3ffd827e0e8ce54f5be660a85691f9b83381139ddbb7a6 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.evalS` (`B:sec3:candidate-evaluation`). Reading at
  `8d96ee2b`. B:sec3:candidate-evaluation (body.tex 509–512): σ̂ᵢ ∈ ℝ^{n×d} and ĥᵢ ∈ L²(ν; ℝⁿ),
  evaluated at (tᵢ, Θ̂ᵢ, μ̂ᵢ), enter Cˣ through σ̂ⱼΔWⱼ + ∫_E ĥⱼ ΔÑⱼ. The Lean object:
  evalS C T i a ω is the coordinate a, under `integrandCoordEquiv ν (Fin n) (Fin d)`, of
  (σ, h)(gridPt T N i, nodeState i ω, lawP2 μ (nodeState i)): the pair (row a of σ, coordinate a of
  h) in ℝᵈ ⊕₂ L²(ν), whose increment Iⱼ at the Lévy driver is (σ̂ⱼΔWⱼ)_a + ∫(ĥⱼ)_a ΔÑⱼ, as
  printed (row, not column, of σ). Representation choices: σ and h paired per forward coordinate;
  as for `evalB` otherwise. Norms: the norm of ℝᵈ ⊕₂ L²(ν) is the L² product norm (only used
  through the isometry of Iⱼ). Docstring matches. Audit b1–b8: no finding names it (b2: no
  defect). Witness: none (definition clause). Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalS faf457932757e4d6d21c05aaa963ad9d by=claude-auditor source=B:sec3:candidate-evaluation@f0b90278a08b99c51d3ffd827e0e8ce54f5be660a85691f9b83381139ddbb7a6 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.nodeState` (`B:sec3:candidate-evaluation`). Reading at
  `8d96ee2b`. B:sec3:candidate-evaluation (body.tex 511–512): the tuple (X̂ᵢ, Ŷᵢ, Ẑᵢ, Ûᵢ) ∈ ℋ
  whose law is μ̂ᵢ. The Lean object: nodeState i ω = (xAt i ω, yAt i ω, (zuAt i ω).1, (zuAt i ω).2)
  ∈ `TupleH ν n m d`, i < N, with xAt = (X_{a,i})ₐ ∈ ℝⁿ, yAt = (Y_{c,i})_c ∈ ℝᵐ and zuAt the
  point of ℝ^{m×d} ⊕₂ L²(ν; ℝᵐ) whose coordinate c is the integrand (Z_{c·,i}, U_{c,i}) of
  backward coordinate c. Norms: `TupleH` carries the maximum of its channel norms, not ‖·‖_ℋ of
  lines 165–170; no norm of `TupleH` is used by the evaluations or by Eπ, the law lies in
  P₂(TupleH), the same set of laws as P₂(ℋ) because max ≤ ‖·‖_ℋ ≤ 2·max, and where distances of
  node states are taken (`channelSq_nodeState_sub`, `w2H_nodeState_sq_le`) they are the Hilbert
  norm `channelSq` and its W₂, `w2H`. Representation choices: U assembled from its m coordinates;
  the max-norm product type for ℋ. Docstring matches. Audit b1–b8: no finding names it (b2 tried
  the max-norm attack: no defect). Witness: none (definition clause). Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.nodeState 075d5169acd54249fffff1b9062fe3a7 by=claude-auditor source=B:sec3:candidate-evaluation@f0b90278a08b99c51d3ffd827e0e8ce54f5be660a85691f9b83381139ddbb7a6 -->

* `APosteriori.PathCand` (`B:ssec:matched`). Reading at `8d96ee2b`. The values of a candidate on
  P sample paths: forward states X_{p,a,k} and backward states Y_{p,c,k} at the nodes k ≤ N, the
  integrand pair (Z_{p,c·,i}, U_{p,c,i}) ∈ ℝᵈ ⊕₂ L²(ν) of each backward coordinate at each step
  i < N, and the orthogonal-martingale values M_{p,c,k} at the nodes. These are the five components
  of a candidate of S_π (§3) realised on paths. Representation choices: Z and U of a
  coordinate are packed in one element of ℝᵈ ⊕₂ L²(ν), as in `HVecCand`; U values are L²(ν)
  classes (the cosine-basis fields of §6.1.4 are such elements); no adaptedness, integrability or
  admissibility, which are properties of random variables, not of realised values. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.PathCand 916f4965378d90ea0000000000000000 by=claude-auditor -->

* `APosteriori.PathCand.M` (`B:ssec:matched`). Reading at `8d96ee2b`. The projection to the values
  M_{p,c,k} of the orthogonal-martingale component at the nodes (perturbed in the M-mode).
  Verdict: faithful.
  <!-- def-review: APosteriori.PathCand.M 88682e1c766f18dff7495879c0e9f82b by=claude-auditor -->

* `APosteriori.PathCand.SolvesAt` (`B:ssec:matched`). Reading at `8d96ee2b`. On every path:
  X_{p,0} = ξ_{p,0};
  X_{p,i+1} = X_{p,i} + τ b(t_i, Θ_{p,i}, ϱ_i) + I_{p,i}(σ, h)(t_i, Θ_{p,i}, ϱ_i);
  Y_{p,i+1} = Y_{p,i} − τ f(t_i, Θ_{p,i}, ϱ_i) + I_{p,i}(Z_{p,i}, U_{p,i}) + M_{p,i+1} − M_{p,i};
  Y_{p,N} = g(X_{p,N}, ρ); M_{p,0} = 0: the scheme (3.1)–(3.2) on a sampled path with laws replaced
  by inputs. Used at the Dirac laws of the exact means for the exact tuple. Admissibility of M is
  absent, being a property of the random M. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.PathCand.SolvesAt 04f2a020edcb5e710000000000000000 by=claude-auditor -->

* `APosteriori.PathCand.SolvesAt.mk` (`B:ssec:matched`). Reading at `8d96ee2b`. The constructor
  of `SolvesAt` from its five fields (initial, forward, backward, terminal, martingale_zero), no
  more. Verdict: faithful.
  <!-- def-review: APosteriori.PathCand.SolvesAt.mk af91ed08d2642f4f0000000000000000 by=claude-auditor -->

* `APosteriori.PathCand.X` (`B:ssec:matched`). Reading at `8d96ee2b`. The projection to the
  forward states X_{p,a,k} : Fin P → Fin n → Fin (N + 1) → ℝ, the sampled X̂ at every node.
  Verdict: faithful.
  <!-- def-review: APosteriori.PathCand.X fa77f6bc4538afc05d638fc41cf2a49c by=claude-auditor -->

* `APosteriori.PathCand.Y` (`B:ssec:matched`). Reading at `8d96ee2b`. The projection to the
  backward states Y_{p,c,k} at every node, the sampled Ŷ. Verdict: faithful.
  <!-- def-review: APosteriori.PathCand.Y 88682e1c766f18df661e898156674e18 by=claude-auditor -->

* `APosteriori.PathCand.Z` (`B:ssec:matched`). Reading at `8d96ee2b`. The projection to the
  integrand pairs (Z_{p,c·,i}, U_{p,c,i}) ∈ ℝᵈ ⊕₂ L²(ν) at the steps i < N, the sampled (Ẑ, Û) of
  each backward coordinate; the name covers both integrands. Verdict: faithful with representation
  choices (the packing of PathCand).
  <!-- def-review: APosteriori.PathCand.Z 9abd7c9b9a5ca5e7115795ce0e8c929f by=claude-auditor -->

* `APosteriori.PathCand.cvEstimate` (`B:ssec:matched`). Reading at `8d96ee2b`. `estimate` with the
  interior coefficients read at the Dirac laws of the m̂_i and the terminal datum at the Dirac law
  of the terminal mean: Êπ under the control-variate law convention. Representation choices: the
  law input is the Dirac law at the control-variate mean; it carries that mean, so it is the
  printed convention for coefficients whose law dependence is through the mean (the linear
  benchmark, `tupleMean_dirac`, `barycentre_dirac`), the only use made of it. Verdict: faithful
  with representation choices.
  <!-- def-review: APosteriori.PathCand.cvEstimate 20285bd1c3f6baad591c87ff90718ce5 by=claude-auditor -->

* `APosteriori.PathCand.cvMean` (`B:ssec:matched`). Reading at `8d96ee2b`. m̂_i = m^π_i +
  (1/P)Σ_p (Θ_{p,i} − Θπ_{p,i}) ∈ H: the exact mean of the unperturbed benchmark plus the sampled
  change in mean the candidate produces against the exact tuple on the same paths (976–981;
  Remark C.3, "the known deterministic mean as a baseline and ... the candidate's mean shift on
  the scoring batch"). Representation choices: the whole node-state mean is shifted, of which the
  benchmark reads only the state component; m^π is a parameter. Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.PathCand.cvMean cab0d2ce726f5b1ae42b681d74754b81 by=claude-auditor -->

* `APosteriori.PathCand.cvMeanT` (`B:ssec:matched`). Reading at `8d96ee2b`. The terminal analogue
  m^π_N + (1/P)Σ_p (X_{p,N} − Xπ_{p,N}) ∈ ℝⁿ, read by the terminal datum's law argument. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.PathCand.cvMeanT bddfbf0c52d3ff9a993972b33165f777 by=claude-auditor -->

* `APosteriori.PathCand.estimate` (`B:ssec:matched`). Reading at `8d96ee2b`. (1/P)Σ_p |X_{p,0} −
  ξ_{p,0}|² + (1/P)Σ_p |Y_{p,N} − g(X_{p,N}, ρ)|² + max_{i<N} (1/P)Σ_p |Cˣ_{p,i}|² +
  max_{i<N} (1/P)Σ_p |Cʸ_{p,i}|², squared norms as coordinate sums: (3.8) with each expectation
  replaced by the path average and the laws by the inputs ϱ, ρ. Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.PathCand.estimate dced1495cb9c5c0bd4e71e2eb72098ab by=claude-auditor -->

* `APosteriori.PathCand.fwdIntegrand` (`B:ssec:matched`). Reading at `8d96ee2b`. The coordinate a
  of (σ(t_i, Θ_{p,i}, ϱ_i), h(t_i, Θ_{p,i}, ϱ_i)), i.e. (σ_{a·}, h_a) ∈ ℝᵈ ⊕₂ L²(ν), at
  t_i = iT/N and the law input ϱ_i: the integrand whose increment σ̂_jΔW_j + ∫ĥ_jΔÑ_j enters (3.6).
  Verdict: faithful with representation choices (law input in place of the own law, packing).
  <!-- def-review: APosteriori.PathCand.fwdIntegrand 3092b1f6ea95ddbf4b25bdb7b8aac888 by=claude-auditor -->

* `APosteriori.PathCand.mk` (`B:ssec:matched`). Reading at `8d96ee2b`. The constructor of
  `PathCand` from the four value families X, Y, Z, M, with no further data or condition. Verdict:
  faithful.
  <!-- def-review: APosteriori.PathCand.mk b95b51b4f6e518330000000000000000 by=claude-auditor -->

* `APosteriori.PathCand.nodeState` (`B:ssec:matched`). Reading at `8d96ee2b`. The node state
  Θ_{p,i} = (X_{p,i}, Y_{p,i}, Z_{p,i}, U_{p,i}) ∈ H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ), the
  per-coordinate integrand pairs reassembled by the isometry `integrandCoordEquiv`: the point at
  which Definition 3.7 evaluates the coefficients along the candidate, as `HVecTuple.nodeState`
  on each path. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.PathCand.nodeState 159398d9eaada935a806eada7d7f3cdc by=claude-auditor -->

* `APosteriori.PathCand.resX` (`B:ssec:matched`). Reading at `8d96ee2b`. On path p,
  Cˣ_{p,i} = X_{p,i+1} − X_{p,0}
  − Σ_{j≤i} (τ b(t_j, Θ_{p,j}, ϱ_j) + I_{p,j}(σ, h)(t_j, Θ_{p,j}, ϱ_j)), τ = T/N, coordinate a:
  (3.6) on a sampled path with the realised increments I_{p,j} and the law inputs ϱ_j. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.PathCand.resX 80b9d210e40d90611b2a84d34516a1e5 by=claude-auditor -->

* `APosteriori.PathCand.resY` (`B:ssec:matched`). Reading at `8d96ee2b`. On path p,
  Cʸ_{p,i} = Y_{p,i+1} − Y_{p,0} + Σ_{j≤i} (τ f(t_j, Θ_{p,j}, ϱ_j) − I_{p,j}(Z_{p,j}, U_{p,j}))
  − M_{p,i+1}, coordinate c: (3.7) on a sampled path, keeping −M̂_{i+1} (so the M-mode enters
  here only). Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.PathCand.resY 4e9d26633493c89d87056ff497800ab4 by=claude-auditor -->

* `APosteriori.PathCand.trueError` (`B:ssec:matched`). Reading at `8d96ee2b`. Against a second
  `PathCand` and a step τ: max_k (1/P)Σ_p |δX_{p,k}|² + max_k (1/P)Σ_p |δY_{p,k}|² +
  Σ_i τ (1/P)Σ_p Σ_c ‖δ(Z, U)_{p,c,i}‖² + (1/P)Σ_p |δM_{p,N}|², k ≤ N, i < N: (1.2) (body.tex
  41–46) with path averages; the integrand term is |δZ|²_F + ‖δU‖²_{L²(ν)}. The clause supplies
  τ = T/N and the exact tuple as the second argument. Verdict: faithful with representation
  choices.
  <!-- def-review: APosteriori.PathCand.trueError f800b6bb9328a4d90970499b6d223f9c by=claude-auditor -->

* `APosteriori.PathCand.xAt` (`B:ssec:matched`). Reading at `8d96ee2b`. The vector
  X_{p,k} = (X_{p,a,k})_a ∈ ℝⁿ (EuclideanSpace), so |·| is the Euclidean norm of (1.2) and (3.8).
  Verdict: faithful.
  <!-- def-review: APosteriori.PathCand.xAt 90a18ef5775b60c8b7182c97dcba1021 by=claude-auditor -->

* `APosteriori.contErr` (`B:def:Dc`). Reading at `8d96ee2b`. B:def:Dc (body.tex 714–726, with
  709–712): under Assumptions 2.2–2.5 the continuous system has a unique solution Θ ∈ 𝒮, and
  for Θ̂ ∈ 𝒮_π, Dc := max_{0≤i≤N−1} sup_{t∈[tᵢ,tᵢ₊₁]} (E|X̂ᵢ − X_t|² + E|Ŷᵢ − Y_t|²)
  + E|X̂_N − X_T|² + E|Ŷ_N − Y_T|² + Σ_{i<N} E∫_{tᵢ}^{tᵢ₊₁}(|Ẑᵢ − Z_t|²_F + ‖Ûᵢ − U_t‖²_{L²(ν)}) dt
  + E|M̂_N|², the last term the candidate's orthogonal martingale, which has no continuous
  counterpart (724–725). The Lean object: contErr T X Y Z U Θ ∈ [0, ∞] =
  ⨆_{i<N} ⨆_{t ∈ [gridPt T N i, gridPt T N (i+1)]} (∫⁻‖xAt i − X_t‖ₑ² + ∫⁻‖yAt i − Y_t‖ₑ²)
  + ∫⁻‖xAt N − X_T‖ₑ² + ∫⁻‖yAt N − Y_T‖ₑ² + Σᵢ ∫⁻_ω ∫⁻_{t∈[tᵢ,tᵢ₊₁]} (‖Ẑᵢ − zMat Z ω t‖ₑ²
  + ‖Ûᵢ − uFib ν U ω t‖ₑ²) + Σ_c ∫⁻‖M_{c,N}‖ₑ²; `i + 1` elaborates in ℕ (↑i + 1), so the last cell
  is [t_{N−1}, T], not a wrapped one. Norms: Euclidean on ℝⁿ, ℝᵐ (`stateVec`, `xAt`, `yAt`),
  Frobenius on ℝ^{m×d} (`EuclideanSpace` on pairs), L²(ν; ℝᵐ) on U (`uFib`, an Lp), Euclidean on
  M_N: the printed channel norms (the integrand term is the squared Hilbert distance of the (Z, U)
  channels); the maximum norm of `TupleH` does not enter. Representation choices: the comparator
  is any coordinate family (X, Y, Z, U), the solution being supplied by the statements that use
  contErr; values in [0, ∞] as lintegrals, so no Bochner junk (the printed quantity is finite for
  Θ ∈ 𝒮, Θ̂ ∈ 𝒮_π); `uFib` is 0 where e ↦ U_t(ω, e) is not in L²(ν), a dt ⊗ dP-null set for
  U ∈ H²_N; closed cells overlap on a null set; the drivers D' are generic and the value does not
  read D'.τ (the cells use T/N); M̂_N is measured against 0, as 724–725 say. Changed since the
  earlier reading (Definition 6.1 at body.tex 827–834): now Definition 5.1 at 714–726, display
  unchanged, and the docstring cites Definition 5.1. Docstring matches the term. Audit b1–b8: no
  finding names it (b3 read it, the Fin-wrap attack failed). Witness: none (definition clause).
  Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.contErr 024df5d2d23de1e6bdee2f17fa8cabba by=claude-auditor source=B:def:Dc@3d9a637042d86bd68436cc209af2031d96815c36ee4b5b87a86a840e894e4a84 -->

* `MVFBSDEJ.WellPosedness.Spec.JointBorel` (`B:sec2:coefficients`). Reading at `8d96ee2b`.
  B:sec2:coefficients (body.tex 154–187), the part this predicate reads: "All five coefficients
  are deterministic and jointly Borel measurable in their displayed arguments" (181–182), the
  arguments being [0, T] × ℋ × P₂(ℋ) for b, σ, h, f (h into L²(ν; ℝⁿ)) and ℝⁿ × P₂(ℝⁿ) for g
  (171–180), with ℋ given the Hilbert product norm ‖θ‖²_ℋ = |x|² + |y|² + |z|²_F + ‖u‖²_{L²(ν)},
  "which fixes the metric of W₂ on P₂(ℋ)" (165–170). The Lean predicate: for ψ ∈ {b, σ, h, f},
  p ↦ ψ(p.1, p.2.1, p.2.2) is measurable from the Borel σ-algebra of
  `Set.Icc 0 T × TupleH ν n m d × TupleP2WH ν n m d` to the Borel σ-algebra of the codomain
  (`Lp (EuclideanSpace ℝ (Fin n)) 2 ν` for h), and p ↦ g(p.1, p.2) from the Borel σ-algebra of
  `EuclideanSpace ℝ (Fin n) × P2W (EuclideanSpace ℝ (Fin n))`. Norms: `TupleP2WH` is P₂(H) with
  the pseudometric `w2H`, the W₂ distance of the image laws under `toL2` into
  `TupleL2 = WithLp 2 (ℝⁿ × WithLp 2 (ℝᵐ × WithLp 2 (ℝ^{m×d} × L²(ν; ℝᵐ))))`, whose squared norm is
  `channelSq` = |x|² + |y|² + |z|²_F + ‖u‖² (`norm_toL2_sq`): the printed Hilbert product norm
  and its W₂; the ℋ factor carries the product (max-norm) topology, which is the topology of
  ‖·‖_ℋ, so its Borel sets are those of the passage; `P2W ℝⁿ` carries `w2P` of the Euclidean norm.
  Representation choices: "jointly Borel" is read as Borel for the product topology, which equals
  the product of the Borel σ-algebras because [0, T], ℋ and P₂(ℋ) are separable for the σ-finite,
  countably generated ν the predicate assumes (instance arguments, the basis of §2.1); time is the
  subtype [0, T]; "deterministic" is carried by `Coeffs` (no sample argument). Changed since the
  reading at `9d76681b` (lines 169–188, which referred to the companion paper): the passage now
  prints the channel norms and the Hilbert product norm fixing W₂; JointBorel was already stated
  over `TupleP2WH`, so it matches the new text without change. Docstring matches the term; its
  "(2.3)" is the well-posedness paper's display number, not a number of B (Findings 3).
  Satisfiable and not vacuous: `jointBorel_liMin`, `jointBorel_singularCoeffs` (dependency); no
  witness is named (definition clause). Audit b1–b8: no finding names it (b1: no defect). Verdict:
  faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel 6f73c7a1734b55b30000000000000000 by=claude-auditor source=B:sec2:coefficients@643a86b92707923cbc9406c7e2fe8c99ae27a45f6b201da71c6cbd3f147bd298 -->

* `MVFBSDEJ.WellPosedness.System.Coeffs` (`B:sec2:coefficients`). Reading at `8d96ee2b`.
  B:sec2:coefficients (body.tex 154–187): ℋ := ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ) with |·| Euclidean
  on every ℝʲ, |z|²_F = Σ z²ᵢⱼ and ‖u‖²_{L²(ν)} = ∫|u(e)|² ν(de) (154–164); ℋ given the Hilbert
  product norm, fixing W₂ on P₂(ℋ) (165–170); b : [0, T] × ℋ × P₂(ℋ) → ℝⁿ, σ → ℝ^{n×d},
  h → L²(ν; ℝⁿ), f → ℝᵐ, g : ℝⁿ × P₂(ℝⁿ) → ℝᵐ (171–180); deterministic and jointly Borel
  (181–182); the notation h(t, θ, μ)(e) = h(t, θ, e, μ) and its value at (s, Θ⁻_s, μ⁻_s)
  (182–187). The Lean object: a structure of five maps, b : ℝ → TupleH → P2 TupleH →
  EuclideanSpace ℝ (Fin n), σ → EuclideanSpace ℝ (Fin n × Fin d) (Euclidean on pairs = Frobenius),
  h → Lp (EuclideanSpace ℝ (Fin n)) 2 ν, f → EuclideanSpace ℝ (Fin m), and
  g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m); no
  sample argument, so deterministic; no measurability field (that is `JointBorel`). Norms: the
  channel spaces carry exactly the printed channel norms; `TupleH` carries their maximum, not
  ‖·‖_ℋ, but inside `Coeffs` the norm of ℋ enters only through the finite-second-moment condition
  defining `P2 TupleH`, and for the equivalent norms (max ≤ ‖·‖_ℋ ≤ 2·max) that is the same set of
  laws; no metric on P₂(ℋ) is part of `Coeffs` (the Hilbert W₂ is supplied where it is used:
  `TupleP2WH` in `JointBorel`, `w2H` in Assumption 2.3), so no clause reads a max-norm W₂ through
  it. Representation choices: time over ℝ (only [0, T] enters the statements); the law space is
  `P2` over the product σ-algebra of `TupleH`, the Borel σ-algebra under the σ-finite, countably
  generated ν the statements assume (`Coeffs` itself takes any ν); h is an L²(ν)-valued map, and
  the pointwise reading h(t, θ, e, μ) of 182–187 is notation, realised along a solution through
  the jointly measurable representative of the solution notion (`PaperAdmissible`,
  B:eq:mvfbsdej), not part of `Coeffs`. Changed since the reading at `9d76681b`: the passage now
  prints the norms of ℋ itself; `Coeffs` has no norm of its own on ℋ and is unaffected. Docstring
  matches the term; its "(1.1)" (the system) is also (1.1) of B. Audit b1–b8: no finding names it
  (b1: no defect). Witness: none (definition clause; any five maps inhabit it). Verdict: faithful
  with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs fd49e3c7112f41550000000000000000 by=claude-auditor source=B:sec2:coefficients@643a86b92707923cbc9406c7e2fe8c99ae27a45f6b201da71c6cbd3f147bd298 -->

* `APosteriori.CoupledFBSDEJ.HVecCand.scalarBenchEpi` (definition; used by
  rem_exact_effectivity_completed). Reading at `8d96ee2b` against Definition 3.7 (body.tex
  508–526) for the benchmark of §6.1.1 (892–906) at m = n = d = 1, G = 1. Definition 3.7:
  Eπ = E|r₀ˣ|² + E|r_Tʸ|² + maxᵢE|Cˣᵢ|² + maxᵢE|Cʸᵢ|², r₀ˣ = X̂₀ − ξ₀,
  r_Tʸ = Ŷ_N − g(X̂_N, Law X̂_N), Cˣᵢ = X̂_{i+1} − X̂₀ − Σ_{j≤i}(b̂ⱼτ + σ̂ⱼΔWⱼ + ∫ĥⱼΔÑⱼ),
  Cʸᵢ = Ŷ_{i+1} − Ŷ₀ + Σ_{j≤i}(f̂ⱼτ − ẐⱼΔWⱼ − ∫ÛⱼΔÑⱼ) − M̂_{i+1}, the coefficients along the
  candidate at its own law. The Lean term (IntegrandEffectivitySpan.lean 131–145) is exactly that
  sum with g = X_N + Ḡ E X_N, b̂ⱼ = ā E X̂ⱼ − β₁Ŷⱼ, (σ̂ⱼ, ĥⱼ) = (σ₀ − β₁Ẑⱼ, h₀ − β₁Ûⱼ),
  f̂ⱼ = β₂X̂ⱼ + c̄ E X̂ⱼ, the partial sums `cum` over j < i + 1, max over i < N, and the increment
  written D.incr j (·) (the driver's increment of an ℝ ⊕₂ K-valued integrand; 0 off the
  square-integrable adapted ones, never reached since the candidate's integrands and h₀ − β₁Û are
  adapted and square integrable). Representation choices: the integrand pair as one element of
  ℝ ⊕₂ K for a general inner-product space K (V ⊆ L²(ν) in use), the Brownian and jump increments
  as one increment map; the law entering only through E X̂ (the state-law specialisation, as
  printed: "the mean field enters only through E X"); ξ₀ : Ω → ℝ. The docstring matches the term;
  at K = L²(ν) it is HVecCand.Epi of benchCoeffs (HVecCand.Epi_benchCoeffs_one). New definition.
  Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.scalarBenchEpi 1be1b64d95af8c325ebef01cc4c3e515 by=claude-auditor -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.FollowsScalarBench` (definition; used by
  rem_exact_effectivity_completed). Reading at `8d96ee2b` against §6.1.1 (body.tex 892–906):
  b = āG⁺G E X − β₁GᵀY, σ = σ₀ − β₁GᵀZ, h(e) = h₀ − β₁GᵀU(e), f = β₂GX + c̄G E X,
  g = GX + ḠG E X, at G = 1 (G⁺G = Gᵀ = 1), read along a tuple at its own law (Definition 3.7,
  512). The Lean structure (IntegrandEffectivitySpan.lean 109–120) asserts, as equalities of
  functions at every node, bᵢ = ā E Xᵢ − β₁Yᵢ, sᵢ = (σ₀ − β₁Zᵢ, h₀ − β₁Uᵢ), fᵢ = β₂Xᵢ + c̄ E Xᵢ and
  g = X_N + Ḡ E X_N, for a tuple with one forward and one backward coordinate and integrands in
  ℝ ⊕₂ K. Representation choices: d = 1, σ₀ ∈ ℝ¹, h₀ ∈ K (any profile in the jump space: covers
  the mark-dependent profile of line 961 and h₀ ∈ V_J); no time dependence (the benchmark is
  autonomous); the law through E X only. At K = L²(ν) it is Follows (benchCoeffs …)
  (HVecTuple.follows_benchCoeffs_one_iff, for floors read as the integrand of the coordinate). The
  docstring matches the term. New definition. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.FollowsScalarBench e78b0ec8f46f3df80000000000000000 by=claude-auditor -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.FollowsScalarBench.mk` (constructor). Reading at
  `8d96ee2b`: the structure constructor, building FollowsScalarBench from its four equalities
  (b, s, f, g) and nothing else; it adds no content beyond the structure read above. New.
  Verdict: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.FollowsScalarBench.mk fc2ca50a8731ab990000000000000000 by=claude-auditor -->

* `APosteriori.TrainBatch.estimator` (definition; `B:sec8:training-bound`). Reading at `8d96ee2b`.
  B:sec8:training-bound (body.tex 1295–1322): the network drives the forward-Euler state, the
  McKean–Vlasov terms are read at the training batch's empirical laws, ρ̂_N of X̂_N and μ̂ᵢ of the
  interior tuple at node i < N; "Write Eπ^train for (3.8) with the interior coefficients evaluated
  at μ̂ᵢ, i < N, and the terminal datum evaluated at ρ̂_N" (1307–1308); Eπ^train ≤ max(1, T)𝓛. The
  Lean term (TrainingBatch.lean 165–171): (1/B)Σ_b(ΣₐE|X^{(b)}_{a,0} − ξ^{(b)}_{a,0}|² +
  Σ_cE|Y^{(b)}_{c,N} − g(X^{(b)}_N, ρ̂_N)_c|²) + maxᵢ(1/B)Σ_bΣₐE|Cˣᵢ|² + maxᵢ(1/B)Σ_bΣ_cE|Cʸᵢ|²,
  expectations [0, ∞]-valued integrals against a measure μ on the sample space, residual paths
  `resX`, `resY` at μ̂ⱼ (the empirical law of the batch's node states (X, Y, Z, U)), terminal datum
  at ρ̂_N, τ = T/N. This is (3.8) at the same-batch laws, with the expectation of each particle's
  squared residual averaged over the particles before the maximum over i, as (3.8) takes it.
  Representation choices: E as the particle average of μ-integrals (the batch mean at a Dirac μ;
  the per-particle expectation for an exchangeable batch); the increment an arbitrary map
  w ↦ I^{(b)}ᵢw standing for z·ΔWᵢ + ∫u dΔÑᵢ; no orthogonal martingale (the training batch carries
  none: the scoring convention, pinned in B:sec3:zero-M-scoring); ENNReal values (no junk zero for
  non-integrable residuals). The docstring matches the term and cites Definition 3.7 and §6.2.1,
  the 8d96ee2b numbers. The witness of the clauses that use it (`sec8_training_bound_hypotheses`,
  one-particle zero batch, all terms 0) is degenerate, as audit b6 observed; the hypotheses are
  plainly satisfiable otherwise. Earlier reading (definitions.md 1663–1676: faithful with
  representation choices, its text citing "Definition 3.9" and "§8.2.1" of an older revision;
  audit b6 Finding 1: pinned for the scoring convention, which it is not about): the definition is
  now read with the training claims and B:sec3:zero-M-scoring pins HVecCand.EpiPlug and resYAt;
  resolved. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.TrainBatch.estimator 3e960ac35210e4e305c01fea95192647 by=claude-auditor -->

* `APosteriori.TrainBatch.resY` (definition; `B:eq:training-backward-bound`,
  `B:sec8:training-bound`). Reading at `8d96ee2b`. B:eq:training-backward-bound (body.tex
  1307–1316): the per-step backward defects ρⱼ summed by 𝓛 (1300–1301:
  Ŷ_{j+1} − Ŷⱼ + f̂ⱼτ − ẐⱼΔWⱼ − ∫ÛⱼΔÑⱼ, at μ̂ⱼ) satisfy Cʸᵢ = Σ_{j≤i}ρⱼ, and (6.1)
  E|Cʸᵢ|² ≤ NΣⱼE|ρⱼ|² = TΣⱼτ⁻¹E|ρⱼ|² uniformly in i; B:sec8:training-bound uses it in
  Eπ^train ≤ max(1, T)𝓛. The Lean term (TrainingBatch.lean 148–150): for particle b, coordinate c,
  step i < N, Y_{c,i+1} − Y_{c,0} + Σ_{j∈Iic i}(T/N·f(tⱼ, Θⱼ, μ̂ⱼ)_c − Iⱼ(Z_{c·,j}, U_{c,j})): the
  cumulative backward residual path (3.7) at the same-batch laws without the term −M̂_{i+1}, which
  telescopes to Σ_{j≤i} defectⱼ (resY_eq_sum_defect). Representation choices: pathwise (no
  expectation), the increment an arbitrary map, no orthogonal martingale (the training batch
  carries none), j ranging over Iic i = {j ≤ i}. The docstring matches the term. Earlier reading
  (definitions.md 1660–1665: faithful; audit b6 found no defect in the term, only the claim it was
  pinned to): resolved as for the estimator. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.TrainBatch.resY 1275ab6da93c29cd925ccd0771570010 by=claude-auditor -->

## Definitions read at `4fe69c21`

Each definition whose passage changed at the re-pin to `4fe69c21` is read by `claude-auditor`
against the object the passages define or use, in the first round of readings of that revision
(`rereads.md`, "Readings at `4fe69c21`").

* `APosteriori.CoupledFBSDEJ.HVecCand.Epi` (`B:sec9:heldout-loss`; also `B:def:Epi`,
  `B:sec3:candidate-evaluation`, `B:eq:intro-epi`, and `B:rem:exact-effectivity` in a scope note).
  Reading at `4fe69c21`. B:sec9:heldout-loss (body.tex 1798–1799): "own-law scoring may additionally
  introduce a forward-residual contribution". Own-law scoring is the estimator of Definition 3.7 at
  the candidate's own laws (in §7.2.5 the cells are rescored at an independent estimate ϱ^C of each
  candidate's own law, Proposition C.2), and its summands E|r₀ˣ|² + max_i E|C^X_i|² are the forward
  contribution. The definition used is Definition 3.7 (B:def:Epi, body.tex 517–531, read with
  512–515, B:sec3:candidate-evaluation) and (1.3) (B:eq:intro-epi, body.tex 49–55), both unchanged.
  The Lean object: for a candidate in `HVecCand` (adapted square-integrable X and Y,
  square-integrable ℱ_i-measurable integrands (Z, U), an admissible M with M₀ = 0), coefficients C,
  T and ξ₀, Eπ = Σ_a E|X_{a,0} − ξ_{0,a}|² + Σ_c E|Y_{c,N} − g(X_N, Law X_N)_c|² + max_i Σ_a
  E|C^X_{a,i}|² + max_i Σ_c E|C^Y_{c,i}|², with C^X_i = X_{i+1} − X₀ − Σ_{j≤i}(b(t_j, Θ_j, Law Θ_j)τ
  + I_j(σ, h)(t_j, Θ_j, Law Θ_j)) and C^Y_i = Y_{i+1} − Y₀ + Σ_{j≤i}(f(t_j, Θ_j, Law Θ_j)τ −
  I_j(Z_j, U_j)) − M_{i+1}, Law Θ_j the law of the full node tuple, t_j = jT/N and τ the drivers'
  step. That is (3.6)–(3.8) at the candidate's own law, with the forward part the passage refers to.
  Representation choices: the practical own-law score of §7.2.5 is Eπ^plug at the estimate ϱ^C
  (`HVecCand.EpiPlug`), and `HVecCand.Epi` is its population target (`EpiPlug_lawFlow`, by `rfl`);
  expectations are Bochner integrals and increments use `HGridDrivers.incr`, which is 0 for an
  evaluation that is not square integrable and adapted, so Eπ takes a finite junk value where the
  paper's would be infinite (only outside the Lipschitz setting, or for ξ₀ ∉ L²); the step τ and the
  times t_j = jT/N are separate parameters, equal on the grid drivers the statements use
  (`levyL2GridDriversEnl_τ`). "may additionally introduce" asserts only that the forward part need
  not vanish, which the definition allows; no clause states it (see Findings). Changed since
  `8d96ee2b`: "The own-law score Eπ also detects forward defects" became "own-law scoring may
  additionally introduce a forward-residual contribution"; the definition is unchanged. Verdict: the
  Lean object is the printed Eπ; faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi a7f7ee61e5ea851a63d6b8aed4cc89c4 by=claude-auditor source=B:def:Epi@929f6767b47bc647123b4aa587c8a1ff71d66e3d0004f5fb4a3f186b0b05fa58 source=B:sec3:candidate-evaluation@f0b90278a08b99c51d3ffd827e0e8ce54f5be660a85691f9b83381139ddbb7a6 source=B:sec9:heldout-loss@e871d6e69a3eb7d21b74e9b9706dad50b03c4796806db0776193b54372a70a2d source=B:eq:intro-epi@cc34a5faed942e1ddb1fb77307609e7939a0112c04d5b3fb49f90db29b316388 -->

* `APosteriori.PaperSpec.ContinuousSolution` (`B:eq:mvfbsdej`; also `B:sec2:solution-class`).
  Reading at `4fe69c21`. B:eq:mvfbsdej (body.tex 8–21): the system (1.1) driven by a Brownian motion
  W and an independent compensated Poisson random measure Ñ with σ-finite intensity dt ν(de) "on a
  countably generated mark space" (8–10, the qualifier new), forward
  X_t = ξ₀ + ∫b(s, Θ_s, μ_s)ds + ∫σ(s, Θ_s, μ_s)dW + ∫∫h(s, Θ⁻_s, e, μ⁻_s)Ñ(ds, de) and backward
  Y_t = g(X_T, Law X_T) + ∫_t^T f ds − ∫_t^T Z dW − ∫_t^T∫ U Ñ, with Θ_t = (X_t, Y_t, Z_t, U_t),
  μ_t = Law Θ_t, U_t an L²(ν)-valued random variable, h at the predictable tuple Θ⁻_s and its law
  (19–21). B:sec2:solution-class (body.tex 195–207): a solution satisfies the equations and lies in
  𝒮 = S²(ℝⁿ) × S²(ℝᵐ) × H²_W × H²_N. The definition: ∃ γ, `SolutionSEnl` D h𝒢₀ hind₀ T C (the
  coordinates of ξ₀) X Y Z U γ, posed under the instances σ-finite ν and countably generated E.
  Representation choices: those of `SolutionSEnl`; γ existential, and two representatives meeting
  `jump_rep` agree dP ⊗ ds ⊗ ν-a.e., so the ∃ adds no freedom; ξ₀ unconstrained, its
  ℱ₀-measurability and integrability being Assumption 2.2. Neither broader nor narrower where it is
  used, every statement using it assuming Assumptions 2.2–2.3 (without them the finite-energy
  conditions of `PaperAdmissible` on the coefficient processes could make the Lean class smaller
  than "satisfies the equations"). Witness (not required for a definition): `sec6_hypotheses`
  exhibits a solution. Changed: line 10 now prints the countably generated mark space, the instance
  hypothesis of the definition and of every statement. Verdict: faithful with representation
  choices.
  <!-- def-review: APosteriori.PaperSpec.ContinuousSolution 3220c6ff72b9eb824e24c66c984ccbe2 by=claude-auditor source=B:sec2:solution-class@77412f9456a3182c733bf1a794b9b604d7c1770d3a684ce0a1f3026d1c945c4d source=B:eq:mvfbsdej@c4bde175220f402f4a2bf7789f3785f2956c36c38771822bee5284c4670449b8 -->

* `APosteriori.SolutionSEnl` (`B:eq:mvfbsdej`; also `B:sec2:solution-class`). Reading at
  `4fe69c21`. Passages as for `ContinuousSolution`. The definition: `SolutionS` over enlJoint, with
  the Brownian and Poisson filtration properties of enlJoint proved under hind₀:
  `PaperWeakSolution` (X and Y adapted on [0, T], every path right-continuous on [0, T), a.s. left
  limits on (0, T], finite energy; Z predictable and U marked predictable, both vanishing off
  [0, T] and of finite energy; drift, diffusion and driver along Θ jointly and progressively
  measurable with finite energy; γ cut to [0, T] jointly measurable and marked progressive with
  finite marked energy, equal in L²(ν) to h(s, Θ⁻_s, ·, μ⁻_s) for a.e. s, a.s., Θ⁻ =
  `tupleAt` of the left limits and Z, U, μ⁻ = `lawP2` of it; X_T square integrable; both identities
  of (1.1) for every t ∈ [0, T] on one set of full measure, with càdlàg versions of the Brownian
  integrals and the terminal value g(X_T, `lawP2` X_T)) together with sup_{t ≤ T} E|X_t|² < ∞ and
  sup_{t ≤ T} E|Y_t|² < ∞. Representation choices: coordinate processes; càdlàg as right-continuity
  of every path with a.s. left limits (a paper solution is modified on a null set, the filtration
  containing the null sets); integrands vanishing off [0, T]; U as a jointly measurable marked
  predictable function of (ω, s, e); the jump integrand as a marked-progressive representative γ
  equal a.e. to the evaluation at the predictable tuple; drift and driver of finite energy (implied
  by Assumptions 2.2–2.3 along 𝒮); the S² class as the sup_t E bound of §2.2, not the
  E sup_t bound of the well-posedness paper. Changed: as for `ContinuousSolution`. Verdict: faithful
  with representation choices.
  <!-- def-review: APosteriori.SolutionSEnl fee486406b67239e72ff65534864243f by=claude-auditor source=B:sec2:solution-class@77412f9456a3182c733bf1a794b9b604d7c1770d3a684ce0a1f3026d1c945c4d source=B:eq:mvfbsdej@c4bde175220f402f4a2bf7789f3785f2956c36c38771822bee5284c4670449b8 -->

* `APosteriori.TrainBatch.loss` (`B:sec9:heldout-loss`, and `B:sec9:heldout-estimator` in a scope
  note). Reading at `4fe69c21`. B:sec9:heldout-loss (body.tex 1796 from column 21 to 1799): "whereas
  L replaces the latter [the largest mean-square cumulative backward defect of Eπ^plug] by the
  τ⁻¹-weighted sum of local defects", L being the consistency loss of §6.2.1 (body.tex 1310–1318: L
  = E|Ŷ_N − g(X̂_N, ρ̂_N)|² + Σ_{i<N} τ⁻¹E|Ŷ_{i+1} − Ŷ_i + f̂_iτ − Ẑ_iΔW_i − ∫Û_iΔÑ_i|², f̂_i at the
  batch empirical tuple law μ̂_i, ρ̂_N the batch empirical law of X̂_N), "re-evaluated on a common
  held-out batch for every checkpoint" (lines 1791–1793). The Lean object: for a batch of B
  particles (forward and backward states, integrands (Z, U) ∈ ℝᵈ ⊕₂ L²(ν) and, per particle and
  step, an arbitrary map I^{(b)}_i standing for the realised increment), coefficients C, T and a
  measure μ on the sample space, L = (1/B)Σ_b(Σ_c∫⁻|Y_{c,N} − g(X_N, ρ̂_N)_c|²dμ +
  (ofReal(T/N))⁻¹Σ_iΣ_c∫⁻|ρ_{i,c}|²dμ) with ρ_{i,c} = Y_{c,i+1} − Y_{c,i} + f(t_i, Θ_i, μ̂_i)_c T/N
  − I_i(Z_{c,i}, U_{c,i}) and μ̂_i, ρ̂_N the same-batch empirical laws (`P2.empirical`). That is the
  printed L: the terminal mismatch kept, the τ⁻¹-weighted sum of squared per-step backward defects,
  no forward term and no orthogonal martingale. Representation choices: E is the particle average
  with an outer [0, ∞]-valued integral against μ (the batch value at a Dirac μ); squared norms are
  coordinate sums; τ⁻¹ is (ofReal(T/N))⁻¹ (∞ only if T/N ≤ 0); the increments are arbitrary maps;
  the held-out evaluation is the same object on the held-out batch at that batch's own empirical
  laws (the passage does not say at which law the held-out L reads its coefficients, and §6.2.1's
  definition at the batch's empirical laws is the natural reading). The comparison in the passage is
  structural (which terms each functional contains); L's terminal term is read at ρ̂_N, Eπ^plug's at
  the pilot terminal law, which "replaces the latter" glosses over without asserting otherwise.
  Changed since `8d96ee2b`: "L replaces the latter by the τ⁻¹-weighted sum of local defects" is
  unchanged, now inside one sentence; L's definition (lines 1310–1318) is unchanged. Verdict: the
  Lean object is the printed L; faithful with representation choices.
  <!-- def-review: APosteriori.TrainBatch.loss f1f8942aed68ab2e5f2013ce06cc5524 by=claude-auditor source=B:sec9:heldout-loss@e871d6e69a3eb7d21b74e9b9706dad50b03c4796806db0776193b54372a70a2d -->

* `LevyStochCalc.Driver.LevyDriver` (`B:sec2:basis`). Reading at `4fe69c21`. B:sec2:basis
  (body.tex 127–134 for the driver): a filtered probability space supporting a d-dimensional
  Brownian motion W, "d ≥ 1" (128, new), and a Poisson random measure N on [0, T] × E independent
  of W, with intensity dt ν(de) over a σ-finite, countably generated (E, ℰ, ν) and
  Ñ := N − dt ν (127–132); "The compensator dt ν(de) is fixed; state-, control- or law-dependent
  jump intensities are outside the present setting" (132–134, new). The definition: a
  `MultidimBrownianMotion P d` (d real Brownian motions, jointly measurable, W₀ = 0 a.s., Gaussian
  increments, a.s. continuous paths, W_s = 0 a.s. for s < 0, past/future independence; components
  jointly independent and a.s. jointly continuous), a `PoissonRandomMeasure P ν` on ℝ × E with the
  deterministic intensity Leb|[0,∞) ⊗ ν (Poisson counts on sets of finite intensity, a.s. infinite
  counts on sets of infinite intensity, a.s. integer counts per set, independence on countable
  disjoint families, past/future independence), and σ(W) independent of σ(N); ν σ-finite as an
  instance. Representation choices: the driver on the whole time axis, of which [0, T] is used; the
  filtration not a field (enlJoint, the Brownian and Poisson filtration properties proved under
  hind₀); countable generation an instance hypothesis of the statements, not a field; Ñ only
  through the compensated integrals built on N; atomicity of N not a field (derived under countable
  generation); d any natural number, d ≥ 1 being the hypothesis 0 < d where a statement rests on
  the Brownian–Poisson results (`sec2_prp_enlargement`, `sec6_continuous_wellposed`), the others
  quantifying over every d, the printed range included. The fixed compensator is the deterministic
  intensity fixed by ν; the exclusion of state-, control- or law-dependent intensities delimits the
  scope and is expository (no such dependence is expressible). Changed: d ≥ 1 and the compensator
  sentence are new; both agree with the definition as used. Verdict: faithful with representation
  choices.
  <!-- def-review: LevyStochCalc.Driver.LevyDriver 62718398086e79200000000000000000 by=claude-auditor source=B:sec2:basis@fe35c083ce42f29d329211ec94836bad327a4a489674a9d0ae6ef9909205bb0e -->

* `MVFBSDEJ.Law.lawP2` (`B:sec2:basis`; also `B:sec2:difference-notation`). Reading at
  `4fe69c21`. B:sec2:basis (body.tex 146–147): μ_t := Law(Θ_t), μ⁻_s := Law(Θ⁻_s).
  B:sec2:difference-notation (body.tex 221–241): pairs of 𝒟_t carry μ = Law(Θ), and
  δg_T := g(X_T, Law X_T) − g(X'_T, Law X'_T) for X_T, X'_T ∈ L²(Ω, ℱ_T; ℝⁿ). The definition: the
  element of P2 F with underlying measure P.map Θ when Θ ∈ L²(P), the Dirac mass at 0 otherwise.
  Representation choices: a total map with a junk value off L²; at every argument at which the
  passages take a law (the L² inputs of 𝒟_t, X_T ∈ L², Θ_t and Θ⁻_t of a solution at a.e. t) it is
  the image law; the law fixes only the measure, the W₂ distances being supplied separately (w2H on
  ℋ, w2P on ℝⁿ). Unchanged. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.Law.lawP2 ed84cd1114f294f90f45b5f95750d4cf by=claude-auditor source=B:sec2:basis@fe35c083ce42f29d329211ec94836bad327a4a489674a9d0ae6ef9909205bb0e source=B:sec2:difference-notation@1dcd2083ac3f62024b40c0165f0b258fd8ae56875a79d6c5615eb7d3e5c291cc -->

* `MVFBSDEJ.WellPosedness.Enlarged.enlJoint` (`B:sec2:basis`). Reading at `4fe69c21`.
  B:sec2:basis (body.tex 135–139): "This filtration is the usual augmentation of that generated by
  W, N and an independent initial σ-algebra ℱ₀" (135–136); "Assumptions 2.2–2.5 below are imposed
  on this enlarged basis" (139). The definition: `augFiltration` of the right-continuous version of
  `initJoint`: at t ≥ 0 the sets of the ambient σ-algebra differing by a P-null set from a member of
  ⋂_{s > t}(ℱ^{W,N}_s ⊔ 𝒢₀), constant before time 0; right-continuous
  (`isRightContinuous_enlJoint`), its time-0 field containing every null set. Representation
  choices: augmentation by the null sets of the ambient σ-algebra rather than of its completion;
  right-continuous regularisation before augmentation, which yields a filtration with the usual
  conditions; time axis ℝ. Every statement on the list takes Assumptions 2.2–2.5 over enlJoint, as
  line 139 says. Unchanged since `8d96ee2b`. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.enlJoint c9ac55281f8264f87e82c4bf9bff8a94 by=claude-auditor source=B:sec2:basis@fe35c083ce42f29d329211ec94836bad327a4a489674a9d0ae6ef9909205bb0e -->

* `MVFBSDEJ.WellPosedness.Enlarged.initJoint` (`B:sec2:basis`). Reading at `4fe69c21`.
  B:sec2:basis (body.tex 135–137): the filtration generated by W, N "and an independent initial
  σ-algebra ℱ₀, which carries any auxiliary randomness used to construct the candidate". The
  definition: t ↦ D.filtration t ⊔ 𝒢₀, the joint natural filtration of the driver
  (ℱ^W ⊔ ℱ^N) joined with the constant filtration 𝒢₀ ≤ ℱ. Representation choices: 𝒢₀ for the
  printed ℱ₀ (which the paper also uses for the time-0 field of the augmented filtration);
  independence as the separate hypothesis hind₀ : Indep 𝒢₀ (⨆ t, ℱ^{W,N}_t); the role of ℱ₀ for
  the candidate is descriptive. Unchanged since `8d96ee2b` (only line numbers moved). Verdict:
  faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-auditor source=B:sec2:basis@fe35c083ce42f29d329211ec94836bad327a4a489674a9d0ae6ef9909205bb0e -->

* `MVFBSDEJ.WellPosedness.System.TupleH` (`B:sec2:basis`). Reading at `4fe69c21`. B:sec2:basis
  (body.tex 141–145): X_t ∈ ℝⁿ, Y_t ∈ ℝᵐ, Z_t ∈ ℝ^{m×d}, U_t ∈ L²(ν; ℝᵐ). §2.2 (body.tex 158–173,
  outside the region) names the product ℋ and fixes on it the Hilbert product norm
  |x|² + |y|² + |z|²_F + ‖u‖², "which fixes the metric of W₂ on P₂(ℋ)". The definition:
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m × Fin d) ×
  Lp (EuclideanSpace ℝ (Fin m)) 2 ν, normed by the maximum of the four channel norms (the Frobenius
  norm as the Euclidean norm on index pairs). Representation choices: the carrier's max norm is not
  §2.2's Hilbert norm, but the two are equivalent within a factor 2, so L²(Ω; ℋ), P₂(ℋ) and the
  topologies agree; where §2.2's norm enters, the Lean uses the Hilbert-norm objects (w2H in
  `LipInteriorAt`, `toL2` in the growth weight of (5.3), the W₂(Hilbert) Borel structure
  `TupleP2WH` in `JointBorel`; I checked these uses, not every downstream one). The four value
  spaces of lines 141–145 are exactly the printed ones. The earlier reading (`3abc637a`) said §2.2
  fixed no norm on ℋ; at this revision it does, which does not change the verdict, the max norm
  being a carrier choice. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleH fd49e3c7112f415532925681da98a93f by=claude-auditor source=B:sec2:basis@fe35c083ce42f29d329211ec94836bad327a4a489674a9d0ae6ef9909205bb0e -->

* `MVFBSDEJ.WellPosedness.System.leftLimProc` (`B:sec2:basis`). Reading at `4fe69c21`.
  B:sec2:basis (body.tex 147): X_{s−}, Y_{s−} in Θ⁻_s. The definition: `Function.leftLim`
  (r ↦ X_i(r, ω)) s, the limit as r ↑ s when it exists and X_i(s, ω) otherwise. Representation
  choices: the fallback is reached only on paths without a left limit, a null set for the solution
  class; at s = 0 the limit runs along r < 0, where X is unconstrained, instead of X_{0−} = X₀, at a
  single Lebesgue-null time invisible to the dt-a.e. identities and to the compensated integral.
  Docstring: states lim_{r ↑ s} X_r(ω) without the fallback (unchanged since `3abc637a`; Findings,
  residual 3). Unchanged. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-auditor source=B:sec2:basis@fe35c083ce42f29d329211ec94836bad327a4a489674a9d0ae6ef9909205bb0e -->

* `MVFBSDEJ.WellPosedness.System.tupleAt` (`B:sec2:basis`). Reading at `4fe69c21`. B:sec2:basis
  (body.tex 146–148): Θ_t := (X_t, Y_t, Z_t, U_t), Θ⁻_s := (X_{s−}, Y_{s−}, Z_s, U_s), the jump
  coefficient evaluated at (Θ⁻_s, μ⁻_s). The definition: the point of `TupleH` with the coordinate
  vectors (X_{i,s}(ω))_i and (Y_{k,s}(ω))_k, the entries Z_{k,s}(ω)_j on index pairs, and `uLift`
  of e ↦ (U_{k,s}(ω, e))_k, its L²(ν; ℝᵐ) class when square integrable and 0 otherwise; Θ⁻ is
  `tupleAt` of `leftLimProc X`, `leftLimProc Y`, Z, U. Representation choices: coordinate processes
  lifted into ℋ; the value 0 off L²(ν), reached for U ∈ H²_N only on a dt ⊗ dP-null set. Docstring:
  omits the value 0 off L²(ν) (unchanged since `3abc637a`; Findings, residual 3). Unchanged.
  Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.tupleAt 5c7223a86c8e2dcd94922741f04aaf78 by=claude-auditor source=B:sec2:basis@fe35c083ce42f29d329211ec94836bad327a4a489674a9d0ae6ef9909205bb0e -->
