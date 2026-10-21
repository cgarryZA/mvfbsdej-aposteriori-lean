# Reviews of the definitions the statements depend on

Every declaration of `Dissertation` or `LevyStochCalc` in the definition closure of a statement of
`Dissertation.PaperSpec` is read here against the mathematics it stands for. The marker records
the hash reviewed (type and value, proofs erased); a change reopens the entry. Mathlib and the
pinned upstream libraries are taken as foundations. The hash of a structure covers its type only,
so structures with the same parameters share it (`HForwardData`, `HBackwardData`, `HFwdPert` and
`HPerturbation`, for instance); their fields are pinned by the hashes of the constructor and the
projections, reviewed with the structure.

## Laws and the 2-Wasserstein distance (`Dissertation/Law/`)

* `IsCoupling μ ν γ`: `γ` is a measure on `E × E` with marginals `μ` and `ν` (`γ.fst = μ`,
  `γ.snd = ν`). The definition of a coupling (Villani, *Optimal transport*, Def. 1.1).
  <!-- def-review: Dissertation.Law.IsCoupling b0bdef6c32a05af44418b437fabafbee by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.IsCoupling--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: Dissertation.Law.IsCoupling b0bdef6c32a05af44418b437fabafbee by=claude-auditor -->
* `transportCostSq γ = ∫⁻ ‖x − y‖² dγ` in `[0, ∞]`: the quadratic transport cost.
  <!-- def-review: Dissertation.Law.transportCostSq 26527e1b01e0a835bf6cd2c0e3b72557 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.transportCostSq--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: Dissertation.Law.transportCostSq 26527e1b01e0a835bf6cd2c0e3b72557 by=claude-auditor -->
* `w2sq μ ν = inf over couplings γ of transportCostSq γ`: the squared 2-Wasserstein distance
  (Villani, Def. 6.1, `p = 2`), in `[0, ∞]`.
  <!-- def-review: Dissertation.Law.w2sq 6e694fea4529496c920fecf03305481e by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.w2sq--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: Dissertation.Law.w2sq 6e694fea4529496c920fecf03305481e by=claude-auditor -->
* `w2 μ ν = √(w2sq μ ν).toReal`: the distance as a real number. An infinite squared distance is
  sent to `0`; on laws of finite second moment the squared distance is finite
  (`w2sq_ne_top`), so there `w2` is the 2-Wasserstein distance.
  <!-- def-review: Dissertation.Law.w2 d92ca7948d3f7f2f101d7b3c9f02c50c by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.w2--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: Dissertation.Law.w2 d92ca7948d3f7f2f101d7b3c9f02c50c by=claude-auditor -->
* `secondMoment μ = ∫⁻ ‖x‖² dμ`: the second moment about the origin, for the norm of the space. On
  `TupleH`, whose norm is the maximum of the channel norms, it is at most the Hilbert-norm second
  moment and at least a quarter of it, so its finiteness, the membership in `P₂(H)`, is the same.
  <!-- def-review: Dissertation.Law.secondMoment f576c608076b2c8115cf34b105438676 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Law.secondMoment--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: Dissertation.Law.secondMoment f576c608076b2c8115cf34b105438676 by=claude-auditor -->
* `P2 E`, with constructor `P2.mk` and projection `P2.law`: a probability measure on `E` with
  finite second moment, i.e. an element of `P₂(E)`.
  <!-- def-review: Dissertation.Law.P2 d98c9fdcb43519180000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Law.P2--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: Dissertation.Law.P2 d98c9fdcb43519180000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Law.P2.mk e023fd4949a53c620000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Law.P2.mk--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: Dissertation.Law.P2.mk e023fd4949a53c620000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Law.P2.law 95237fec8092f7fab2f918509fc14ff5 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2.law--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: Dissertation.Law.P2.law 95237fec8092f7fab2f918509fc14ff5 by=claude-auditor -->
* `P2.dirac a`: the Dirac mass at `a`, an element of `P₂(E)`.
  <!-- def-review: Dissertation.Law.P2.dirac 75de1c8e6f6e6877f394cd3c14d76536 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2.dirac--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: Dissertation.Law.P2.dirac 75de1c8e6f6e6877f394cd3c14d76536 by=claude-auditor -->
* `w2P μ ν = w2 μ.law ν.law`: the 2-Wasserstein distance on `P₂(E)` for the norm of `E`.
  <!-- def-review: Dissertation.Law.w2P 588aff30f5cf1efb222cb5540209de44 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.w2P--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: Dissertation.Law.w2P 588aff30f5cf1efb222cb5540209de44 by=claude-auditor -->
* `lawP2 P Θ`: the law `P ∘ Θ⁻¹` of `Θ` when `Θ ∈ L²(P)`, and `δ₀` otherwise. The manuscripts
  take laws of square-integrable variables only; the value off `L²` is a convention, and a
  statement quantifying over `L²` variables never reaches it (`REPRESENTATION_CHOICES.md` R9).
  <!-- def-review: Dissertation.Law.lawP2 8e02ec4a91100180227c044dc87cf8fe by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Law.lawP2--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: Dissertation.Law.lawP2 8e02ec4a91100180227c044dc87cf8fe by=claude-auditor -->

Verdict: faithful with representation choices (`w2` of an infinite squared distance read as `0`,
the value `δ₀` of `lawP2` off `L²`).

## The tuple space (`Dissertation/WellPosedness/`)

* `Tuple HX HY HZY HUY = HX × HY × HZY × HUY`, the product of the four channels, with the
  maximum of the channel norms (Mathlib's product norm).
  <!-- def-review: Dissertation.WellPosedness.Tuple efc2de5eec83280ededc740a2b5da27e by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Tuple--claude-auditor--2026-10-19T03_42_25Z.md`).
  <!-- def-review: Dissertation.WellPosedness.Tuple efc2de5eec83280ededc740a2b5da27e by=claude-auditor -->
* `TupleH ν n m d`: the channels `ℝⁿ`, `ℝᵐ`, `ℝ^{m×d}` and `L²(ν; ℝᵐ)`, as
  `EuclideanSpace ℝ (Fin n)`, `EuclideanSpace ℝ (Fin m)`, `EuclideanSpace ℝ (Fin m × Fin d)`
  (whose norm is the Frobenius norm) and `Lp (EuclideanSpace ℝ (Fin m)) 2 ν`: the set `H` of §2.3
  (body.tex:169–170) and of the well-posedness paper's §2. Choice: the product carries the maximum
  of the channel norms (`Tuple`), not the Hilbert norm; `‖θ‖_max ≤ ‖θ‖_H ≤ 2 ‖θ‖_max` on four
  channels, so the two give the same topology, Borel sets and `L²` classes, and `w2P` on
  `P₂(TupleH)` is within a factor `2` of the paper's `W₂`. The statements with an exact constant
  use `w2H`, the distance for the Hilbert norm (`TupleL2`, `toL2` below).
  <!-- def-review: Dissertation.WellPosedness.System.TupleH fd49e3c7112f4155a292d8ceeae04f54 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.TupleH--claude-auditor--2026-10-19T03_42_25Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.TupleH fd49e3c7112f4155a292d8ceeae04f54 by=claude-auditor -->
* `lpMeasurableSpace`: the Borel σ-algebra on `L²(ν; F)`.
  <!-- def-review: Dissertation.WellPosedness.System.lpMeasurableSpace fee4e2519c9a83360a35b3d1a9e70db3 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.lpMeasurableSpace--claude-auditor--2026-10-19T03_42_25Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.lpMeasurableSpace fee4e2519c9a83360a35b3d1a9e70db3 by=claude-auditor -->
* `TupleL2 HX HY HZY HUY`: the same four channels combined as nested `ℓ²` products
  (`WithLp 2`), so that `‖θ‖² = ‖x‖² + ‖y‖² + ‖z‖² + ‖u‖²`: `H` with its Hilbert norm.
  <!-- def-review: Dissertation.WellPosedness.System.TupleL2 5c620c846d4820ad66b1a5b8e7220ca2 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.TupleL2--claude-auditor--2026-10-19T03_45_01Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.TupleL2 5c620c846d4820ad66b1a5b8e7220ca2 by=claude-auditor -->
* `toL2 θ`: the identity of the underlying set, from the product with the maximum norm to the
  product with the Hilbert norm.
  <!-- def-review: Dissertation.WellPosedness.System.toL2 1b85677bb776b2573729ab86adfa97aa by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.toL2--claude-auditor--2026-10-19T03_45_01Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.toL2 1b85677bb776b2573729ab86adfa97aa by=claude-auditor -->
* `w2H μ μ' = w2 (μ.law.map toL2) (μ'.law.map toL2)`: the 2-Wasserstein distance on `P₂(H)`
  for the Hilbert norm of `H`, the distance of the manuscript's §2.
  <!-- def-review: Dissertation.WellPosedness.System.w2H 9b325b0ab6c710a41121705bb1470821 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.w2H--claude-auditor--2026-10-19T03_45_01Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.w2H 9b325b0ab6c710a41121705bb1470821 by=claude-auditor -->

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
<!-- def-review: Dissertation.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Enlarged.initJoint--claude-auditor--2026-10-19T03_42_24Z.md`).
<!-- def-review: Dissertation.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-auditor -->
* `WellPosedness.Enlarged.enlJoint 𝒢₀ D h𝒢₀ = augFiltration (initJoint 𝒢₀ D h𝒢₀)₊ P`: the
  right-continuous version of `initJoint`, frozen before time `0` and augmented by the null sets:
  the usual augmentation of `ℱ^{W,N}_t ∨ ℱ₀`, the filtration of the paper. Augmentation commutes
  with the countable decreasing intersections of the right-continuous version
  (`aug_iInf_of_antitone`), so the order of the two steps does not matter. The independence of `𝒢₀`
  from the driver is not part of the definition; the statements assume it as
  `hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P`, the independence of `ℱ₀` from `(W, N)`.
<!-- def-review: Dissertation.WellPosedness.Enlarged.enlJoint c9ac55281f8264f8917f56a053f4c361 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Enlarged.enlJoint--claude-auditor--2026-10-19T03_42_24Z.md`).
<!-- def-review: Dissertation.WellPosedness.Enlarged.enlJoint c9ac55281f8264f8917f56a053f4c361 by=claude-auditor -->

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
<!-- def-review: Dissertation.Law.P2W d98c9fdcb4351918cf1dd08443113a27 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2W--claude-auditor--2026-10-19T03_44_59Z.md`).
<!-- def-review: Dissertation.Law.P2W d98c9fdcb4351918cf1dd08443113a27 by=claude-auditor -->
* `Law.P2.toP2W`: the identity map from `P2 E` to `P2W E`.
<!-- def-review: Dissertation.Law.P2.toP2W 0f7eb5b8b5cd79140f4d89429f83896b by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2.toP2W--claude-auditor--2026-10-19T03_44_59Z.md`).
<!-- def-review: Dissertation.Law.P2.toP2W 0f7eb5b8b5cd79140f4d89429f83896b by=claude-auditor -->
* `Law.P2W.toP2`: the identity map back.
<!-- def-review: Dissertation.Law.P2W.toP2 99b2138b782dec9c2e3540286ca704ff by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2W.toP2--claude-auditor--2026-10-19T03_44_59Z.md`).
<!-- def-review: Dissertation.Law.P2W.toP2 99b2138b782dec9c2e3540286ca704ff by=claude-auditor -->
* `Law.P2W.instPseudoMetricSpace`: the distance `w2P` on `P2W E`, for `E` complete, Borel and second
  countable: the paper's `(P₂(E), W₂)`. It is recorded as a pseudometric, the separation of `W₂`
  (vanishing only on equal laws) not being used; the topology is the `W₂` topology all the same.
<!-- def-review: Dissertation.Law.P2W.instPseudoMetricSpace d8135c73ef7d5f4d483de4c4ee2c3223 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2W.instPseudoMetricSpace--claude-auditor--2026-10-19T03_44_59Z.md`).
<!-- def-review: Dissertation.Law.P2W.instPseudoMetricSpace d8135c73ef7d5f4d483de4c4ee2c3223 by=claude-auditor -->
* `Law.P2.mapOfLe μ hφ hc`: the image law `φ_# μ` for `φ` measurable with `‖φ x‖ ≤ c ‖x‖`, an
  element of `P₂(F)`, its second moment being at most `c²` times that of `μ`.
<!-- def-review: Dissertation.Law.P2.mapOfLe eacf22aaa85ca476d2e3ad477d111a93 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2.mapOfLe--claude-auditor--2026-10-19T03_44_59Z.md`).
<!-- def-review: Dissertation.Law.P2.mapOfLe eacf22aaa85ca476d2e3ad477d111a93 by=claude-auditor -->
* `System.lawToL2 μ = toL2_# μ`: a law on the tuple space carried to the same set with the Hilbert
  norm (`TupleL2`).
<!-- def-review: Dissertation.WellPosedness.System.lawToL2 4034513072b6f988f8b3198000db33c5 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.lawToL2--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.lawToL2 4034513072b6f988f8b3198000db33c5 by=claude-auditor -->
* `System.P2WH HX HY HZY HUY`: the laws of finite second moment on the tuple space, carrying the
  2-Wasserstein distance of the Hilbert norm and the Borel σ-algebra of its topology; a type synonym
  of `P2 (Tuple HX HY HZY HUY)`, kept apart from its evaluation σ-algebra as `P2W` is.
<!-- def-review: Dissertation.WellPosedness.System.P2WH 8b570604f2bfe77f0b8346109edf1c66 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.P2WH--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.P2WH 8b570604f2bfe77f0b8346109edf1c66 by=claude-auditor -->
* `System.P2WH.toP2`: the identity map back to `P2 (Tuple HX HY HZY HUY)`.
<!-- def-review: Dissertation.WellPosedness.System.P2WH.toP2 b2c514cdcbc3e600531d47474362065f by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.P2WH.toP2--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.P2WH.toP2 b2c514cdcbc3e600531d47474362065f by=claude-auditor -->
* `System.P2WH.instPseudoMetricSpace`: the pseudometric induced by `μ ↦ (lawToL2 μ).toP2W`, whose
  distance of `μ, μ'` is `w2 (toL2_# μ) (toL2_# μ')`, that is `w2H μ μ'`: `P₂(H)` with the
  paper's `W₂`.
<!-- def-review: Dissertation.WellPosedness.System.P2WH.instPseudoMetricSpace 82d8357fc285df8b92c2893645916ccb by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.P2WH.instPseudoMetricSpace--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.P2WH.instPseudoMetricSpace 82d8357fc285df8b92c2893645916ccb by=claude-auditor -->
* `System.TupleP2WH ν n m d`: `P2WH` for the channels `ℝⁿ`, `ℝᵐ`, `ℝ^{m×d}` and `L²(ν; ℝᵐ)`: the
  paper's `(P₂(H), W₂)`.
<!-- def-review: Dissertation.WellPosedness.System.TupleP2WH 18ca34ab14491b05044bed0aa14c68fb by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.TupleP2WH--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.TupleP2WH 18ca34ab14491b05044bed0aa14c68fb by=claude-auditor -->

Verdict: faithful with representation choices.

## The coefficients, the tuple and the coupling matrix (`Dissertation/WellPosedness/System/`)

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
<!-- def-review: Dissertation.WellPosedness.System.Coeffs fd49e3c7112f41550000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.Coeffs--claude-auditor--2026-10-19T03_42_24Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.Coeffs fd49e3c7112f41550000000000000000 by=claude-auditor -->
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.b dc86c23810efa40cc43dc5c78836ad86 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.Coeffs.b--claude-auditor--2026-10-19T03_42_24Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.b dc86c23810efa40cc43dc5c78836ad86 by=claude-auditor -->
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.σ b8b7ad45d5043ac9ea56b20d79cc8746 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.Coeffs.σ--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.σ b8b7ad45d5043ac9ea56b20d79cc8746 by=claude-auditor -->
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.h c58d95cc2421d2507fe92427d04f5611 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.Coeffs.h--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.h c58d95cc2421d2507fe92427d04f5611 by=claude-auditor -->
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.f e2af0d025a8b0b0a1f17d136a425c783 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.Coeffs.f--claude-auditor--2026-10-19T03_42_24Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.f e2af0d025a8b0b0a1f17d136a425c783 by=claude-auditor -->
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.g 0e65b7c74973b4bd44624f07d09771b2 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.Coeffs.g--claude-auditor--2026-10-19T03_42_24Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.g 0e65b7c74973b4bd44624f07d09771b2 by=claude-auditor -->
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.mk 53675b51c8cc7afa0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.Coeffs.mk--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.mk 53675b51c8cc7afa0000000000000000 by=claude-auditor -->
* `System.uLift ν u`: the `L²(ν)` class of a mark-indexed vector `e ↦ u(e) ∈ ℝ^ι` when it is square
  integrable (and almost everywhere strongly measurable), and `0` otherwise, a junk value that a
  tuple of finite marked energy meets only on a `dt ⊗ dP`-null set of `(s, ω)`.
<!-- def-review: Dissertation.WellPosedness.System.uLift 20342aeccd26489f2122117451a2a160 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.uLift--claude-auditor--2026-10-19T03_46_17Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.uLift 20342aeccd26489f2122117451a2a160 by=claude-auditor -->
* `System.tupleAt ν X Y Z U s ω = (X_s(ω), Y_s(ω), Z_s(ω), U_s(ω, ·))`: `Θ_s(ω)` read from the
  coordinate processes, the rows `Z_{k,s}(ω)` forming the `m × d` channel and the jump channel the
  class `uLift` of `e ↦ (U_{k,s}(ω, e))_k`.
<!-- def-review: Dissertation.WellPosedness.System.tupleAt 0b900ec4a75a6b31755afe5c94aee280 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.tupleAt--claude-auditor--2026-10-19T03_52_31Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.tupleAt 0b900ec4a75a6b31755afe5c94aee280 by=claude-auditor -->
* `System.leftLimProc X i s ω = Function.leftLim (r ↦ X_i(r, ω)) s`: the left limit `X_{s−}(ω)`.
  Where the path has no left limit, Mathlib's `leftLim` returns `X_s(ω)`, a value the statements
  reach only on the null set of paths without left limits, the solution notions asking left limits
  almost surely. With it, `tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s` is `Θ⁻_s`.
<!-- def-review: Dissertation.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.leftLimProc--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-auditor -->
* `System.diagonalInputs ν n m d ℱ P t`: the pairs `(Θ, μ)` with `Θ : Ω → H` strongly
  `ℱ_t`-measurable and square integrable and `μ = lawP2 P Θ`: `𝒟_t` of Definition 2.1, an element of
  `L²(Ω, ℱ_t; H)` being represented by a function in its class, which loses no class.
<!-- def-review: Dissertation.WellPosedness.System.diagonalInputs 43fba323e088abc4f9c7fc5ffd25f8a4 by=claude-author source=B:def:diag@fd07c69583cd5d9d981a16630c5c5edf5a6877c9b9a6bf69acc0c5632c5e0c3a -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.diagonalInputs--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.diagonalInputs 43fba323e088abc4f9c7fc5ffd25f8a4 by=claude-auditor source=B:def:diag@fd07c69583cd5d9d981a16630c5c5edf5a6877c9b9a6bf69acc0c5632c5e0c3a -->
* `System.GX G`: `x ↦ G x`, `ℝⁿ → ℝᵐ`, as a continuous linear map; `GX Gᵀ` is the adjoint, the
  paper's `G*` (`adjoint_GX`).
<!-- def-review: Dissertation.WellPosedness.System.GX 63e2a9453a1500d8567ae4e516472ab8 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.GX--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.GX 63e2a9453a1500d8567ae4e516472ab8 by=claude-auditor -->
* `System.GZ G`: `σ ↦ G σ` column by column, `ℝ^{n×d} → ℝ^{m×d}`, the Kronecker product `G ⊗ I_d` in
  the coordinates `(i, j)`: the action of `G` on the matrix channel.
<!-- def-review: Dissertation.WellPosedness.System.GZ c2eb31a2cb944229321c531fa6d8a32a by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.GZ--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.GZ c2eb31a2cb944229321c531fa6d8a32a by=claude-auditor -->
* `System.GU G ν`: `u ↦ (e ↦ G u(e))`, `L²(ν; ℝⁿ) → L²(ν; ℝᵐ)` (`compLpL`): the action of `G` on the
  jump channel, mark by mark almost everywhere (`coeFn_GU`).
<!-- def-review: Dissertation.WellPosedness.System.GU af77e6209c5a6f02054d4dc4b9937972 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.GU--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.GU af77e6209c5a6f02054d4dc4b9937972 by=claude-auditor -->
* `System.sMin G`: the square root of the least eigenvalue of `Gᵀ G` when `n ≤ m` and of `G Gᵀ` when
  `m < n`: the smallest singular value `s_min(G)` of Assumption 2.4, whose
  `c_G = s_min(G)⁻²` the statements write `(sMin G ^ 2)⁻¹`. When the matrix whose eigenvalues are
  taken is empty (`n = 0`, or `m = 0 < n`) the infimum is Lean's `0`, outside the paper's
  `n, m ≥ 1`; for a rank-deficient `G` it is `0` and `c_G` is Lean's `0⁻¹ = 0`, outside the full
  rank that Assumption 2.4 asks and the statements assume (`G.rank = min m n`).
<!-- def-review: Dissertation.WellPosedness.System.sMin 42b2e53d2f710588e25de988c32456ea by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.sMin--claude-auditor--2026-10-19T03_43_29Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.sMin 42b2e53d2f710588e25de988c32456ea by=claude-auditor -->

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
<!-- def-review: Dissertation.WellPosedness.System.driftProc 12c9183ed27748868bc8011ce72cfb14 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.driftProc--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.driftProc 12c9183ed27748868bc8011ce72cfb14 by=claude-auditor -->
* `System.diffusionProc P T C X Y Z U i s ω j`: entry `(i, j)` of `σ(s, Θ_s(ω), μ_s)`, with the same
  choices.
<!-- def-review: Dissertation.WellPosedness.System.diffusionProc 38de1bfa70e0d9f65621b71beed53a93 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.diffusionProc--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.diffusionProc 38de1bfa70e0d9f65621b71beed53a93 by=claude-auditor -->
* `System.driverProc P T C X Y Z U k ω s`: coordinate `k` of `f(s, Θ_s(ω), μ_s)`, with the same
  choices.
<!-- def-review: Dissertation.WellPosedness.System.driverProc 1491f35f9b5cef0eabae931fed61c587 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.driverProc--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.driverProc 1491f35f9b5cef0eabae931fed61c587 by=claude-auditor -->
* `System.terminalVal P T C X k ω`: coordinate `k` of `g(X_T(ω), lawP2 P X_T)`, the paper's
  `g(X_T, Law(X_T))` for `X_T ∈ L²`, which the solution class `𝒮` gives (`sup_t 𝔼|X_t|² < ∞`).
<!-- def-review: Dissertation.WellPosedness.System.terminalVal 553a1e2dd57f8bc4ed26c8f55d7a65f7 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.terminalVal--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.terminalVal 553a1e2dd57f8bc4ed26c8f55d7a65f7 by=claude-auditor -->
* `System.jumpProc T γ i s ω e = 1_{[0, T]}(s) γ_i(s, ω, e)`: a representative `γ` of the jump
  coefficient, cut to `[0, T]`; that `γ` represents `h` at `(s, Θ⁻_s, μ⁻_s)` is a field of the
  solution notion (`PaperAdmissible.jump_rep`).
<!-- def-review: Dissertation.WellPosedness.System.jumpProc bfa4317d32adaf7b2cab0921e18838d1 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.jumpProc--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.jumpProc bfa4317d32adaf7b2cab0921e18838d1 by=claude-auditor -->
* `Stability.esq x = ∑_i x_i²` in `[0, ∞]`: the squared Euclidean norm of a coordinate vector.
<!-- def-review: Dissertation.WellPosedness.Stability.esq 6cf496fa6f75fac11490c95295dbf617 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Stability.esq--claude-auditor--2026-10-19T04_00_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Stability.esq 6cf496fa6f75fac11490c95295dbf617 by=claude-auditor -->

Verdict: faithful with representation choices.

## Assumptions 2.2–2.5 and (2.3) (`Dissertation/WellPosedness/Spec/Assumptions.lean`)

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
<!-- def-review: Dissertation.WellPosedness.Spec.JointBorel 4b26c5076ea2f4260000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.JointBorel--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.JointBorel 4b26c5076ea2f4260000000000000000 by=claude-auditor -->
<!-- def-review: Dissertation.WellPosedness.Spec.JointBorel.mk 472156baffd503850000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.JointBorel.mk--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.JointBorel.mk 472156baffd503850000000000000000 by=claude-auditor -->
* `Spec.OriginValues T C`, with constructor `.mk`: `b(·, 0, δ₀)`, `σ(·, 0, δ₀)`, `h(·, 0, δ₀)` and
  `f(·, 0, δ₀)` lie in `L²` of Lebesgue measure on `(0, T)` (Bochner, with values in `L²(ν; ℝⁿ)` for
  `h`), `δ₀ = P2.dirac 0`: the origin values of Assumption 2.2. The open interval differs from
  `[0, T]` by a null set.
<!-- def-review: Dissertation.WellPosedness.Spec.OriginValues 4b26c5076ea2f4260000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.OriginValues--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.OriginValues 4b26c5076ea2f4260000000000000000 by=claude-auditor -->
<!-- def-review: Dissertation.WellPosedness.Spec.OriginValues.mk 4f791247b92d220e0000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.OriginValues.mk--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.OriginValues.mk 4f791247b92d220e0000000000000000 by=claude-auditor -->
* `Spec.Assumption22 ℱ P T C ξ₀`, with constructor `.mk`: `ξ₀` strongly `ℱ_0`-measurable and square
  integrable, and `OriginValues T C`: Assumption 2.2, the element `ξ₀` of `L²(Ω, ℱ₀; ℝⁿ)`
  represented by a function in its class.
<!-- def-review: Dissertation.WellPosedness.Spec.Assumption22 5efdb45a84324ede0000000000000000 by=claude-author source=B:ass:integ@620004bb45c9de38ffbb405a6295e80a8aff61dc88a42a54c5a0bfb6d715ceed -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.Assumption22--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.Assumption22 5efdb45a84324ede0000000000000000 by=claude-auditor source=B:ass:integ@620004bb45c9de38ffbb405a6295e80a8aff61dc88a42a54c5a0bfb6d715ceed -->
<!-- def-review: Dissertation.WellPosedness.Spec.Assumption22.mk f08ed69f41bd56a20000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.Assumption22.mk--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.Assumption22.mk f08ed69f41bd56a20000000000000000 by=claude-auditor -->
* `Spec.LipInteriorAt ℱ P t L C`: for all `(Θ, μ), (Θ', μ') ∈ 𝒟_t`, almost surely `|δb| + |δσ|_F +
  ‖δh‖ + |δf| ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖ + W₂(μ, μ'))`, the coefficients at `t` and `W₂` the
  Hilbert-norm `w2H`: the interior bound of Assumption 2.3 at one time.
<!-- def-review: Dissertation.WellPosedness.Spec.LipInteriorAt 0d5048c72ef913b66bcf6ee4c960f28a by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.LipInteriorAt--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.LipInteriorAt 0d5048c72ef913b66bcf6ee4c960f28a by=claude-auditor -->
* `Spec.LipInterior ℱ P T L C`: `LipInteriorAt ℱ P t L C` for almost every `t ∈ [0, T]`.
<!-- def-review: Dissertation.WellPosedness.Spec.LipInterior 0d5048c72ef913b6b4ca87ec39905193 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.LipInterior--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.LipInterior 0d5048c72ef913b6b4ca87ec39905193 by=claude-auditor -->
* `Spec.LipTerminal ℱ P T L g`: for strongly `ℱ_T`-measurable square-integrable `X_T, X'_T`, almost
  surely `|g(X_T, ρ) − g(X'_T, ρ')| ≤ L (|X_T − X'_T| + W₂(ρ, ρ'))`, `ρ, ρ'` their laws on `ℝⁿ`
  (`lawP2`, `w2P`): the terminal bound of Assumption 2.3.
<!-- def-review: Dissertation.WellPosedness.Spec.LipTerminal 50fea10a492649962d326ec49234e618 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.LipTerminal--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.LipTerminal 50fea10a492649962d326ec49234e618 by=claude-auditor -->
* `Spec.Assumption23 ℱ P T L C`, with constructor `.mk`: `L ≥ 0`, `LipInterior` and `LipTerminal`
  with `L`: Assumption 2.3.
<!-- def-review: Dissertation.WellPosedness.Spec.Assumption23 0d5048c72ef913b60000000000000000 by=claude-author source=B:ass:lip@b8f8011d64ebc530c32dbccf91a17ab0a565b6b0fd7c12eda5bada97aff51ffd -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Spec.Assumption23--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.Assumption23 0d5048c72ef913b60000000000000000 by=claude-auditor source=B:ass:lip@b8f8011d64ebc530c32dbccf91a17ab0a565b6b0fd7c12eda5bada97aff51ffd -->
<!-- def-review: Dissertation.WellPosedness.Spec.Assumption23.mk 6c3bcf190c1a21530000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Spec.Assumption23.mk--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.Assumption23.mk 6c3bcf190c1a21530000000000000000 by=claude-auditor -->
* `Constants n m α β₁ β₂`, with constructor `.mk`: `α, β₁, β₂ ≥ 0`, `α + β₁ > 0`, `β₁ + β₂ > 0`,
  `β₁ > 0` if `m < n`, and `α, β₂ > 0` if `m > n`: the conditions on the constants in Assumption
  2.5.
<!-- def-review: Dissertation.WellPosedness.Constants 523a9f9cc9be2abd0000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Constants--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Constants 523a9f9cc9be2abd0000000000000000 by=claude-auditor -->
<!-- def-review: Dissertation.WellPosedness.Constants.mk 0851194a5962ef650000000000000000 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Constants.mk--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Constants.mk 0851194a5962ef650000000000000000 by=claude-auditor -->
* `Spec.pairing27 G C t θ θ' μ μ'`: `⟨δb, Gᵀ δy⟩ + ⟨δσ, Gᵀ δz⟩_F + ⟨−δf, G δx⟩ + ∫_E ⟨δh(e), Gᵀ
  δu(e)⟩ ν(de)` at two points and two laws: the integrand of the left side of the interior
  inequality of Assumption 2.5. The mark integral is the Bochner integral of the product of two
  `L²(ν)` representatives, which is integrable and does not depend on the representatives.
<!-- def-review: Dissertation.WellPosedness.Spec.pairing27 ede49a3a3551d3de0749c24d2bf7198b by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.Spec.pairing27--claude-auditor--2026-10-19T03_45_01Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.pairing27 ede49a3a3551d3de0749c24d2bf7198b by=claude-auditor -->
* `Spec.Mono27At ℱ P t G β₁ β₂ C`: for all `(Θ, μ), (Θ', μ') ∈ 𝒟_t`, `pairing27` along them is
  integrable and its expectation is at most `−β₁ 𝔼[|Gᵀ δY|² + |Gᵀ δZ|²_F + ‖Gᵀ δU‖²] − β₂ 𝔼|G δX|²`
  (Bochner integrals): the interior inequality of Assumption 2.5 at one time. Choice: the existence
  of the expectation of the pairing is asked, which the printed display presupposes; under the
  joint measurability and Assumption 2.3 it holds at almost every time for all square-integrable
  inputs, the coefficient differences being then measurable and square integrable.
<!-- def-review: Dissertation.WellPosedness.Spec.Mono27At a59346236526d219b3e1099916102f71 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Spec.Mono27At--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.Mono27At a59346236526d219b3e1099916102f71 by=claude-auditor -->
* `Spec.Assumption25 ℱ P T G α β₁ β₂ C`, with constructor `.mk`: the terminal inequality
  `𝔼⟨δg_T, G δX_T⟩ ≥ α 𝔼|G δX_T|²` for strongly `ℱ_T`-measurable square-integrable `X_T, X'_T`, its
  pairing integrable; `Mono27At` for almost every `t ∈ [0, T]`; and `Constants`: Assumption 2.5,
  with the same choice for the terminal pairing.
<!-- def-review: Dissertation.WellPosedness.Spec.Assumption25 2ad64300a1211b960000000000000000 by=claude-author source=B:ass:mono@458c704c50984b796906ae68737de457547bce62e9f2e88ec0a742d4f7b0d280 -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Spec.Assumption25--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.Assumption25 2ad64300a1211b960000000000000000 by=claude-auditor source=B:ass:mono@458c704c50984b796906ae68737de457547bce62e9f2e88ec0a742d4f7b0d280 -->
<!-- def-review: Dissertation.WellPosedness.Spec.Assumption25.mk 0f5949362ae546510000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Spec.Assumption25.mk--claude-auditor--2026-10-19T03_45_00Z.md`).
<!-- def-review: Dissertation.WellPosedness.Spec.Assumption25.mk 0f5949362ae546510000000000000000 by=claude-auditor -->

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
<!-- def-review: Dissertation.WellPosedness.System.PaperWeakTuple f8659178ce7276550000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperWeakTuple--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.PaperWeakTuple f8659178ce7276550000000000000000 by=claude-auditor -->
<!-- def-review: Dissertation.WellPosedness.System.PaperWeakTuple.mk bd25e780ca59bc0f0000000000000000 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperWeakTuple.mk--claude-auditor--2026-10-19T03_52_30Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.PaperWeakTuple.mk bd25e780ca59bc0f0000000000000000 by=claude-auditor -->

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
  <!-- def-review: Dissertation.WellPosedness.System.PaperAdmissibleInt 6be52fa0d3961fab0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperAdmissibleInt--claude-auditor--2026-10-19T09_31_05Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.PaperAdmissibleInt 6be52fa0d3961fab0000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.WellPosedness.System.PaperAdmissibleInt.mk 9e454a38d7aa3b8f0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperAdmissibleInt.mk--claude-auditor--2026-10-19T09_31_12Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.PaperAdmissibleInt.mk 9e454a38d7aa3b8f0000000000000000 by=claude-auditor -->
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
  <!-- def-review: Dissertation.WellPosedness.System.PaperWeakSolutionInt 0dd47e8a79576bf20000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperWeakSolutionInt--claude-auditor--2026-10-19T09_31_25Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.PaperWeakSolutionInt 0dd47e8a79576bf20000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.WellPosedness.System.PaperWeakSolutionInt.mk 88d41182691dfcb90000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperWeakSolutionInt.mk--claude-auditor--2026-10-19T09_31_36Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.PaperWeakSolutionInt.mk 88d41182691dfcb90000000000000000 by=claude-auditor -->
* `Spec.PaperWeakSolutionIntEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ`: `PaperWeakSolutionInt` over
  `enlJoint 𝒢₀ D h𝒢₀`, the usual augmentation of the filtration of `W, N` enlarged at time `0` by
  a σ-algebra `𝒢₀` independent of the driver (`hind₀`), on which `W` stays Brownian and `N`
  Poisson: the standing basis of `paper/body.tex:131–143`.
  <!-- def-review: Dissertation.WellPosedness.Spec.PaperWeakSolutionIntEnl a03b8b3d0b5b5f35dc54c302d2c70a24 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Spec.PaperWeakSolutionIntEnl--claude-auditor--2026-10-19T08_07_21Z.md`).
  <!-- def-review: Dissertation.WellPosedness.Spec.PaperWeakSolutionIntEnl a03b8b3d0b5b5f35dc54c302d2c70a24 by=claude-auditor -->
* `PaperSpec.A.WeakSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U`: for some `γ`, `PaperWeakSolutionIntEnl`
  with the coordinates of `ξ₀`, and every path of `X` and of `Y` has left limits on `(0, T]`, so
  that with the right-continuity of `PaperWeakTuple` every path is càdlàg on `[0, T]`: the
  companion's "`Θ ∈ ℍ_weak` satisfying (1.1)". The existential absorbs the representative of the
  jump coefficient.
  <!-- def-review: Dissertation.PaperSpec.A.WeakSolution bf42c97d226817ae58445a0e39aa5d15 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.A.WeakSolution--claude-auditor--2026-10-19T09_30_42Z.md`).
  <!-- def-review: Dissertation.PaperSpec.A.WeakSolution bf42c97d226817ae58445a0e39aa5d15 by=claude-auditor -->
* `PaperSpec.A.Solution D h𝒢₀ hind₀ T C ξ₀ X Y Z U`: `WeakSolution` with
  `𝔼 sup_{t ∈ [0, T]} |X_t|² < ∞` and `𝔼 sup_{t ∈ [0, T]} |Y_t|² < ∞` (`esq`, the supremum inside
  the lower integral): a solution in `ℍ`. As `ℍ ⊂ 𝒮 ⊂ ℍ_weak` (`𝔼 sup ≥ sup 𝔼` and
  `𝔼 ∫_0^T ≤ T sup 𝔼`), the solution in `ℍ` of the companion's Theorem 3.5 is the solution in `𝒮`
  of `paper/body.tex:820–824`, unique already in `ℍ_weak` by its Theorem 3.3. The drift and driver
  integrals are pathwise, so no square integrability of `b` and `f` along `Θ` is asked; that
  matters only outside Assumptions 2.2–2.3.
  <!-- def-review: Dissertation.PaperSpec.A.Solution bf42c97d226817aeb326b2633e3dca6b by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.A.Solution--claude-auditor--2026-10-19T08_07_08Z.md`).
  <!-- def-review: Dissertation.PaperSpec.A.Solution bf42c97d226817aeb326b2633e3dca6b by=claude-auditor -->

Verdict: faithful with representation choices.

## A perturbation of the coefficients (`Robustness/Perturb.lean`)

Manuscript (Remark 3.2, body.tex:396–399): the linear benchmark with `b` replaced at the single
time `T/2` by `b(T/2, θ, μ) + y|y|`.

* `System.Coeffs.perturb C p = (b + p_b, σ + p_σ, h + p_h, f + p_f, g)`: the coefficients `C` with
  the interior coefficients of `p` added and the terminal function of `C`; the perturbation is
  recorded as a coefficient system whose terminal function is not used. Here it adds the drift
  `1_{t = T/2} y|y|` of Remark 3.2 to the linear benchmark (`benchYAbsYCoeffs`).
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.perturb 4810e11e4c9f2ac6af25365b8feb2717 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.Coeffs.perturb--claude-auditor--2026-10-19T03_52_46Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.Coeffs.perturb 4810e11e4c9f2ac6af25365b8feb2717 by=claude-auditor -->

Verdict: faithful.

## Image laws (`Dissertation/Law/P2.lean`)

Manuscript (§2.3, body.tex:189–191): "The state-law case is recovered by restricting the interior
law argument to `Law(X_s)`", the image of the tuple law under the projection onto the state.

* `Law.P2.map μ hP hlip`: the image law `P_# μ` along a measurable `P` with `‖P x‖ ≤ ‖x‖`, an
  element of `P₂(F)`, its second moment being at most that of `μ`; with the projection onto the
  state channel it is the `X`-marginal `margX` of the state-law case.
<!-- def-review: Dissertation.Law.P2.map ea792c02836fa5e80da2ef5c07e4b0e0 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Law.P2.map--claude-auditor--2026-10-19T04_00_01Z.md`).
<!-- def-review: Dissertation.Law.P2.map ea792c02836fa5e80da2ef5c07e4b0e0 by=claude-auditor -->

Verdict: faithful.

## The means of a law (`Examples/MeanField.lean`)

Manuscript (§8.1.1, §8.2.2, §8.2.4): the mean-field benchmarks depend on the law through the means
`m_X(μ) = 𝔼X`, `m_Y(μ) = 𝔼Y` of the tuple law and the barycentre `𝔟(ρ) = ∫ x ρ(dx)` of the
terminal law.

* `System.barycentre ρ = ∫ x ρ(dx)` (Bochner) for `ρ ∈ P₂(ℝⁿ)`: `𝔟(ρ)`; the identity is integrable
  under a law of finite second moment.
<!-- def-review: Dissertation.WellPosedness.System.barycentre 66075b028164ca3c9fd5e49e2c579b19 by=claude-author -->
Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.barycentre--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.barycentre 66075b028164ca3c9fd5e49e2c579b19 by=claude-auditor -->
* `System.tupleMean μ = ∫_H θ μ(dθ)` (Bochner): the vector `(m_X, m_Y, m_Z, m_U)(μ)` of the marginal
  means. When `L²(ν)` is separable (`E` countably generated and `ν` σ-finite, the paper's setting)
  the identity is integrable under `μ ∈ P₂(H)` and this is the mean. Without separability the
  identity need not be almost everywhere strongly measurable, and the integral can take Lean's junk
  value `0`; the statements that use `tupleMean` assume the paper's setting.
<!-- def-review: Dissertation.WellPosedness.System.tupleMean f12c7462da3145629603ec2e2a9cd3c9 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.tupleMean--claude-auditor--2026-10-19T03_42_25Z.md`).
<!-- def-review: Dissertation.WellPosedness.System.tupleMean f12c7462da3145629603ec2e2a9cd3c9 by=claude-auditor -->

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
<!-- def-review: Dissertation.PaperSpec.A.RepresentsMart 596b7f79cacb7e809185e74555b5b132 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.A.RepresentsMart--claude-auditor--2026-10-19T03_55_19Z.md`).
<!-- def-review: Dissertation.PaperSpec.A.RepresentsMart 596b7f79cacb7e809185e74555b5b132 by=claude-auditor -->

Verdict: faithful with representation choices.

## Paper B: the one-step increment and the grid drivers (`Dissertation/OneStep/`, `Dissertation/CoupledFBSDEJ/`)

* `L2IncrementStep μ H m m' τ`, with constructor and field `I`: a continuous linear map `I` from
  the square-integrable `m`-measurable `H`-valued integrands to `L²(μ)` with `‖I U‖² = τ ‖U‖²`,
  values orthogonal to `L²(m)` and `m'`-measurable. This is broader than the one-step stochastic
  integral `U ↦ ∫_{t_i}^{t_{i+1}} U dL` of a constant-in-time `ℱ_{t_i}`-measurable integrand: an
  abstract isometric step, asked neither to be local (`I(1_B U) = 1_B I U` for `B ∈ m`) nor to meet
  the conditional identities of Definition 3.3, only their unconditional forms: centred values (the
  constants lie in `L²(m)`) and the isometry in expectation. The paper's steps are those of the
  instance `levyL2GridDriversEnl` below, which are local (`isLocal_levyL2GridDriversEnl_step`) and
  satisfy Definition 3.3 (`Aposteriori/Def33.lean`).
  <!-- def-review: Dissertation.OneStep.L2IncrementStep cc140e07ff0ea2250000000000000000 by=claude-author -->
  Review by claude-auditor: broader (report `reports/Dissertation.OneStep.L2IncrementStep--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: Dissertation.OneStep.L2IncrementStep cc140e07ff0ea2250000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.OneStep.L2IncrementStep.mk 359c7d6d4887bfc20000000000000000 by=claude-author -->
  Review by claude-auditor: broader (report `reports/Dissertation.OneStep.L2IncrementStep.mk--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: Dissertation.OneStep.L2IncrementStep.mk 359c7d6d4887bfc20000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.OneStep.L2IncrementStep.I 61b0f8df3fd5840fe44fb4e9a9107ea7 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.OneStep.L2IncrementStep.I--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: Dissertation.OneStep.L2IncrementStep.I 61b0f8df3fd5840fe44fb4e9a9107ea7 by=claude-auditor -->
* `L2IncrementStep.incrFun S U`: an `m'`-strongly measurable representative of `I U` (a choice
  of representative; statements use it up to null sets).
  <!-- def-review: Dissertation.OneStep.L2IncrementStep.incrFun 711f86736349e75f558c5eeb24b88215 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.OneStep.L2IncrementStep.incrFun--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: Dissertation.OneStep.L2IncrementStep.incrFun 711f86736349e75f558c5eeb24b88215 by=claude-auditor -->
* `toLpMeas m hU hUm`: the class of an `m`-strongly measurable square-integrable `U` in
  `lpMeas` (the closed subspace of `L²` of `m`-measurable classes).
  <!-- def-review: Dissertation.OneStep.toLpMeas d772b0c82ed193a85e302df2939e7fcd by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.toLpMeas--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: Dissertation.OneStep.toLpMeas d772b0c82ed193a85e302df2939e7fcd by=claude-auditor -->
* `IsonormalFamily μ H m m' τ`, with constructor and field `j`: variables `j h`, `h ∈ H`, linear up
  to null sets, centred, square integrable with `E|j h|² = τ ‖h‖²`, `m'`-measurable up to null
  sets and independent of `m`: the increments `h ↦ ∫_{(s,t]} h dL` of a driver with independent
  increments on deterministic integrands.
  <!-- def-review: Dissertation.OneStep.IsonormalFamily cc140e07ff0ea2250000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.OneStep.IsonormalFamily--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: Dissertation.OneStep.IsonormalFamily cc140e07ff0ea2250000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.mk 55f5af81efc2e95d0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.OneStep.IsonormalFamily.mk--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.mk 55f5af81efc2e95d0000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.j a99d02bfd7fb288e65ddebc9daa43f4e by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.IsonormalFamily.j--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.j a99d02bfd7fb288e65ddebc9daa43f4e by=claude-auditor -->
* `setToL2 B h = 1_B · j h` (`0` for a non-measurable `B`), `setOp B` the same as a continuous
  linear map of `h`, `setToL2S T f = ∑ₓ T(f⁻¹{x}) x` and `setToL2Sₗ` its linear form on simple
  `L²` functions, `simpleOpₗ`/`simpleOp` the map `∑ₖ 1_{Bₖ} hₖ ↦ ∑ₖ 1_{Bₖ} j hₖ` on the
  `m`-measurable simple integrands (of the trimmed measure), `simpleToLpMeas` their inclusion
  into `lpMeas`, `extOp` the continuous extension of `simpleOp` to all of `lpMeas`, and
  `L2IncrementStep.ofIsonormal` the increment step it defines: the standard construction of the
  one-step integral as the isometric extension from simple integrands.
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.setToL2 1cb67e76137d7e8f72d4aac994b9c558 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.OneStep.IsonormalFamily.setToL2--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.setToL2 1cb67e76137d7e8f72d4aac994b9c558 by=claude-auditor -->
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.setOp 824aa37ca06c7c847eb1781613644f9a by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.IsonormalFamily.setOp--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.setOp 824aa37ca06c7c847eb1781613644f9a by=claude-auditor -->
  <!-- def-review: Dissertation.OneStep.setToL2S f7446eb269a9cbe465cfcacbf89a0aa7 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.setToL2S--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: Dissertation.OneStep.setToL2S f7446eb269a9cbe465cfcacbf89a0aa7 by=claude-auditor -->
  <!-- def-review: Dissertation.OneStep.setToL2Sₗ 8906ca6caeca814334c65d5ab91a31b2 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.setToL2Sₗ--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: Dissertation.OneStep.setToL2Sₗ 8906ca6caeca814334c65d5ab91a31b2 by=claude-auditor -->
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.simpleOpₗ 6172349495cadb8c84bafdebdee047a1 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.IsonormalFamily.simpleOpₗ--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.simpleOpₗ 6172349495cadb8c84bafdebdee047a1 by=claude-auditor -->
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.simpleOp e2376b79d551c80b0c75ef1166bf5240 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.IsonormalFamily.simpleOp--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.simpleOp e2376b79d551c80b0c75ef1166bf5240 by=claude-auditor -->
  <!-- def-review: Dissertation.OneStep.simpleToLpMeas 1f67191297ae97a45841bd6b2d61e9b2 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.simpleToLpMeas--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: Dissertation.OneStep.simpleToLpMeas 1f67191297ae97a45841bd6b2d61e9b2 by=claude-auditor -->
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.extOp 5707d014198fa6b0332495960ddefe0d by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.IsonormalFamily.extOp--claude-auditor--2026-10-19T03_44_35Z.md`).
  <!-- def-review: Dissertation.OneStep.IsonormalFamily.extOp 5707d014198fa6b0332495960ddefe0d by=claude-auditor -->
  <!-- def-review: Dissertation.OneStep.L2IncrementStep.ofIsonormal 9f2e5efe666849560f8c6edfb2a391ae by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.L2IncrementStep.ofIsonormal--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: Dissertation.OneStep.L2IncrementStep.ofIsonormal 9f2e5efe666849560f8c6edfb2a391ae by=claude-auditor -->
* `HGridDrivers μ N H`, with constructor and fields `ℱ`, `τ`, `step`: node σ-algebras
  `ℱ₀ ≤ … ≤ ℱ_N` below the ambient one, a step size `τ > 0` and an increment step from `ℱᵢ` to
  `ℱᵢ₊₁` with step size `τ` at each node: a uniform grid with its filtration and one-step
  integrals, broader than the paper's drivers as `L2IncrementStep` is (abstract steps, neither local
  nor with the conditional identities of Definition 3.3), and with `τ` not tied to a horizon. The
  paper's drivers are the instance `levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N` with `τ = T/N`: the
  cell increments `(ΔWᵢ, ΔÑᵢ)` of the Lévy driver over `enlJoint`, local and satisfying
  Definition 3.3. A statement over arbitrary `HGridDrivers` is broader than the printed claim, which
  is its instance at these drivers.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers 7c9504389d37cf6f0000000000000000 by=claude-author -->
  Review by claude-auditor: broader (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers--claude-auditor--2026-10-19T03_43_10Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers 7c9504389d37cf6f0000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers.mk d73777d0e9bc29060000000000000000 by=claude-author -->
  Review by claude-auditor: broader (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers.mk--claude-auditor--2026-10-19T03_43_18Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers.mk d73777d0e9bc29060000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers.ℱ 6fb75dc68873e0417bbb63d473fea26a by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers.ℱ--claude-auditor--2026-10-19T03_43_19Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers.ℱ 6fb75dc68873e0417bbb63d473fea26a by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers.τ 720e84ceb8a332bbe88a47e527a08280 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers.τ--claude-auditor--2026-10-19T03_43_18Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers.τ 720e84ceb8a332bbe88a47e527a08280 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers.step a82d1cb8a6b12ed88d2838b410a9f3d3 by=claude-author -->
  Review by claude-auditor: broader (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers.step--claude-auditor--2026-10-19T03_43_18Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers.step a82d1cb8a6b12ed88d2838b410a9f3d3 by=claude-auditor -->
* `HGridDrivers.LeFiltration D ℱ T`: `D.ℱ k ≤ ℱ (k T / N)` at every node `k ≤ N`, the node
  σ-algebras of the drivers inside the filtration `ℱ` at the nodes of the uniform grid of horizon
  `T`. It ties the drivers to the grid at which the scheme reads the coefficients
  (`HVecTuple.Follows`, at `gridPt T N i`); with `D.τ = T / N` it is the uniform grid of §3. For
  the grid drivers of the enlarged filtration it holds with equality
  (`levyL2GridDriversEnl_leFiltration`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers.LeFiltration de0f951db5f4fef0946e30c44ff6aced by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers.LeFiltration--claude-auditor--2026-10-19T04_08_46Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers.LeFiltration de0f951db5f4fef0946e30c44ff6aced by=claude-auditor -->
* `HGridDrivers.incr D i U`: the representative `incrFun` of `Iᵢ U` when `U` is square integrable
  and `ℱᵢ`-measurable, and `0` otherwise. The value off that class is a convention: in the
  estimator it is applied to the integrands `Zᵢ` of a candidate, which are in the class, and to the
  coefficient values `(σ, h)(tᵢ, Θᵢ, Law Θᵢ)` along it, which are in the class when the interior
  bound of Assumption 2.3 holds at the node (Convention 3.1) and the coefficients are jointly Borel
  (§2.3): against the input `(0, δ₀)`, whose coefficient value at the node is a fixed vector, the
  bound gives linear growth in `Θᵢ` (`HVecTuple.memLp_evalS`). The general theorems assume both
  (`thm_eff`, `thm_rel`), so there the convention is not reached.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers.incr db140ad7e1d53ac5f6df6c35488962ce by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HGridDrivers.incr--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HGridDrivers.incr db140ad7e1d53ac5f6df6c35488962ce by=claude-auditor -->
* `cum F i = ∑_{j < i} F j`: the cumulative sums along the nodes.
  <!-- def-review: Dissertation.CoupledFBSDEJ.cum 52351550d1d19d110105408a6c44efdc by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.cum--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.cum 52351550d1d19d110105408a6c44efdc by=claude-auditor -->
* `gridNode τ i = i τ`: the `i`-th node of the grid of step `τ`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.gridNode a8a80bf6aa8d49c580405fc49e2fa862 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.gridNode--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.gridNode a8a80bf6aa8d49c580405fc49e2fa862 by=claude-auditor -->
* `LevyL2Integrand d ν = ℝᵈ ⊕₂ L²(ν)`: the integrand `(z, u)` of one real coordinate, with
  `‖(z, u)‖² = |z|² + ‖u‖²_{L²(ν)}`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.LevyL2Integrand 1c1d1e03a7e1cb129a6f4e2a28250988 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.LevyL2Integrand--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.LevyL2Integrand 1c1d1e03a7e1cb129a6f4e2a28250988 by=claude-auditor -->
* `levyCellMap D s t (z, u) = ∑ⱼ zⱼ (Wʲ_t − Wʲ_s) + ∫_{(s,t]} ∫_E u dÑ`, the jump term the
  representative `compensatedProfileRepr` for the joint filtration at `t`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.levyCellMap 1ec1c85400872672048ad1c4fd50a38b by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.levyCellMap--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.levyCellMap 1ec1c85400872672048ad1c4fd50a38b by=claude-auditor -->
* `levyCellIsonormalOver`, `levyL2StepOver`, `levyL2GridStepOver`, `levyL2GridDriversOver`: the
  cell map over `(s, t]` as an isonormal family from `𝔽_s` to `𝔽_t` (for a filtration `𝔽`
  containing the joint one and independent of the cell maps), its increment step, the step over
  the grid cell `(iτ, (i+1)τ]`, and the grid drivers with node σ-algebras `𝔽_{iτ}`: the
  discrete drivers `(ΔWᵢ, ΔÑᵢ)` of the scheme over `𝔽`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.levyCellIsonormalOver d9184a8eee899057044f7dee635b9567 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.levyCellIsonormalOver--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.levyCellIsonormalOver d9184a8eee899057044f7dee635b9567 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.levyL2StepOver 1202394f1f8fe6c952879f6cfb7b64a5 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.levyL2StepOver--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.levyL2StepOver 1202394f1f8fe6c952879f6cfb7b64a5 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.levyL2GridStepOver 03537cb82b2d10dada708c82bafc7275 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.levyL2GridStepOver--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.levyL2GridStepOver 03537cb82b2d10dada708c82bafc7275 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.levyL2GridDriversOver 7b38271358128b0cc0f45023195806d4 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.levyL2GridDriversOver--claude-auditor--2026-10-19T03_44_34Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.levyL2GridDriversOver 7b38271358128b0cc0f45023195806d4 by=claude-auditor -->
* `levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N`: those drivers over the initially enlarged
  filtration `enlJoint 𝒢₀ D h𝒢₀` (joint filtration of the driver with an independent initial
  σ-algebra), the filtration of the paper's §2.1, on the grid `tᵢ = iτ`: the discrete drivers
  `(ΔWᵢ, ΔÑᵢ)` of Definition 3.3. Their steps are local and satisfy its increment identities
  (`def_incr_identities`); the statements take `τ = T/N`.
  <!-- def-review: Dissertation.Aposteriori.levyL2GridDriversEnl 3d8ae8f18db6cb1e84e882f4e639783c by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.levyL2GridDriversEnl--claude-auditor--2026-10-19T03_42_07Z.md`).
  <!-- def-review: Dissertation.Aposteriori.levyL2GridDriversEnl 3d8ae8f18db6cb1e84e882f4e639783c by=claude-auditor -->
* `gridDW D τ i j = Wʲ_{(i+1)τ} − Wʲ_{iτ}`: the increment `ΔWᵢʲ` of the driver's Brownian motion
  over the grid cell `(iτ, (i+1)τ]`, the paper's `ΔWᵢ` coordinatewise.
  <!-- def-review: Dissertation.Aposteriori.gridDW 58e686f20f263f72aab8e628aee06da7 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.gridDW--claude-auditor--2026-10-19T03_51_38Z.md`).
  <!-- def-review: Dissertation.Aposteriori.gridDW 58e686f20f263f72aab8e628aee06da7 by=claude-auditor -->
* `jumpIntegrand d ν u = (0, u)`: the embedding of a mark profile `u ∈ L²(ν)` into the integrands
  `ℝᵈ ⊕₂ L²(ν)`, a linear isometry.
  <!-- def-review: Dissertation.CoupledFBSDEJ.jumpIntegrand c675ca4c6fe27c17c5dec2213566e559 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.jumpIntegrand--claude-auditor--2026-10-19T03_51_55Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.jumpIntegrand c675ca4c6fe27c17c5dec2213566e559 by=claude-auditor -->
* `lpMeasCompL μ m e`, `L2IncrementStep.restrict S e`: composition with a linear isometry
  `e : H' → H` on the square-integrable `m`-measurable integrands, and the increment step
  `U ↦ Iᵢ (e ∘ U)` it induces; no new probabilistic content.
  <!-- def-review: Dissertation.OneStep.lpMeasCompL ac0e5df7599627f2f0e38ec509995362 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.lpMeasCompL--claude-auditor--2026-10-19T03_51_55Z.md`).
  <!-- def-review: Dissertation.OneStep.lpMeasCompL ac0e5df7599627f2f0e38ec509995362 by=claude-auditor -->
  <!-- def-review: Dissertation.OneStep.L2IncrementStep.restrict 4eb471c31fc97661eb07b069798a6f56 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.OneStep.L2IncrementStep.restrict--claude-auditor--2026-10-19T03_51_55Z.md`).
  <!-- def-review: Dissertation.OneStep.L2IncrementStep.restrict 4eb471c31fc97661eb07b069798a6f56 by=claude-auditor -->
* `gridJump D h𝒢₀ hind₀ hτ i ha ham = Iᵢ (0, a)`: for a square-integrable random mark profile `a`
  measurable at `tᵢ`, the compensated integral `∫ a ΔÑᵢ` over the cell `(tᵢ, tᵢ₊₁]`, the jump
  component of the increment step of `levyL2GridDriversEnl`. For a deterministic profile `u` and
  `a = 1_s u` it is `1_s ∫_{(tᵢ,tᵢ₊₁]} ∫ u dÑ` (`gridJump_indicator_ae_eq`), the paper's `∫ a ΔÑᵢ`.
  <!-- def-review: Dissertation.Aposteriori.gridJump 9fdaa46d9b9994999f57a196fa0ee1e2 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.gridJump--claude-auditor--2026-10-19T03_51_38Z.md`).
  <!-- def-review: Dissertation.Aposteriori.gridJump 9fdaa46d9b9994999f57a196fa0ee1e2 by=claude-auditor -->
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

## Paper B: discrete tuples, candidates, the estimator and the true error (`Dissertation/CoupledFBSDEJ/`, `Dissertation/Aposteriori/`)

* `HForwardData D` (constructor, fields `X`, `b`, `s`): a forward coordinate, square-integrable
  adapted states `Xₖ` and square-integrable `ℱᵢ`-measurable drift and integrand values `bᵢ`,
  `sᵢ ∈ H`; `HForwardData.sv` the integrand as an element of `lpMeas`; `HForwardData.IsScheme`
  the forward Euler step `X_{i+1} = Xᵢ + τ bᵢ + Iᵢ sᵢ` almost surely.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData 7c4cbbc20569f9c20000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData--claude-auditor--2026-10-19T03_43_02Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData 7c4cbbc20569f9c20000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.mk f3676bf1e374859f0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.mk--claude-auditor--2026-10-19T03_43_03Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.mk f3676bf1e374859f0000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.X 43226a7ab4926b22a6b0f5d89667fda4 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.X--claude-auditor--2026-10-19T03_43_02Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.X 43226a7ab4926b22a6b0f5d89667fda4 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.b 373bbd74819a40bccb92b559b46e7caa by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.b--claude-auditor--2026-10-19T03_43_02Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.b 373bbd74819a40bccb92b559b46e7caa by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.s bceb76f5014e3498318b2e029938bf36 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.s--claude-auditor--2026-10-19T03_43_03Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.s bceb76f5014e3498318b2e029938bf36 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.sv 9500a6933a2b84538a4a015745b6b8bf by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.sv--claude-auditor--2026-10-19T03_43_03Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.sv 9500a6933a2b84538a4a015745b6b8bf by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.IsScheme 727ee449ad54a69dcd0c29d9b3cf9291 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.IsScheme--claude-auditor--2026-10-19T03_43_02Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.IsScheme 727ee449ad54a69dcd0c29d9b3cf9291 by=claude-auditor -->
* `HBackwardData D` (constructor, fields `Y`, `Z`, `M`, `f`, `g`): a backward coordinate,
  square-integrable adapted `Yₖ`, `ℱᵢ`-measurable integrands `Zᵢ ∈ H`, a square-integrable
  adapted `M` with `M₀ = 0`, martingale increments orthogonal to every `Iᵢ U`, and driver and
  terminal values; `HBackwardData.Zv` the integrand in `lpMeas`; `HBackwardData.IsScheme`
  (constructor) `Y_{i+1} = Yᵢ − τ fᵢ + Iᵢ Zᵢ + (M_{i+1} − Mᵢ)` and `Y_N = g` almost surely:
  the backward Euler step with the Kunita–Watanabe remainder `ΔMᵢ`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData 7c4cbbc20569f9c20000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData--claude-auditor--2026-10-19T03_42_30Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData 7c4cbbc20569f9c20000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.mk cfac4be2c64f43d50000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.mk--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.mk cfac4be2c64f43d50000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.Y 9f925abd1185e35dcd83b5c676cfda67 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.Y--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.Y 9f925abd1185e35dcd83b5c676cfda67 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.Z 3525679aca8388cdd102f2ea04e38570 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.Z--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.Z 3525679aca8388cdd102f2ea04e38570 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.M 9f925abd1185e35d1658734e0904ab5e by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.M--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.M 9f925abd1185e35d1658734e0904ab5e by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.f 2615a3655a6d3717e544fbb736a31060 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.f--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.f 2615a3655a6d3717e544fbb736a31060 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.g f5a59fb2167d63c879794196f89b4527 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.g--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.g f5a59fb2167d63c879794196f89b4527 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.Zv 4bbeff889005f5bb4989f30779f36b2b by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.Zv--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.Zv 4bbeff889005f5bb4989f30779f36b2b by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme 82075c87768a18b90000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme 82075c87768a18b90000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme.mk 9d82c9b37d469baf0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme.mk--claude-auditor--2026-10-19T03_42_40Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme.mk 9d82c9b37d469baf0000000000000000 by=claude-auditor -->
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
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple 59b5a292e64875950000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple--claude-auditor--2026-10-19T03_43_32Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple 59b5a292e64875950000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.mk a2627fe727b224f20000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.mk--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.mk a2627fe727b224f20000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.fwd 08eefc0298356cb571f0283f0258d5ba by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.fwd--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.fwd 08eefc0298356cb571f0283f0258d5ba by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.bwd 1e711b1c0fa2851a6b06253b4ca7575c by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.bwd--claude-auditor--2026-10-19T03_43_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.bwd 1e711b1c0fa2851a6b06253b4ca7575c by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.IsScheme d0bfa353b77af8530000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.IsScheme--claude-auditor--2026-10-19T03_43_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.IsScheme d0bfa353b77af8530000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.IsScheme.mk 259ba01df6949a1c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.IsScheme.mk--claude-auditor--2026-10-19T03_43_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.IsScheme.mk 259ba01df6949a1c0000000000000000 by=claude-auditor -->
* `xAt`, `yAt`: the states `Xₖ ∈ ℝⁿ`, `Yₖ ∈ ℝᵐ`; `zuAt`: the integrand state
  `(Zᵢ, Uᵢ) ∈ ℝ^{m×d} ⊕₂ L²(ν; ℝᵐ)` whose coordinate `c` is the integrand of the backward
  coordinate `c`; `nodeState i = (Xᵢ, Yᵢ, Zᵢ, Uᵢ) ∈ H`, a point of `TupleH`, whose norm is the
  maximum of the channel norms. The norm enters through the laws: `Law Θᵢ ∈ P₂(TupleH)`, on which
  `w2P` is within a factor `2` of the paper's Hilbert-norm `W₂`; the statements with an exact
  constant use `w2H`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.xAt a93f3250ed8f04b7483e009ad7cc0446 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.xAt--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.xAt a93f3250ed8f04b7483e009ad7cc0446 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.yAt 38a6aa6843ed8bbbbaafee8b00696404 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.yAt--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.yAt 38a6aa6843ed8bbbbaafee8b00696404 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.zuAt a0a7a0d581d9df5628429fb75e6dc5f0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.zuAt--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.zuAt a0a7a0d581d9df5628429fb75e6dc5f0 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.nodeState d22a7a1d0d27c7cd7cc8952d2d30280c by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.nodeState--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.nodeState d22a7a1d0d27c7cd7cc8952d2d30280c by=claude-auditor -->
* `evalB`, `evalS`, `evalF`, `evalG`: `b`, `(σ_{a·}, h_a)`, `f` at `(tᵢ, Θᵢ, Law Θᵢ)` and
  `g(X_N, Law X_N)`, with `tᵢ = gridPt T N i` and the laws `lawP2` (of square-integrable node
  states, so never the junk `δ₀`); `HVecTuple.Follows` (constructor): the tuple's coefficient
  values are these. A tuple that solves the scheme and follows `C` satisfies the Euler steps
  (3.1)–(3.2) for `C` except their initial condition: an exact discrete solution also needs
  `X₀ = ξ₀`, and the step of the drivers to be that of the coefficient times, `τ = T/N`; the
  propositions add both (`DiscreteSolution`, or `X₀ = ξ₀` over `levyL2GridDriversEnl … hτ N`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalB 04b3cad50987a2d62db5b4fa9836573b by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalB--claude-auditor--2026-10-19T03_43_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalB 04b3cad50987a2d62db5b4fa9836573b by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalS 24c716c97fbdc7cb1df6c0cbcd005f36 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalS--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalS 24c716c97fbdc7cb1df6c0cbcd005f36 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalF 4513e8fea32b2586a6d07a039a85f2e2 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalF--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalF 4513e8fea32b2586a6d07a039a85f2e2 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalG 5089895a4a82d11d9ef6bc86cdebae16 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalG--claude-auditor--2026-10-19T03_44_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalG 5089895a4a82d11d9ef6bc86cdebae16 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.Follows 60763655de362e6f0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.Follows--claude-auditor--2026-10-19T03_43_32Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.Follows 60763655de362e6f0000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.Follows.mk 03f84998fbcb61190000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.Follows.mk--claude-auditor--2026-10-19T03_43_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.Follows.mk 03f84998fbcb61190000000000000000 by=claude-auditor -->
* `HVecTuple.EvalMemLp` (constructor, fields `b`, `s`, `f`): `evalB i a`, `evalS i a` and
  `evalF i c` are square integrable at every node and coordinate, the coefficients along the node
  states in `L²`. For the grid sampling of a solution it is what makes the auxiliary tuple of
  (B:eq:auxcont) a candidate (`auxSampled`); `lem_freezing_error` asserts it under `ω(τ) < ∞`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.EvalMemLp 60763655de362e6f0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.EvalMemLp--claude-auditor--2026-10-19T23_45_18Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.EvalMemLp 60763655de362e6f0000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.EvalMemLp.mk 36d12fabd1dc1b470000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.EvalMemLp.mk--claude-auditor--2026-10-19T23_45_21Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.EvalMemLp.mk 36d12fabd1dc1b470000000000000000 by=claude-auditor -->
* `gridPt T N i = i T / N`: the node `tᵢ` of the uniform grid.
  <!-- def-review: Dissertation.Aposteriori.gridPt ec0979baedac5e59e16cf05cacc9e0f7 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.gridPt--claude-auditor--2026-10-19T03_41_41Z.md`).
  <!-- def-review: Dissertation.Aposteriori.gridPt ec0979baedac5e59e16cf05cacc9e0f7 by=claude-auditor -->
* `HVecCand D n m` (constructor, fields `X`, `Y`, `Z`, `M`): a candidate of the estimator `Eπ`:
  adapted square-integrable states, square-integrable `ℱᵢ`-measurable integrands, and on every
  backward coordinate a square-integrable adapted `M` with `M₀ = 0`, `E[ΔMᵢ | ℱᵢ] = 0` and
  `E[ΔMᵢ · Iᵢ U] = 0` for every square-integrable `ℱᵢ`-measurable `U`: the class `𝒮_π`. As for
  `HVecTuple`, at the drivers `levyL2GridDriversEnl` the integrand of the coordinate `c` is
  `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)`, an isometric repackaging of `(Zᵢ, Uᵢ)`, and the conditions on `M`
  are the admissibility of Definition 3.3 (`isAdmissible_iff`, through the locality of the step).
  `HVecTuple.cand` is the candidate of a tuple, `HVecCand.toTuple` the tuple of a candidate with
  zero coefficient values (used only to read the coefficients along the candidate's node states).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand 59b5a292e64875950000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand 59b5a292e64875950000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.mk d2dc78eeac52cb520000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.mk--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.mk d2dc78eeac52cb520000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.X 1cc8960d8a3f0966ca48c3f8d235001d by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.X--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.X 1cc8960d8a3f0966ca48c3f8d235001d by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.Y 62f8944eaa1ec33a359956104f006aaa by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.Y--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.Y 62f8944eaa1ec33a359956104f006aaa by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.Z 3315643ba24f586541b26bb45924c220 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.Z--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.Z 3315643ba24f586541b26bb45924c220 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.M 62f8944eaa1ec33a728abde59a947f10 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.M--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.M 62f8944eaa1ec33a728abde59a947f10 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.cand 5fdddab9c4f6bb1e3b30937dc0370ab2 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.cand--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.cand 5fdddab9c4f6bb1e3b30937dc0370ab2 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.toTuple 3ac4ab72ebc63a939ae31b73f186a44f by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.toTuple--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.toTuple 3ac4ab72ebc63a939ae31b73f186a44f by=claude-auditor -->
* `HVecCand.resX`, `HVecCand.resY`: the cumulative residual paths of Definition 3.9,
  `Cˣᵢ = X_{i+1} − X₀ − ∑_{j≤i} (b_j τ + I_j (σ, h)_j)` and
  `Cʸᵢ = Y_{i+1} − Y₀ + ∑_{j≤i} (f_j τ − I_j (Z_j, U_j)) − M_{i+1}`, the coefficients read at
  the candidate's node states and laws.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.resX d9b31b328f74039231f274f8ea533a78 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.resX--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.resX d9b31b328f74039231f274f8ea533a78 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.resY 00e54a28cc5b4bef30f8942606030edb by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.resY--claude-auditor--2026-10-19T03_41_38Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.resY 00e54a28cc5b4bef30f8942606030edb by=claude-auditor -->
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
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.Epi 9d339a46aa27739b21f71ac93f74437d by=claude-author source=B:def:Epi@e11b8fe2d2979a9d09203fbdd6de9c0403120bfaa1df43bc483beeb135ad6790 source=B:eq:intro-epi@10c9dd5914fe8814a48cc8b899a1f229137650fc79cd4b0a35260240f7fe9802 -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.Epi--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.Epi 9d339a46aa27739b21f71ac93f74437d by=claude-auditor source=B:def:Epi@e11b8fe2d2979a9d09203fbdd6de9c0403120bfaa1df43bc483beeb135ad6790 source=B:eq:intro-epi@10c9dd5914fe8814a48cc8b899a1f229137650fc79cd4b0a35260240f7fe9802 -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.Dpi 28470905c599335c5f1a9d91d7baa692 by=claude-author source=B:eq:Dpi@586d9834f92e22a5edf4779a533f43e1abef92f907ab216c7cd262ac7f813505 -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.Dpi--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.Dpi 28470905c599335c5f1a9d91d7baa692 by=claude-auditor source=B:eq:Dpi@586d9834f92e22a5edf4779a533f43e1abef92f907ab216c7cd262ac7f813505 -->

Verdict: faithful with representation choices (the integrands as pairs in `ℝᵈ ⊕₂ L²(ν)`, the
admissibility of `M` as orthogonality to the steps, the step `D.τ`, the conventions of `lawP2` and
`incr`).

## Paper B: the coordinates of the integrand space (`Dissertation/Aposteriori/TupleCoords.lean`)

* `lpCoord ν k u = (e ↦ u(e)_k)`; `lpPiIsometry`/`lpPiEquiv`: `u ↦ (u_k)_k`,
  `L²(ν; ℝ^ι) ≃ₗᵢ (L²(ν))^{⊕₂ ι}`; `rowsEquiv`: `z ↦ (z_{k·})_k`, `ℝ^{ι×κ} ≃ₗᵢ (ℝ^κ)^{⊕₂ ι}` for
  the Frobenius norm; `piLpZip`: `(a, b) ↦ (aᵢ, bᵢ)ᵢ`; `integrandCoordEquiv`:
  `(z, u) ↦ (z_{k·}, u_k)_k`, the integrand of the whole tuple split into the integrands of its
  coordinates. All are the canonical coordinate isometries.
  <!-- def-review: Dissertation.Aposteriori.lpCoord 0d22b3b9ab737a32be296243ffb78dcd by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.lpCoord--claude-auditor--2026-10-19T03_42_13Z.md`).
  <!-- def-review: Dissertation.Aposteriori.lpCoord 0d22b3b9ab737a32be296243ffb78dcd by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.lpPiIsometry 39214b8521a916e04d6e53ce4164ebad by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.lpPiIsometry--claude-auditor--2026-10-19T03_42_13Z.md`).
  <!-- def-review: Dissertation.Aposteriori.lpPiIsometry 39214b8521a916e04d6e53ce4164ebad by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.lpPiEquiv cea84981548e82b07fca4f0d44b6903f by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.lpPiEquiv--claude-auditor--2026-10-19T03_42_13Z.md`).
  <!-- def-review: Dissertation.Aposteriori.lpPiEquiv cea84981548e82b07fca4f0d44b6903f by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.rowsEquiv b18f5cd8bce4b702ccda6baa3c81b781 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.rowsEquiv--claude-auditor--2026-10-19T03_42_13Z.md`).
  <!-- def-review: Dissertation.Aposteriori.rowsEquiv b18f5cd8bce4b702ccda6baa3c81b781 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.piLpZip 7a1a4aff50813c8ebac9f17f46a585df by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.piLpZip--claude-auditor--2026-10-19T03_42_13Z.md`).
  <!-- def-review: Dissertation.Aposteriori.piLpZip 7a1a4aff50813c8ebac9f17f46a585df by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.integrandCoordEquiv e350ef2c46abe161bb250b2cc8a2a854 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.integrandCoordEquiv--claude-auditor--2026-10-19T03_41_47Z.md`).
  <!-- def-review: Dissertation.Aposteriori.integrandCoordEquiv e350ef2c46abe161bb250b2cc8a2a854 by=claude-auditor -->

## Paper B: the linear benchmark of §8.1.1 (`Dissertation/Aposteriori/Benchmark.lean`)

* `kerPerpProj G`: the orthogonal projection of `ℝⁿ` onto `(ker G)^⊥`, which is `G⁺G` for the
  Moore–Penrose pseudoinverse `G⁺`.
  <!-- def-review: Dissertation.Aposteriori.kerPerpProj f9a7e6341a9f116b4e1325207985892d by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.kerPerpProj--claude-auditor--2026-10-19T03_41_54Z.md`).
  <!-- def-review: Dissertation.Aposteriori.kerPerpProj f9a7e6341a9f116b4e1325207985892d by=claude-auditor -->
* `benchCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀`: `b = ā G⁺G m_X(μ) − β₁ Gᵀ y`, `σ = σ₀ − β₁ Gᵀ z`,
  `h = h₀ − β₁ Gᵀ u`, `f = β₂ G x + c̄ G m_X(μ)`, `g(x, ρ) = G x + Ḡ G 𝔟(ρ)`, with `m_X(μ)` the
  state mean of the tuple law (`tupleMean`) and `𝔟(ρ)` the barycentre; `Gᵀ` is the adjoint of
  `GX`, `GZ`, `GU`. This is the benchmark of §8.1.1 entry by entry, with `G*` read as `Gᵀ`.
  <!-- def-review: Dissertation.Aposteriori.benchCoeffs eb09909362514ec854422a773006fcba by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.benchCoeffs--claude-auditor--2026-10-19T03_41_35Z.md`).
  <!-- def-review: Dissertation.Aposteriori.benchCoeffs eb09909362514ec854422a773006fcba by=claude-auditor -->

## Paper B: the inventory benchmark of §8.2.4 (`Dissertation/Aposteriori/BenchmarkInventory.lean`)

* `inventoryCoeffs ν κ ā R Q Q̄ Q_T Q̄_T σ₀ h₀`: on `H = ℝⁿ × ℝⁿ × ℝ^{n×d} × L²(ν; ℝⁿ)`,
  `b = −κ x − ā m_X(μ) − R⁻¹ y`, `σ = σ₀`, `h = h₀`,
  `f = −κ y − ā m_Y(μ) + Q (x − m_X(μ)) + Q̄ m_X(μ)`, `g(x, ρ) = Q_T (x − 𝔟(ρ)) + Q̄_T 𝔟(ρ)`,
  with `m_X`, `m_Y` the state and value means of the tuple law and `𝔟` the barycentre. With
  `−dY = f dt − Z dW − U dÑ` this is the printed Hamiltonian system of §8.2.4 coordinate by
  coordinate (`m_t = 𝔼X_t`, the backward mean term `−ā 𝔼Y_t`); the
  paper's benchmark is `n = d = 1`. The scalars act on every coordinate alike.
  <!-- def-review: Dissertation.Aposteriori.inventoryCoeffs 42bc3ff7f4019d8ee8092ad6a837507d by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.inventoryCoeffs--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: Dissertation.Aposteriori.inventoryCoeffs 42bc3ff7f4019d8ee8092ad6a837507d by=claude-auditor -->

## Paper B: training batches and empirical laws (`Dissertation/Law/Empirical.lean`, `Dissertation/Aposteriori/TrainingBatch.lean`)

* `empiricalMeasure x = (1/B) ∑_b δ_{x_b}`; `P2.empirical x`: the same as an element of `P₂(E)`
  (for `B ≥ 1`).
  <!-- def-review: Dissertation.Law.empiricalMeasure 9aa984bd2a26c30a5397c48a2bf328b4 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.empiricalMeasure--claude-auditor--2026-10-19T04_00_02Z.md`).
  <!-- def-review: Dissertation.Law.empiricalMeasure 9aa984bd2a26c30a5397c48a2bf328b4 by=claude-auditor -->
  <!-- def-review: Dissertation.Law.P2.empirical ec3c214583fd079641db5cae150eeb9a by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2.empirical--claude-auditor--2026-10-19T04_00_02Z.md`).
  <!-- def-review: Dissertation.Law.P2.empirical ec3c214583fd079641db5cae150eeb9a by=claude-auditor -->
* `TrainBatch Ω ν B N n m d` (constructor, fields `X`, `Y`, `Z`, `incr`): `B` particles with states,
  integrands `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)` and realised increments `w ↦ I^{(b)}_i w`, all
  functions of the sample point. No law, linearity or measurability is imposed on the
  increments, so statements over `TrainBatch` are pathwise and hold in particular for the
  simulated Brownian and compensated Poisson increments of §8.2.1.
  <!-- def-review: Dissertation.Aposteriori.TrainBatch 20bde4b5641d2b320000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch--claude-auditor--2026-10-19T04_02_33Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch 20bde4b5641d2b320000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.mk 821cf4bec1f33f0a0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.mk--claude-auditor--2026-10-19T04_05_15Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.mk 821cf4bec1f33f0a0000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.X 74a4b99afb52a74c0f1eb8a434678af0 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.X--claude-auditor--2026-10-19T04_03_06Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.X 74a4b99afb52a74c0f1eb8a434678af0 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.Y 1d224b5482c47d8c8004b7ad690906af by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.Y--claude-auditor--2026-10-19T04_03_20Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.Y 1d224b5482c47d8c8004b7ad690906af by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.Z b887b7016067841da30ed0258ce29157 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.Z--claude-auditor--2026-10-19T04_03_25Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.Z b887b7016067841da30ed0258ce29157 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.incr 29888bbafff43c0d0892986ec3df37e9 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.incr--claude-auditor--2026-10-19T04_04_21Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.incr 29888bbafff43c0d0892986ec3df37e9 by=claude-auditor -->
* `xAt`, `nodeState`: the particle's forward state and node state `Θ^{(b)}_i ∈ H`; `lawHat i`:
  the same-batch empirical tuple law `μ̂ᵢ = (1/B) ∑_b δ_{Θ^{(b)}_i}`; `lawHatT`: the empirical
  terminal law `ρ̂_N = (1/B) ∑_b δ_{X^{(b)}_N}`.
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.xAt 21016ffb617b039a6ae5442e724a8f2f by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.xAt--claude-auditor--2026-10-19T04_05_53Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.xAt 21016ffb617b039a6ae5442e724a8f2f by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.nodeState 16fe29c0fe15932d935b6e11854d78d0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.nodeState--claude-auditor--2026-10-19T04_05_20Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.nodeState 16fe29c0fe15932d935b6e11854d78d0 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.lawHat 8ad3a214d92e8e975da0b0afbbd1e28f by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.lawHat--claude-auditor--2026-10-19T04_04_25Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.lawHat 8ad3a214d92e8e975da0b0afbbd1e28f by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.lawHatT 56bbe2796a109b33e46f30a63cbc4f2d by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.lawHatT--claude-auditor--2026-10-19T04_04_37Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.lawHatT 56bbe2796a109b33e46f30a63cbc4f2d by=claude-auditor -->
* `drift`, `fwdIntegrand`, `driver`, `terminal`: `b`, `(σ_{a·}, h_a)`, `f` at
  `(tᵢ, Θ^{(b)}_i, μ̂ᵢ)` and `g(X^{(b)}_N, ρ̂_N)`.
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.drift 4dbcce270caa15c06218953340b7845d by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.drift--claude-auditor--2026-10-19T04_03_40Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.drift 4dbcce270caa15c06218953340b7845d by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.fwdIntegrand e77d9442410b55192997f2e00d3e5f13 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.fwdIntegrand--claude-auditor--2026-10-19T04_04_17Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.fwdIntegrand e77d9442410b55192997f2e00d3e5f13 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.driver 373bea195632aeac2fd791156719c826 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.driver--claude-auditor--2026-10-19T04_03_52Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.driver 373bea195632aeac2fd791156719c826 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.terminal f5467f190aa187c3b032d659f5b5f30c by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.terminal--claude-auditor--2026-10-19T04_05_42Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.terminal f5467f190aa187c3b032d659f5b5f30c by=claude-auditor -->
* `defect`: `ρ^{(b)}_{c,i} = Y_{c,i+1} − Y_{c,i} + f_c τ − Iᵢ (Z_{c·,i}, U_{c,i})`; `mismatch`:
  `e^{(b)}_c = Y_{c,N} − g_c`; `resX`, `resY`: the cumulative residual paths of Definition 3.9 at
  the same-batch laws, with no orthogonal martingale.
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.defect 373bea195632aeac842244260be5b2a8 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.defect--claude-auditor--2026-10-19T04_03_35Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.defect 373bea195632aeac842244260be5b2a8 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.mismatch f5467f190aa187c3a26186defaea3113 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.mismatch--claude-auditor--2026-10-19T04_05_06Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.mismatch f5467f190aa187c3a26186defaea3113 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.resX 4dbcce270caa15c0c5b2f1dfbd7afc62 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.resX--claude-auditor--2026-10-19T04_05_25Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.resX 4dbcce270caa15c0c5b2f1dfbd7afc62 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.resY 373bea195632aeac499cbbf9d0831e81 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.resY--claude-auditor--2026-10-19T04_05_31Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.resY 373bea195632aeac499cbbf9d0831e81 by=claude-auditor -->
* `loss = (1/B) ∑_b (E|e^{(b)}|² + τ⁻¹ ∑ᵢ E|ρ^{(b)}_i|²)`; `estimator = (1/B) ∑_b (E|X^{(b)}_0 −
  ξ^{(b)}_0|² + E|e^{(b)}|²) + maxᵢ (1/B) ∑_b E|Cˣᵢ|² + maxᵢ (1/B) ∑_b E|Cʸᵢ|²`, expectations as
  `[0, ∞]`-valued integrals; `IsForwardSimulated` (constructor): `X^{(b)}_0 = ξ^{(b)}_0` and the
  forward step at the same-batch laws, pointwise. The loss and the estimator are those of
  §8.2.1, the batch average over the particles standing for the expectation.
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.loss 1c573cdab736b698b8f5eaebc0390d67 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.loss--claude-auditor--2026-10-19T04_04_52Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.loss 1c573cdab736b698b8f5eaebc0390d67 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.estimator 90c7da7cd6a80a0b997aeecc025312a4 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.TrainBatch.estimator--claude-auditor--2026-10-19T04_04_07Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.estimator 90c7da7cd6a80a0b997aeecc025312a4 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.IsForwardSimulated c4c182e101d83e700000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.IsForwardSimulated--claude-auditor--2026-10-19T04_02_48Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.IsForwardSimulated c4c182e101d83e700000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.IsForwardSimulated.mk e71035d02c5016a90000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TrainBatch.IsForwardSimulated.mk--claude-auditor--2026-10-19T04_02_53Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.IsForwardSimulated.mk e71035d02c5016a90000000000000000 by=claude-auditor -->

## Paper B: the dissipation matrix of Remark D.3 (`PaperSpec/B/AppD.lean`)

* `fulllawDissipation β₁ β₂ ν(E) c_G λ_X λ_Y λ_Z λ_U`: the printed `4 × 4` matrix entry by entry,
  rows and columns ordered `(δX̄, δȲ, δZ̄, δŪ)`, `√c_G` the real square root.
  <!-- def-review: Dissertation.PaperSpec.B.fulllawDissipation f49a0a0ee8d31503b11ee67b5d04a5ca by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.fulllawDissipation--claude-auditor--2026-10-19T03_44_03Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.fulllawDissipation f49a0a0ee8d31503b11ee67b5d04a5ca by=claude-auditor -->

## Paper B: the infinite-activity mark space of §8.1.5 (`Dissertation/Aposteriori/BenchmarkInfActivity.lean`, `Dissertation/Aposteriori/CutoffCompletion.lean`)

* `nuInf Λ`: Lebesgue measure on `(0, 1]` with density `Λ / e²` (as `ENNReal.ofReal`), a measure on
  `ℝ` carried by `(0, 1]`: the paper's `ν(de) = Λ e⁻² de` on `E = (0, 1]`. For `Λ ≥ 0` the density
  is the printed one.
  <!-- def-review: Dissertation.Aposteriori.nuInf be495e9c036cce7ad36de0d0a32c6f47 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.nuInf--claude-auditor--2026-10-19T03_51_38Z.md`).
  <!-- def-review: Dissertation.Aposteriori.nuInf be495e9c036cce7ad36de0d0a32c6f47 by=claude-auditor -->
* `cosBasis j e`: `1` for `j = 0`, `√2 cos(jπe)` otherwise: the orthonormal cosine basis `φⱼ` of
  `L²([0, 1], de)` of §8.1.4.
  <!-- def-review: Dissertation.Aposteriori.cosBasis d8a1e1d3a7fab713676e78c941d8a7db by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.cosBasis--claude-auditor--2026-10-19T03_41_37Z.md`).
  <!-- def-review: Dissertation.Aposteriori.cosBasis d8a1e1d3a7fab713676e78c941d8a7db by=claude-auditor -->
* `weightedFeature j e = e φⱼ(e)`: the weighted features `qⱼ` of §8.1.5.
  <!-- def-review: Dissertation.Aposteriori.weightedFeature d8a1e1d3a7fab713b26f8cf09969adfb by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.weightedFeature--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: Dissertation.Aposteriori.weightedFeature d8a1e1d3a7fab713b26f8cf09969adfb by=claude-auditor -->
* `markGram ν s J = (∫_s qⱼ qₖ dν)_{j,k<J}`: the Gram matrix of the first `J` features on the
  mark set `s`. At `s = (0, η]` it is the small-jump covariance `Σ(η)` of §8.1.5 ("the small-jump
  channel `(0, η]` contributes the closed-form covariance `Σ(η)` on `V_J`"), at `s = (η, ∞)` the
  large-jump Gram, at `s = ℝ` the Gram of the full measure.
  <!-- def-review: Dissertation.Aposteriori.markGram 9027336d937ccd12992c9e39a1e35639 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.markGram--claude-auditor--2026-10-19T04_00_02Z.md`).
  <!-- def-review: Dissertation.Aposteriori.markGram 9027336d937ccd12992c9e39a1e35639 by=claude-auditor -->

## Paper B: the full-tuple-law variant of §8.1.2 (`Dissertation/Aposteriori/BenchmarkFullTuple.lean`)

* `markIntegral ν u = ∫_E u dν` on `L²(ν; F)` for a finite `ν`, a continuous linear map.
  <!-- def-review: Dissertation.Aposteriori.markIntegral 1c33f283069e517ef354a63a87746899 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.markIntegral--claude-auditor--2026-10-19T03_43_53Z.md`).
  <!-- def-review: Dissertation.Aposteriori.markIntegral 1c33f283069e517ef354a63a87746899 by=claude-auditor -->
* `matOneEquiv`: the identification of `ℝ^{1×1}` with `ℝ¹`, a `1 × 1` matrix sent to its entry.
  <!-- def-review: Dissertation.Aposteriori.matOneEquiv b2dca3f3b88d14b3c08017224fc88cdd by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.matOneEquiv--claude-auditor--2026-10-19T03_43_59Z.md`).
  <!-- def-review: Dissertation.Aposteriori.matOneEquiv b2dca3f3b88d14b3c08017224fc88cdd by=claude-auditor -->
* `correctedFullTupleStat ν λ_X λ_Y λ_Z λ_U (x, y, z, u) = λ_X x + λ_Y y + λ_Z z + λ_U ∫_E u dν`: the
  printed linear statistic, so that `𝔪(μ) = correctedFullTupleStat (mean of μ)` is
  `λ_X 𝔼X + λ_Y 𝔼Y + λ_Z 𝔼Z + λ_U 𝔼∫_E U dν` along `μ = Law(Θ)`.
  <!-- def-review: Dissertation.Aposteriori.correctedFullTupleStat 8231b37640925f02015352c482fd9a5a by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.correctedFullTupleStat--claude-auditor--2026-10-19T03_43_47Z.md`).
  <!-- def-review: Dissertation.Aposteriori.correctedFullTupleStat 8231b37640925f02015352c482fd9a5a by=claude-auditor -->
* `correctedFullTupleCoeffs ν β₁ β₂ λ_X λ_Y λ_Z λ_U σ₀ h₀`: `b = 𝔪(μ) − β₁ y`, `σ = σ₀ − β₁ z`,
  `h = h₀ − β₁ u`, `f = β₂ x`, `g(x, ρ) = x`, the scalar system `n = m = d = 1`, `G = 1`, of
  §8.1.2 with every coefficient as printed; the statistic enters the drift only. The mark space is
  any finite measure space; the paper's single mark is `ν = δ` with `ν(E) = 1`, where
  `∫_E u dν = ν(E) u`. The word "corrected" in this name and in `correctedFullTupleStat` has no
  meaning in the paper: this is the printed §8.1.2 system.
  <!-- def-review: Dissertation.Aposteriori.correctedFullTupleCoeffs dbe7af6f22ce2681b0b37e77bf10c179 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.correctedFullTupleCoeffs--claude-auditor--2026-10-19T03_43_42Z.md`).
  <!-- def-review: Dissertation.Aposteriori.correctedFullTupleCoeffs dbe7af6f22ce2681b0b37e77bf10c179 by=claude-auditor -->

Verdict: faithful.

## Paper B: the plug-in estimator of Proposition C.2 (`Dissertation/Aposteriori/HVecPlugIn.lean`, `Dissertation/Aposteriori/HVecPlugInBridge.lean`)

* `HVecTuple.evalAtB`, `evalAtS`, `evalAtF`: the coefficients `b`, `(σ_{a·}, h_a)`, `f` at the
  node `tᵢ = iT/N`, read along the node state `Θᵢ = (Xᵢ, Yᵢ, Zᵢ, Uᵢ)` at the law `ϱᵢ` in place
  of `Law Θᵢ`, coordinatewise; `evalAtG`: `g(X_N, ρ)` with `ρ` in place of `Law X_N`. At
  `ϱ = Law Θ`, `ρ = Law X_N` they are `evalB`, `evalS`, `evalF`, `evalG` (definitionally:
  `Θ.evalB C T = Θ.evalAtB C T Θ.lawFlow` holds by `rfl`, and likewise for the other three).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalAtB 87e83fb00dc4ff76344cf4337b6281e9 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalAtB--claude-auditor--2026-10-19T03_45_06Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalAtB 87e83fb00dc4ff76344cf4337b6281e9 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalAtS 749106ba2b6386f05359e3a9d35151c9 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalAtS--claude-auditor--2026-10-19T03_45_22Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalAtS 749106ba2b6386f05359e3a9d35151c9 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalAtF b775299faa2a05d0906c7bd0a65457e5 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalAtF--claude-auditor--2026-10-19T03_45_11Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalAtF b775299faa2a05d0906c7bd0a65457e5 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalAtG a1334671f10100091c60ef7e52ab1933 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.evalAtG--claude-auditor--2026-10-19T03_45_16Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalAtG a1334671f10100091c60ef7e52ab1933 by=claude-auditor -->
* `HVecCand.resXAt`, `HVecCand.resYAt`: the cumulative residual paths of Definition 3.9 with the
  coefficients read at `ϱ`, `Cˣᵢ(ϱ) = X_{i+1} − X₀ − ∑_{j≤i} (b(t_j, Θ_j, ϱ_j) τ + I_j (σ, h)(t_j,
  Θ_j, ϱ_j))` and `Cʸᵢ(ϱ) = Y_{i+1} − Y₀ + ∑_{j≤i} (f(t_j, Θ_j, ϱ_j) τ − I_j (Z_j, U_j)) −
  M_{i+1}`; the same expressions as `resX`, `resY` with `evalAt*` for `eval*`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.resXAt 2e88b04073157b92ae2652d69e48ce09 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.resXAt--claude-auditor--2026-10-19T03_44_55Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.resXAt 2e88b04073157b92ae2652d69e48ce09 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.resYAt 9293c777a9e1777f3069c3a924261244 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.resYAt--claude-auditor--2026-10-19T03_45_01Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.resYAt 9293c777a9e1777f3069c3a924261244 by=claude-auditor -->
* `HVecCand.EpiPlug C T ξ₀ ϱ ρ = E|X₀ − ξ₀|² + E|Y_N − g(X_N, ρ)|² + maxᵢ E|Cˣᵢ(ϱ)|²
  + maxᵢ E|Cʸᵢ(ϱ)|²`: the estimator of Definition 3.9 with the law flow replaced as printed; at the
  candidate's laws it is `Epi` (`EpiPlug_lawFlow`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.EpiPlug 72038e2812ddbcd300b343bf3944958c by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.EpiPlug--claude-auditor--2026-10-19T03_44_42Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.EpiPlug 72038e2812ddbcd300b343bf3944958c by=claude-auditor -->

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
  <!-- def-review: Dissertation.Aposteriori.Spec.Convention31 b846b9d3e7e8aad10000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.Spec.Convention31--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: Dissertation.Aposteriori.Spec.Convention31 b846b9d3e7e8aad10000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.Spec.Convention31.mk 753bf09c966247fd0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.Spec.Convention31.mk--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: Dissertation.Aposteriori.Spec.Convention31.mk 753bf09c966247fd0000000000000000 by=claude-auditor -->

Verdict: faithful, with the reading of the node constants recorded above.

## Paper B: the perturbed scheme of Proposition 3.5 (`CoupledFBSDEJ/HGridPertHalves.lean`, `CoupledFBSDEJ/HGridVectorStabilityPert.lean`)

* `HFwdPert D`, with constructor and fields `χ`, `γ`: the forward defects of one forward
  coordinate, a real drift defect `χᵢ` and an `H`-valued integrand defect `γᵢ`, square
  integrable and `ℱ_{tᵢ}`-measurable. For the coordinate `a` at a Lévy driver `γᵢ` is the pair
  (row `a` of the paper's `γᵢ`, coordinate `a` of `ηᵢ`), so `∑ₐ E‖γ_{a,i}‖² = E|γᵢ|²_F + E‖ηᵢ‖²`.
  `HFwdPert.γv i`: `γᵢ` as an element of `L²(Ω, ℱ_{tᵢ}; H)`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert 7c4cbbc20569f9c20000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert 7c4cbbc20569f9c20000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert.mk 13f8a9dc9f589f870000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert.mk--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert.mk 13f8a9dc9f589f870000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert.χ 7b4ba8cd908674890c4f2eb01d2157e8 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert.χ--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert.χ 7b4ba8cd908674890c4f2eb01d2157e8 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert.γ 0578c4a42b0419ffa360119cefbbe422 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert.γ--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert.γ 0578c4a42b0419ffa360119cefbbe422 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert.γv f36532e1d955441757f398a1f9055f22 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert.γv--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert.γv f36532e1d955441757f398a1f9055f22 by=claude-auditor -->
* `HBwdPert D`, with constructor and fields `φ`, `ζ`: the backward defects of one backward
  coordinate, a real driver defect `φᵢ`, square integrable and `ℱ_{tᵢ}`-measurable, and a real
  terminal defect `ζ`, square integrable and measurable at the last node, `ℱ_T`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBwdPert 1d298aec3fe8ae900000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBwdPert--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBwdPert 1d298aec3fe8ae900000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBwdPert.mk cdabe7501e16ad1b0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HBwdPert.mk--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBwdPert.mk cdabe7501e16ad1b0000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBwdPert.φ 71d6f1b96077738b33e0977e7473bdd8 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HBwdPert.φ--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBwdPert.φ 71d6f1b96077738b33e0977e7473bdd8 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBwdPert.ζ ea465738c5d439eb727e0a2b1cb36976 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HBwdPert.ζ--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBwdPert.ζ ea465738c5d439eb727e0a2b1cb36976 by=claude-auditor -->
* `HVecPert D n m`, with constructor and fields `fwd`, `bwd`: forward defects for each of the
  `n` forward coordinates and backward defects for each of the `m` backward coordinates, the
  paper's data `(χ, γ, η, φ, ζ)` coordinatewise. (Its inductive hash is that of `HVecTuple`, a
  structure of the same shape; the field types are in the hashes of `fwd`, `bwd`.)
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert 59b5a292e64875950000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecPert--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert 59b5a292e64875950000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.mk 856e1923490fd6230000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.mk--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.mk 856e1923490fd6230000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.fwd e75ef97f23de391474e6adb4a0146ee0 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.fwd--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.fwd e75ef97f23de391474e6adb4a0146ee0 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.bwd 6a88d8f931d7946874d8c62072a516d1 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.bwd--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.bwd 6a88d8f931d7946874d8c62072a516d1 by=claude-auditor -->
* `HForwardData.IsPerturbed F P`: almost surely at every step,
  `X_{i+1} = Xᵢ + τ (bᵢ + χᵢ) + Iᵢ(sᵢ + γᵢ)`, with `Iᵢ` the increment of the step (`incrFun`,
  reviewed with the drivers). At a Lévy driver, with `sᵢ = (σ_{a·}, h_a)ᵢ`, the increment is
  `(σᵢ + γᵢ) ΔWᵢ + ∫ (hᵢ + ηᵢ) dÑᵢ` by linearity, so this is (3.3) for the coordinate.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.IsPerturbed f97c01bc58af14a1561f1c294bec3922 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HForwardData.IsPerturbed--claude-auditor--2026-10-19T04_09_22Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HForwardData.IsPerturbed f97c01bc58af14a1561f1c294bec3922 by=claude-auditor -->
* `HBackwardData.IsPerturbed B Q`, with constructor: almost surely at every step,
  `Y_{i+1} = Yᵢ − τ (fᵢ − φᵢ) + Iᵢ(Zᵢ) + (M_{i+1} − Mᵢ)`, and `Y_N = g + ζ` almost surely: (3.4)
  for the coordinate, `ΔY'ᵢ = −f'ᵢ τ + Z'ᵢ ΔWᵢ + ∫ U'ᵢ dÑᵢ + ΔM'ᵢ + φᵢ τ`,
  `Y'_N = g(X'_N, Law X'_N) + ζ`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.IsPerturbed 0a1f7912ea7addea0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.IsPerturbed--claude-auditor--2026-10-19T04_09_22Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.IsPerturbed 0a1f7912ea7addea0000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.IsPerturbed.mk d88387ea724866660000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HBackwardData.IsPerturbed.mk--claude-auditor--2026-10-19T04_09_22Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBackwardData.IsPerturbed.mk d88387ea724866660000000000000000 by=claude-auditor -->
* `HVecTuple.IsPerturbedScheme Θ' pert`, with constructor: every forward coordinate satisfies
  `HForwardData.IsPerturbed` with its forward defects and every backward coordinate
  `HBackwardData.IsPerturbed` with its backward defects. With `Θ'.Follows C T` (the coefficient
  values `bᵢ, sᵢ, fᵢ, g` are those of `C` along `Θ'` at its own laws) this is (3.3)–(3.4), and
  `Θ'` is in `𝒮_π` as an `HVecTuple`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme 8ed0f3676afce08f0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme--claude-auditor--2026-10-19T04_09_22Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme 8ed0f3676afce08f0000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme.mk b0724a125f1da8f40000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme.mk--claude-auditor--2026-10-19T04_09_22Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme.mk b0724a125f1da8f40000000000000000 by=claude-auditor -->

## Paper B: propositions of the well-posedness paper used as statements of Paper B

* `PaperSpec.A.eq_coupling`, `PaperSpec.A.eq_couplingT`: the coupling bounds (2.8), (2.9).
  <!-- def-review: Dissertation.PaperSpec.A.eq_coupling ed839d34f480cba17af7c36ae6c33114 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.A.eq_coupling--claude-auditor--2026-10-19T04_00_01Z.md`).
  <!-- def-review: Dissertation.PaperSpec.A.eq_coupling ed839d34f480cba17af7c36ae6c33114 by=claude-auditor -->
  <!-- def-review: Dissertation.PaperSpec.A.eq_couplingT ed839d34f480cba1b0b3c75b14edd5d3 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.A.eq_couplingT--claude-auditor--2026-10-19T04_00_01Z.md`).
  <!-- def-review: Dissertation.PaperSpec.A.eq_couplingT ed839d34f480cba1b0b3c75b14edd5d3 by=claude-auditor -->
* `PaperSpec.A.sec2_separable`, `PaperSpec.A.sec2_prp`: separability of `L²(ν; ℝʲ)` for `ν`
  σ-finite on a countably generated space, and the predictable representation on the initially
  enlarged filtration: for `d ≥ 1` and `T > 0`, every real martingale of `enlJoint 𝒢₀ D h𝒢₀` with
  `M_t ∈ L²` for every `t` has a representing pair `(Z, U)` on `[0, T]` (`RepresentsMart`), and any
  two representing pairs have differences of zero energy (`Z = Z'` `dt ⊗ dP`-a.e., `U = U'`
  `dt ⊗ dP ⊗ ν`-a.e.). The second clause is the uniqueness part of the representation property
  that §2.1 invokes.
  <!-- def-review: Dissertation.PaperSpec.A.sec2_separable ed839d34f480cba1673cfd9d331f5aa6 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.A.sec2_separable--claude-auditor--2026-10-19T03_55_31Z.md`).
  <!-- def-review: Dissertation.PaperSpec.A.sec2_separable ed839d34f480cba1673cfd9d331f5aa6 by=claude-auditor -->
  <!-- def-review: Dissertation.PaperSpec.A.sec2_prp ed839d34f480cba1577f0ed2476fcdb5 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.A.sec2_prp--claude-auditor--2026-10-19T03_55_25Z.md`).
  <!-- def-review: Dissertation.PaperSpec.A.sec2_prp ed839d34f480cba1577f0ed2476fcdb5 by=claude-auditor -->
* `PaperSpec.A.rem_beta1_dich`: the `β₁` dichotomy of Remark 2.10 for `ν ≠ 0`.
  <!-- def-review: Dissertation.PaperSpec.A.rem_beta1_dich ed839d34f480cba1312ac03d25ff8ea1 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.A.rem_beta1_dich--claude-auditor--2026-10-19T04_00_03Z.md`).
  <!-- def-review: Dissertation.PaperSpec.A.rem_beta1_dich ed839d34f480cba1312ac03d25ff8ea1 by=claude-auditor -->

Verdict: faithful (the propositions themselves are reviewed in `A.md`).

## Paper B: the sine-terminal benchmark, the linear generator, the inventory model without its adjoint term, and the state space of the continuation

* `Aposteriori.sineCoeffs ν β₂ a ε k σ₀ h₀`: the sine-terminal benchmark of §8.1.3 on
  `n = m = d = 1`: `b = 0`, `σ = σ₀`, `h = h₀`, `f(θ) = β₂ x`, `g(x, ρ) = a x + ε sin(k x)`, none
  depending on the law. This is the printed system (body.tex:1323–1326):
  `X_{i+1} = X_i + σ₀ΔW_i + h₀ΔÑ_i`, `f(x) = β₂x`, `g(x) = ax + ε sin(kx)`.
  <!-- def-review: Dissertation.Aposteriori.sineCoeffs 8991deebfeee3cd9f377e91c290346c6 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.sineCoeffs--claude-auditor--2026-10-19T03_54_08Z.md`).
  <!-- def-review: Dissertation.Aposteriori.sineCoeffs 8991deebfeee3cd9f377e91c290346c6 by=claude-auditor -->
* `Aposteriori.linearGenerator G β₁ β₂`: the linear monotone generator of Appendix A.3,
  `(−β₁GᵀY, −β₁GᵀZ, −β₁GᵀU, β₂GX, GX)` (appendices.tex:389–390), which is also the replacement
  of Remark 3.2 (body.tex:381–385); `Gᵀ` acts on each channel as the adjoint of the coupling
  operator `GX G`, `GZ G`, `GU G ν`, and no coefficient depends on time or the law.
  <!-- def-review: Dissertation.Aposteriori.linearGenerator 9daf5dca11c81fd639554be50feb9cdd by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.linearGenerator--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: Dissertation.Aposteriori.linearGenerator 9daf5dca11c81fd639554be50feb9cdd by=claude-auditor -->
* `Aposteriori.inventoryCoeffsNoAdjoint ν κ ā R Q Q̄ Q_T Q̄_T σ₀ h₀`: the coefficients of
  `inventoryCoeffs` (reviewed with §8.2.4) with the driver `f = −κy + Q(x − m_X) + Q̄ m_X`, that
  is, without the mean-field adjoint term `−ā m_Y`; the variant appendices.tex:1102–1104 refers to
  ("without it").
  <!-- def-review: Dissertation.Aposteriori.inventoryCoeffsNoAdjoint 42bc3ff7f4019d8ef9ce04674192f9ba by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.inventoryCoeffsNoAdjoint--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: Dissertation.Aposteriori.inventoryCoeffsNoAdjoint 42bc3ff7f4019d8ef9ce04674192f9ba by=claude-auditor -->
* `CoupledFBSDEJ.HVecStateSpace D n m`: the states of the continuation of Appendix A.3: the
  forward and backward values at every node in `L²(ℱₖ)` (sup over the nodes of the `L²` product
  over the coordinates) and the integrands at every step scaled by `√τ` in `L²(ℱᵢ; H)` (`L²`
  product over the steps and the coordinates), the three channels combined in `L²`. It is the
  `(X, Y, Z, U)` part of `𝒮_π`, without the martingale channel `M`, and its squared norm
  `maxₖ E|Xₖ|² + maxₖ E|Yₖ|² + ∑ᵢ τ ∑_c E‖Z_{c,i}‖²` is equal, not merely equivalent, to the
  printed `‖·‖²_{𝒮_π}` (appendices.tex:382–386) without its `M` term, `∑_c E‖Z_{c,i}‖²` being
  `E|Zᵢ|²_F + E‖Uᵢ‖²_{L²(ν)}` at the Lévy drivers.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecStateSpace 7025fc31ad2922673348343ae9b55eb8 by=claude-author -->

Verdict: faithful.

## Paper B: the state marginal of §2.3 and the dissipation floor of Remark D.2 (`Dissertation/Aposteriori/StateLaw.lean`, `Dissertation/Aposteriori/Spec/RemD4Printed.lean`)

* `Aposteriori.projXH`: the projection `θ = (x, y, z, u) ↦ x` of the tuple space onto its forward
  channel, as a continuous linear map.
  <!-- def-review: Dissertation.Aposteriori.projXH a15808d461573d5cb1ed527d4b2ae091 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.projXH--claude-auditor--2026-10-19T04_00_01Z.md`).
  <!-- def-review: Dissertation.Aposteriori.projXH a15808d461573d5cb1ed527d4b2ae091 by=claude-auditor -->
* `Aposteriori.margX μ`: the image law `μ ∘ projXH⁻¹` of a law of finite second moment on the
  tuple space, as a law of finite second moment on `ℝⁿ`; the `X`-marginal `Law(X_s)` of the
  state-law case (body.tex:189–191).
  <!-- def-review: Dissertation.Aposteriori.margX eb0fb9e5f61442f7f576cd59122bb681 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.margX--claude-auditor--2026-10-19T04_00_01Z.md`).
  <!-- def-review: Dissertation.Aposteriori.margX eb0fb9e5f61442f7f576cd59122bb681 by=claude-auditor -->
* `Aposteriori.Spec.lambdaMin2 p q r = ((p + r) − √((p − r)² + 4q²))/2`: the smaller eigenvalue of
  the symmetric matrix `[[p, q], [q, r]]` (the smaller root of `μ² − (p + r)μ + pr − q²`).
  <!-- def-review: Dissertation.Aposteriori.Spec.lambdaMin2 b36ac5132ab71a9c5696e031cd885c28 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.Spec.lambdaMin2--claude-auditor--2026-10-19T03_43_20Z.md`).
  <!-- def-review: Dissertation.Aposteriori.Spec.lambdaMin2 b36ac5132ab71a9c5696e031cd885c28 by=claude-auditor -->
* `Aposteriori.Spec.benchLambdaMin G ā c̄ β₁ β₂ = lambdaMin2 (β₂ + c̄) (−ā√c_G/2) β₁` with
  `c_G = s_min(G)⁻²`: the least eigenvalue of the dissipation matrix
  `[[β₂ + c̄, −ā√c_G/2], [−ā√c_G/2, β₁]]` of Remark D.2 (appendices.tex:1120–1123).
  <!-- def-review: Dissertation.Aposteriori.Spec.benchLambdaMin 5b98393aa2daa99b92c34e96734b8f7d by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.Spec.benchLambdaMin--claude-auditor--2026-10-19T03_43_15Z.md`).
  <!-- def-review: Dissertation.Aposteriori.Spec.benchLambdaMin 5b98393aa2daa99b92c34e96734b8f7d by=claude-auditor -->

## Paper B: the cell average of Definition 6.2 and the counterexample of Remark 3.2 (`Dissertation/Aposteriori/CellAverage.lean`, `Dissertation/Aposteriori/Spec/Rem32YAbsY.lean`)

* `Aposteriori.cellAvg ℱ P V a b = (b − a)⁻¹ • E[∫_{[a, b]} V_s ds | ℱ_a]`: the conditional
  time-average of the process `V` over the cell `[a, b]`, the `Z̃ᵢ, Ũᵢ` of Definition 6.2
  (body.tex:844–847) at `a = tᵢ`, `b = tᵢ₊₁`, `τ = b − a`.
  <!-- def-review: Dissertation.Aposteriori.cellAvg c7d6411829cd852b128e503c0c1a608b by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.cellAvg--claude-auditor--2026-10-19T03_51_26Z.md`).
  <!-- def-review: Dissertation.Aposteriori.cellAvg c7d6411829cd852b128e503c0c1a608b by=claude-auditor -->
* `Aposteriori.Spec.yAbsYPerturbAt T`: the coefficient perturbation with drift
  `1_{t = T/2} y|y|` and all other components zero, on `n = m = 1`.
  <!-- def-review: Dissertation.Aposteriori.Spec.yAbsYPerturbAt 6ff6baf030b0e2576d687253ad7591de by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.Spec.yAbsYPerturbAt--claude-auditor--2026-10-19T03_52_30Z.md`).
  <!-- def-review: Dissertation.Aposteriori.Spec.yAbsYPerturbAt 6ff6baf030b0e2576d687253ad7591de by=claude-auditor -->
* `Aposteriori.Spec.benchYAbsYCoeffs T ā c̄ Ḡ β₁ β₂ σ₀ h₀`: the linear benchmark at `G = 1` with
  that perturbation added (`Coeffs.perturb`): the drift is `b(t, θ, μ) + 1_{t = T/2} y|y|`, the
  replacement of Remark 3.2 (body.tex:398–399).
  <!-- def-review: Dissertation.Aposteriori.Spec.benchYAbsYCoeffs 0fff5f12999146c31e2ec318c1d9d7d5 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.Spec.benchYAbsYCoeffs--claude-auditor--2026-10-19T03_52_26Z.md`).
  <!-- def-review: Dissertation.Aposteriori.Spec.benchYAbsYCoeffs 0fff5f12999146c31e2ec318c1d9d7d5 by=claude-auditor -->

## Paper B: admissible increments and the decomposition of Lemma 3.4 (`Dissertation/Aposteriori/Def33.lean`, `Dissertation/Aposteriori/Lemma34.lean`)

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
  <!-- def-review: Dissertation.Aposteriori.IsAdmissibleIncr 58d7444b5c5e20bf0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.IsAdmissibleIncr--claude-auditor--2026-10-19T03_51_02Z.md`).
  <!-- def-review: Dissertation.Aposteriori.IsAdmissibleIncr 58d7444b5c5e20bf0000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.IsAdmissibleIncr.mk 450f89e1adcdcd3e0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.IsAdmissibleIncr.mk--claude-auditor--2026-10-19T03_51_02Z.md`).
  <!-- def-review: Dissertation.Aposteriori.IsAdmissibleIncr.mk 450f89e1adcdcd3e0000000000000000 by=claude-auditor -->
* `Aposteriori.IsKWDecomp D h𝒢₀ hind₀ hτ i R Z U ΔM`, with constructor: `Z ∈ L²(ℱ_{tᵢ}; ℝᵈ)`,
  `U ∈ L²(ℱ_{tᵢ}; L²(ν))`, `ΔM ∈ L²(ℱ_{t_{i+1}})` admissible, and
  `R = ∑ⱼ Zⱼ ΔWᵢʲ + ∫ U ΔÑᵢ + ΔM` almost surely: the decomposition of Lemma 3.4
  (body.tex:466–473) for one coordinate.
  <!-- def-review: Dissertation.Aposteriori.IsKWDecomp 86241fb8a107ba010000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.IsKWDecomp--claude-auditor--2026-10-19T03_51_02Z.md`).
  <!-- def-review: Dissertation.Aposteriori.IsKWDecomp 86241fb8a107ba010000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.IsKWDecomp.mk 4002070fd92ee0ec0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.IsKWDecomp.mk--claude-auditor--2026-10-19T03_51_02Z.md`).
  <!-- def-review: Dissertation.Aposteriori.IsKWDecomp.mk 4002070fd92ee0ec0000000000000000 by=claude-auditor -->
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

## Paper B: the coefficient time modulus of Assumption 6.4 (`Dissertation/Aposteriori/TimeModulus.lean`, `Dissertation/Aposteriori/TimeModulusExamples.lean`)

* `Aposteriori.growthWeight θ μ = 1 + |θ|_H + W₂(μ, δ₀)`: the growth weight of the time modulus,
  with `|θ|_H` the Hilbert norm of the tuple space.
  <!-- def-review: Dissertation.Aposteriori.growthWeight ba397ed98e65a7f209df1eea5ff50114 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.growthWeight--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: Dissertation.Aposteriori.growthWeight ba397ed98e65a7f209df1eea5ff50114 by=claude-auditor -->
* `Aposteriori.coeffModulus T ψ τ`: the supremum over `s, t ∈ [0, T]` with `|t − s| ≤ τ`, `θ` and
  `μ` of `‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ / growthWeight θ μ`, in `[0, ∞]`.
  <!-- def-review: Dissertation.Aposteriori.coeffModulus 141261a10d988426e04273f989075f65 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.coeffModulus--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: Dissertation.Aposteriori.coeffModulus 141261a10d988426e04273f989075f65 by=claude-auditor -->
* `Aposteriori.timeModulus T C τ`: the maximum of `coeffModulus` over `b, σ, h, f`, each in its own
  norm: the time modulus `ω(τ)` of the coefficients, with the times restricted to `[0, T]`.
  <!-- def-review: Dissertation.Aposteriori.timeModulus 7819bfa4081758861c27964a128ec4a3 by=claude-author source=B:ass:reg@cba300fb2967f973827f1d4faa8eb123ee81c40dbd8c3c9c28c1f976d78ede3f -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.timeModulus--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: Dissertation.Aposteriori.timeModulus 7819bfa4081758861c27964a128ec4a3 by=claude-auditor source=B:ass:reg@cba300fb2967f973827f1d4faa8eb123ee81c40dbd8c3c9c28c1f976d78ede3f -->
* `Aposteriori.CoeffTimeRegular T C`: `ω(τ) → 0` as `τ → 0⁺`; Assumption 6.4.
  <!-- def-review: Dissertation.Aposteriori.CoeffTimeRegular 145d861072a31e226301c0b656fd1b6c by=claude-author source=B:ass:reg@cba300fb2967f973827f1d4faa8eb123ee81c40dbd8c3c9c28c1f976d78ede3f -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.CoeffTimeRegular--claude-auditor--2026-10-19T03_44_57Z.md`).
  <!-- def-review: Dissertation.Aposteriori.CoeffTimeRegular 145d861072a31e226301c0b656fd1b6c by=claude-auditor source=B:ass:reg@cba300fb2967f973827f1d4faa8eb123ee81c40dbd8c3c9c28c1f976d78ede3f -->
* `Aposteriori.TimeIndependent T C`: `ψ(t, θ, μ) = ψ(s, θ, μ)` for `s, t ∈ [0, T]` and
  `ψ ∈ {b, σ, h, f}`; "time-independent" of Remark 6.5.
  <!-- def-review: Dissertation.Aposteriori.TimeIndependent 51b1adb7b9fcc201030863ee1c63f7b8 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TimeIndependent--claude-auditor--2026-10-19T03_55_05Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TimeIndependent 51b1adb7b9fcc201030863ee1c63f7b8 by=claude-auditor -->
* `Aposteriori.GrowthHolder T a K ψ`: `‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ ≤ K |t − s|^a growthWeight θ μ`
  for `s, t ∈ [0, T]` and all `θ, μ`; growth-weighted `a`-Hölder continuity of Remark 6.5
  (body.tex:891–894).
  <!-- def-review: Dissertation.Aposteriori.GrowthHolder df11fa976f9f70a74c66361282e0bdd0 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.GrowthHolder--claude-auditor--2026-10-19T03_54_58Z.md`).
  <!-- def-review: Dissertation.Aposteriori.GrowthHolder df11fa976f9f70a74c66361282e0bdd0 by=claude-auditor -->

## Paper B: Assumption C.1 and the law discrepancy of Appendix C (`Dissertation/Aposteriori/OffDiagonalLaw.lean`, `Dissertation/Aposteriori/Spec/AssumptionC1.lean`, `Dissertation/Aposteriori/HVecPlugIn.lean`, `Dissertation/Aposteriori/HVecPlugInBridge.lean`)

* `Aposteriori.OffDiagonalLawLipschitz C T L_μ`, with constructor `.mk`: for `t ∈ [0, T]`, `θ ∈ H`
  and `μ, ϱ ∈ P₂(H)`, `‖ψ(t, θ, μ) − ψ(t, θ, ϱ)‖ ≤ L_μ W₂(μ, ϱ)` for `ψ ∈ {b, σ, h, f}`, each in
  the norm of its value space (`|·|`, the Frobenius norm, `‖·‖_{L²(ν)}`, `|·|`, the coefficient
  norms of Assumption 2.3), with `W₂` the Hilbert-norm Wasserstein distance on `P₂(H)`; the
  interior display of Assumption C.1 (appendices.tex:852–861).
  <!-- def-review: Dissertation.Aposteriori.OffDiagonalLawLipschitz de323346481dcf790000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.OffDiagonalLawLipschitz--claude-auditor--2026-10-19T03_44_57Z.md`).
  <!-- def-review: Dissertation.Aposteriori.OffDiagonalLawLipschitz de323346481dcf790000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.OffDiagonalLawLipschitz.mk a075da44c2786df80000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.OffDiagonalLawLipschitz.mk--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: Dissertation.Aposteriori.OffDiagonalLawLipschitz.mk a075da44c2786df80000000000000000 by=claude-auditor -->
* `Aposteriori.TerminalOffDiagonalLawLipschitz g L_μ`: `|g(x, ρ) − g(x, ρ')| ≤ L_μ W₂(ρ, ρ')` for
  `x ∈ ℝⁿ` and `ρ, ρ' ∈ P₂(ℝⁿ)`, with the Euclidean `W₂`; "the analogous bound for `g`" of
  Assumption C.1.
  <!-- def-review: Dissertation.Aposteriori.TerminalOffDiagonalLawLipschitz cc4be685107ba55d063e60938217d341 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.TerminalOffDiagonalLawLipschitz--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: Dissertation.Aposteriori.TerminalOffDiagonalLawLipschitz cc4be685107ba55d063e60938217d341 by=claude-auditor -->
* `Aposteriori.Spec.AssumptionC1 T L_μ C`, with constructor `.mk`: the conjunction of the two
  bounds above with one constant `L_μ`; Assumption C.1. The manuscript's "`L_μ < ∞`" is the
  existence of such a real.
  <!-- def-review: Dissertation.Aposteriori.Spec.AssumptionC1 1dc532439d866d860000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.Spec.AssumptionC1--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: Dissertation.Aposteriori.Spec.AssumptionC1 1dc532439d866d860000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.Spec.AssumptionC1.mk bdfdc1882a9688900000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.Spec.AssumptionC1.mk--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: Dissertation.Aposteriori.Spec.AssumptionC1.mk bdfdc1882a9688900000000000000000 by=claude-auditor -->
* `CoupledFBSDEJ.HVecTuple.lawFlow Θ i = Law(Θᵢ) ∈ P₂(H)`, `i < N`, the law of the node state
  `(Xᵢ, Yᵢ, Zᵢ, Uᵢ)`: the interior-tuple law `μᵢ` of Proposition C.2, defined only for `i < N`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.lawFlow 21ecf2b3a608dd1ee7cd3db534d6e8f1 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.lawFlow--claude-auditor--2026-10-19T03_45_28Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.lawFlow 21ecf2b3a608dd1ee7cd3db534d6e8f1 by=claude-auditor -->
* `CoupledFBSDEJ.HVecTuple.lawTerm Θ = Law(X_N) ∈ P₂(ℝⁿ)`: the terminal law argument of `g`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.lawTerm a28eb204bd77a8e02ea0dd8eb7eb1951 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.lawTerm--claude-auditor--2026-10-19T03_45_33Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.lawTerm a28eb204bd77a8e02ea0dd8eb7eb1951 by=claude-auditor -->
* `CoupledFBSDEJ.HVecCand.lawGap Θ ϱ ρ = max(maxᵢ<N W₂(μᵢ, ϱᵢ), W₂(Law X_N, ρ))` for `N ≥ 1`: the
  law discrepancy `𝒲(ϱ)` of Proposition C.2 (appendices.tex:874–877), with `ρ` the terminal law
  `ϱ_N` of the flow.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.lawGap 1dc03f1d21ee89524b3f4d4a380ab1b2 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecCand.lawGap--claude-auditor--2026-10-19T03_44_49Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.lawGap 1dc03f1d21ee89524b3f4d4a380ab1b2 by=claude-auditor -->

Verdict: faithful.

## Paper B: the Lipschitz constants of the inventory benchmark (`Dissertation/Aposteriori/BenchmarkInventoryLip.lean`)

* `Aposteriori.inventoryLip κ ā R Q Q̄ = |κ| + |R|⁻¹ + |Q| + 2|ā| + |Q̄ − Q|`: the interior
  Lipschitz constant supplied for the inventory benchmark of Appendix D.2; the manuscript prints no
  `L` for this benchmark. The differences are `δb = −κ δx − R⁻¹ δy − ā δm_X` and
  `δf = −κ δy + Q δx − ā δm_Y + (Q̄ − Q) δm_X`, `σ` and `h` being constant, with
  `|δm_X|, |δm_Y| ≤ W₂(μ, μ')`; their sum is at most `(|κ| + |Q|)|δx| + (|κ| + |R|⁻¹)|δy|
  + (2|ā| + |Q̄ − Q|) W₂(μ, μ')`, and each bracket is at most the constant. So the constant counts
  `κ` once although it enters both `b` and `f`, and it is not the sum of the moduli of the
  coefficients. `|R|⁻¹ = |R⁻¹|`, with Lean's `0⁻¹ = 0` at `R = 0` matching `R⁻¹ y = 0` there; the
  paper has `R > 0`.
  <!-- def-review: Dissertation.Aposteriori.inventoryLip c579c5bd5ca0bcd297cc2d72bcfdac1c by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.inventoryLip--claude-auditor--2026-10-19T03_44_58Z.md`).
  <!-- def-review: Dissertation.Aposteriori.inventoryLip c579c5bd5ca0bcd297cc2d72bcfdac1c by=claude-auditor -->
* `Aposteriori.inventoryLipT Q_T Q̄_T = |Q_T| + |Q̄_T − Q_T|`: the terminal Lipschitz constant of
  `g(x, ρ) = Q_T (x − m_ρ) + Q̄_T m_ρ`.
  <!-- def-review: Dissertation.Aposteriori.inventoryLipT 879ebe19d78cd27cc9af9099b5c898ea by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.inventoryLipT--claude-auditor--2026-10-19T03_44_59Z.md`).
  <!-- def-review: Dissertation.Aposteriori.inventoryLipT 879ebe19d78cd27cc9af9099b5c898ea by=claude-auditor -->

Verdict: faithful (constants the paper does not print, supplied and described exactly).

## Paper B: the solution class `𝒮` and the null-set representative of Remark 3.2 (`Dissertation/WellPosedness/System/PaperWeakSolution.lean`, `Dissertation/Aposteriori/Preamble.lean`, `Dissertation/PaperSpec/B/Setting.lean`, `Dissertation/Aposteriori/LinearGenerator.lean`, `Dissertation/Aposteriori/RedefineInvariant.lean`, `Dissertation/Aposteriori/Channels.lean`)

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
  <!-- def-review: Dissertation.WellPosedness.System.PaperAdmissible 6be52fa0d3961fab0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperAdmissible--claude-auditor--2026-10-19T03_52_29Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.PaperAdmissible 6be52fa0d3961fab0000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.WellPosedness.System.PaperAdmissible.mk 651f236b543d436f0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperAdmissible.mk--claude-auditor--2026-10-19T03_52_30Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.PaperAdmissible.mk 651f236b543d436f0000000000000000 by=claude-auditor -->
* `WellPosedness.System.PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ`, with constructor `.mk`:
  the tuple lies in `ℍ²_weak` (`PaperWeakTuple`: `X, Y` adapted with right-continuous paths and
  a.s. left limits and finite energy, `Z, U` predictable with finite energy and vanishing off
  `[0, T]`), meets `PaperAdmissible`, and both identities of the MV-FBSDEJ,
  `X_t = ξ₀ + ∫₀ᵗ b ds + ∫₀ᵗ σ dW + ∫₀ᵗ∫ h Ñ` and `Y_t = g(X_T, Law X_T) + ∫ₜᵀ f ds − ∫ₜᵀ Z dW −
  ∫ₜᵀ∫ U Ñ`, hold for every `t ∈ [0, T]` on one set of full measure, with a càdlàg version of the
  Brownian integral. The jump integral uses `h` at `Θ⁻_s` and `μ⁻_s` through `γ`.
  <!-- def-review: Dissertation.WellPosedness.System.PaperWeakSolution 0dd47e8a79576bf20000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperWeakSolution--claude-auditor--2026-10-19T03_52_30Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.PaperWeakSolution 0dd47e8a79576bf20000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.WellPosedness.System.PaperWeakSolution.mk 1c740e9558ab0f0b0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.PaperWeakSolution.mk--claude-auditor--2026-10-19T03_52_30Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.PaperWeakSolution.mk 1c740e9558ab0f0b0000000000000000 by=claude-auditor -->
* `Aposteriori.stateVec X t ω = (X_{i,t}(ω))ᵢ ∈ ℝⁿ`: the state vector of coordinate processes.
  <!-- def-review: Dissertation.Aposteriori.stateVec 0efd54d2363a02ffc93a28a56346c14c by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.stateVec--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: Dissertation.Aposteriori.stateVec 0efd54d2363a02ffc93a28a56346c14c by=claude-auditor -->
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
  <!-- def-review: Dissertation.Aposteriori.SolutionS 0dd47e8a79576bf20000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.SolutionS--claude-auditor--2026-10-19T03_51_26Z.md`).
  <!-- def-review: Dissertation.Aposteriori.SolutionS 0dd47e8a79576bf20000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.SolutionS.mk 9b9e5993bebb8d880000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.SolutionS.mk--claude-auditor--2026-10-19T03_51_26Z.md`).
  <!-- def-review: Dissertation.Aposteriori.SolutionS.mk 9b9e5993bebb8d880000000000000000 by=claude-auditor -->
* `Aposteriori.SolutionSEnl D h𝒢₀ hind₀`: `SolutionS` over `enlJoint 𝒢₀ D h𝒢₀`, the usual
  augmentation of the filtration of `W, N` enlarged at time `0` by an independent `𝒢₀`: the
  standing basis of body.tex:131–143, with the conditions of `SolutionS` beyond `𝒮` as there.
  <!-- def-review: Dissertation.Aposteriori.SolutionSEnl a03b8b3d0b5b5f35d41f043d8fe7b0de by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.SolutionSEnl--claude-auditor--2026-10-19T03_51_26Z.md`).
  <!-- def-review: Dissertation.Aposteriori.SolutionSEnl a03b8b3d0b5b5f35d41f043d8fe7b0de by=claude-auditor -->
* `PaperSpec.B.ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U`: some representative `γ` makes the
  tuple a `SolutionSEnl` with initial datum `ξ₀`: a square-integrable solution of the MV-FBSDEJ
  on the standing basis. The existential absorbs the representative; the conditions of
  `PaperAdmissible` beyond `𝒮` hold for some `γ` along every tuple of `𝒮` under the joint Borel
  measurability of §2.3 and Assumptions 2.2–2.3, which the statements using it assume, so there it
  is the paper's notion.
  <!-- def-review: Dissertation.PaperSpec.B.ContinuousSolution bf42c97d226817aebf8e6f20218bbd92 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.ContinuousSolution--claude-auditor--2026-10-19T03_51_56Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.ContinuousSolution bf42c97d226817aebf8e6f20218bbd92 by=claude-auditor -->
* `PaperSpec.B.DiscreteSolution D h𝒢₀ hind₀ T N hτ C ξ₀ Θ`: on the `N`-step grid drivers of `D`
  over the enlarged basis (`levyL2GridDriversEnl`, step `T/N`, `hτ : 0 < T / N`), `Θ` satisfies
  the Euler relations (`HVecTuple.IsScheme`), its coefficient values are those of `C` at
  `(tᵢ, Θᵢ, Law Θᵢ)`, `tᵢ = iT/N`, with the terminal value `g(X_N, Law X_N)`
  (`HVecTuple.Follows C T`), and `X₀ = ξ₀` almost surely, coordinatewise: an exact discrete
  solution of the forward and backward Euler steps with the initial condition `X₀ = ξ₀`, which
  `IsScheme` and `Follows` do not fix. Its martingale channel is admissible in the sense of
  Definition 3.3: the backward coordinates carry `M₀ = 0`, `E[ΔMᵢ | ℱᵢ] = 0` and the orthogonality
  to every `Iᵢ U`, which over these drivers is that admissibility (`isAdmissible_of_hGridTuple`).
  <!-- def-review: Dissertation.PaperSpec.B.DiscreteSolution 552e6c9181ab42c62736606217f0b2ee by=claude-author source=B:eq:dbwd@521e95e9ba9ec341d3fb81e36c13554140892641bf96d079c9405c6c20bd7995 source=B:eq:dfwd@521e95e9ba9ec341d3fb81e36c13554140892641bf96d079c9405c6c20bd7995 -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.DiscreteSolution--claude-auditor--2026-10-19T04_01_53Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.DiscreteSolution 552e6c9181ab42c62736606217f0b2ee by=claude-auditor source=B:eq:dbwd@521e95e9ba9ec341d3fb81e36c13554140892641bf96d079c9405c6c20bd7995 source=B:eq:dfwd@521e95e9ba9ec341d3fb81e36c13554140892641bf96d079c9405c6c20bd7995 -->
* `PaperSpec.B.inventoryCost P T R Q Q̄ Q_T Q̄_T X u`: the objective of §8.2.4,
  `∫₀ᵀ 𝔼[Q (Xₜ − mₜ)² + Q̄ mₜ² + R uₜ²] dt + 𝔼[Q_T (X_T − m_T)² + Q̄_T m_T²]`, `mₜ = 𝔼 Xₜ`, with
  Bochner integrals: the printed `J(u)` (body.tex:1676–1677), the expectation and the time
  integral exchanged, which Fubini allows for the integrable integrands the propositions use.
  <!-- def-review: Dissertation.PaperSpec.B.inventoryCost 62ee1de0a01634fd2f6452798f12a9f2 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.inventoryCost--claude-auditor--2026-10-19T04_00_00Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.inventoryCost 62ee1de0a01634fd2f6452798f12a9f2 by=claude-auditor -->
* `Aposteriori.redefineOn C S G β₁ β₂`: the interior coefficients of the linear generator
  `(−β₁Gᵀy, −β₁Gᵀz, −β₁Gᵀu, β₂Gx)` at `t ∈ S` and those of `C` at `t ∉ S`, with the terminal
  function of `C`: the nodewise representative of Remark 3.2 (body.tex:381–386).
  <!-- def-review: Dissertation.Aposteriori.redefineOn e2dbd161d99045460dd7057ddb2c1581 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.redefineOn--claude-auditor--2026-10-19T03_52_35Z.md`).
  <!-- def-review: Dissertation.Aposteriori.redefineOn e2dbd161d99045460dd7057ddb2c1581 by=claude-auditor -->
* `Aposteriori.AgreeOff S C C'`, with constructor `.mk`: `b, σ, h, f` of `C` and `C'` agree at
  every `t ∉ S`, tuple and law, and the terminal functions agree.
  <!-- def-review: Dissertation.Aposteriori.AgreeOff 61bc3a3e2f46c5460000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.AgreeOff--claude-auditor--2026-10-19T03_52_13Z.md`).
  <!-- def-review: Dissertation.Aposteriori.AgreeOff 61bc3a3e2f46c5460000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.AgreeOff.mk 7e2cdc35fa0061e60000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.AgreeOff.mk--claude-auditor--2026-10-19T03_52_19Z.md`).
  <!-- def-review: Dissertation.Aposteriori.AgreeOff.mk 7e2cdc35fa0061e60000000000000000 by=claude-auditor -->

Verdict: faithful with representation choices (the conditions of `PaperAdmissible` beyond `𝒮`,
implied under the standing assumptions).

## Paper B: the path-regularity modulus of Definition 6.2 (`Dissertation/Aposteriori/Reg.lean`, `Dissertation/Aposteriori/Sampling.lean`, `Dissertation/Aposteriori/Channels.lean`)

* `Aposteriori.zMat Z ω s = (Z_{k,s}(ω)_j)_{k,j} ∈ ℝ^{m×d}`, with the Frobenius norm.
  <!-- def-review: Dissertation.Aposteriori.zMat 99d0b85bedb5d9539874e43f091a6c78 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.zMat--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: Dissertation.Aposteriori.zMat 99d0b85bedb5d9539874e43f091a6c78 by=claude-auditor -->
* `Aposteriori.uFib ν U ω s ∈ L²(ν; ℝᵐ)`: the class of `e ↦ (U_{k,s}(ω, e))_k`, and `0` when it is
  not square integrable (which, for `U ∈ H²_N`, happens only on a `dt ⊗ dP`-null set).
  <!-- def-review: Dissertation.Aposteriori.uFib 88ff24e87dd13b324af68ade3b8f74e0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.uFib--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: Dissertation.Aposteriori.uFib 88ff24e87dd13b324af68ade3b8f74e0 by=claude-auditor -->
* `Aposteriori.zCell ℱ P T N Z i = Ž_i = τ⁻¹ E[∫_{t_i}^{t_{i+1}} Z_s ds | ℱ_{t_i}]` and
  `Aposteriori.uCell ℱ P ν T N U i = Ǔ_i`, the same for `U` in `L²(ν; ℝᵐ)`: the conditional cell
  averages of Definition 6.2 (body.tex:840–848) on the uniform grid `t_i = iT/N`.
  <!-- def-review: Dissertation.Aposteriori.zCell 0810fd30db6c30df668631cb3aa8854d by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.zCell--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: Dissertation.Aposteriori.zCell 0810fd30db6c30df668631cb3aa8854d by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.uCell fd1e9993689f0a66a37f793ae5c57a97 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.uCell--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: Dissertation.Aposteriori.uCell fd1e9993689f0a66a37f793ae5c57a97 by=claude-auditor -->
* `Aposteriori.regState P T N X Y = max_{i<N} sup_{t ∈ [t_i, t_{i+1}]} (E|X_t − X_{t_i}|² +
  E|Y_t − Y_{t_i}|²)` and `Aposteriori.regIntegrand ℱ P ν T N Z U = ∑_{i<N} E ∫_{t_i}^{t_{i+1}}
  (|Z_s − Ž_i|²_F + ‖U_s − Ǔ_i‖²_{L²(ν)}) ds`, in `[0, ∞]`: the state and integrand parts of
  the path-regularity modulus.
  <!-- def-review: Dissertation.Aposteriori.regState 9b90b4f0f77c14f0e7022d71f79af02c by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.regState--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: Dissertation.Aposteriori.regState 9b90b4f0f77c14f0e7022d71f79af02c by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.regIntegrand d14fe1f2041dbce801f4bf1dc694a600 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.regIntegrand--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: Dissertation.Aposteriori.regIntegrand d14fe1f2041dbce801f4bf1dc694a600 by=claude-auditor -->
* `Aposteriori.reg ℱ P ν T N X Y Z U = regState + regIntegrand`: the path-regularity modulus
  `Reg(τ)` at `τ = T/N`.
  <!-- def-review: Dissertation.Aposteriori.reg 0a10238a60cdd9b0824f8c5dd99bfe5b by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.reg--claude-auditor--2026-10-19T03_51_39Z.md`).
  <!-- def-review: Dissertation.Aposteriori.reg 0a10238a60cdd9b0824f8c5dd99bfe5b by=claude-auditor -->

## Paper B: the continuous error, the discretisation error and the moment constant of §6 (`Dissertation/Aposteriori/ContError.lean`, `Dissertation/Aposteriori/Prop66.lean`, `Dissertation/Aposteriori/FreezingDefect.lean`)

* `Aposteriori.contErr T X Y Z U Θ`: `maxᵢ sup_{t ∈ [tᵢ, tᵢ₊₁]} (E|X̂ᵢ − X_t|² + E|Ŷᵢ − Y_t|²) +
  E|X̂_N − X_T|² + E|Ŷ_N − Y_T|² + ∑ᵢ E ∫_{tᵢ}^{tᵢ₊₁} (|Ẑᵢ − Z_t|²_F + ‖Ûᵢ − U_t‖²_{L²(ν)}) dt +
  E|M̂_N|²` on the uniform grid, in `[0, ∞]`: the true continuous error `Dc` of Definition 6.1
  (body.tex:827–834); `E|M̂_N|²` sums over the coordinates of `M̂`.
  <!-- def-review: Dissertation.Aposteriori.contErr aa38f1b5e4c1f4f81ac7cf18f6830439 by=claude-author source=B:def:Dc@3b95bea030968e3b713f1d3dc7918b8a9ae43f2ea03b988bc69642a72f7d53e9 -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.contErr--claude-auditor--2026-10-19T03_51_26Z.md`).
  <!-- def-review: Dissertation.Aposteriori.contErr aa38f1b5e4c1f4f81ac7cf18f6830439 by=claude-auditor source=B:def:Dc@3b95bea030968e3b713f1d3dc7918b8a9ae43f2ea03b988bc69642a72f7d53e9 -->
* `Aposteriori.discErr ℱ T X Y Z U Θπ`: `max_{k ≤ N} (E|X_{t_k} − Xπ_k|² + E|Y_{t_k} − Yπ_k|²) +
  ∑ᵢ τ (E|Žᵢ − Zπᵢ|²_F + E‖Ǔᵢ − Uπᵢ‖²_{L²(ν)}) + E|Mπ_N|²`: the left side of Proposition 6.6
  (body.tex:915–919), with the maximum over all nodes `k ≤ N`.
  <!-- def-review: Dissertation.Aposteriori.discErr 8d349aa546e6b75a4a599385bd307709 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.discErr--claude-auditor--2026-10-19T04_01_12Z.md`).
  <!-- def-review: Dissertation.Aposteriori.discErr 8d349aa546e6b75a4a599385bd307709 by=claude-auditor -->
* `Aposteriori.freezeMoment P ν T X Y Z U = T (1 + 2(M_X + M_Y)) + 2(E_Z + E_U)` with
  `M_X = sup_{t ≤ T} E|X_t|²`, `M_Y` likewise, `E_Z = E ∫₀ᵀ |Z_s|²_F ds`, `E_U = E ∫₀ᵀ
  ‖U_s‖²_{L²(ν)} ds`: the solution's `L²`-moment bound on which the constants of Theorem 6.7
  depend (body.tex:940–941), finite for solutions in `𝒮`.
  <!-- def-review: Dissertation.Aposteriori.freezeMoment e057858956be3701e3e14384331b028f by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.freezeMoment--claude-auditor--2026-10-19T03_51_26Z.md`).
  <!-- def-review: Dissertation.Aposteriori.freezeMoment e057858956be3701e3e14384331b028f by=claude-auditor -->

## Paper B: the grid sampling, the freezing defects and the auxiliary tuple of Appendix B (`Dissertation/Aposteriori/SampledCand.lean`, `Dissertation/Aposteriori/FreezingDefect.lean`, `Dissertation/Aposteriori/DiscgapAux.lean`, `Dissertation/Aposteriori/NodeHyps.lean`, `Dissertation/WellPosedness/Assumptions.lean`)

* `WellPosedness.tupleNorm θ = |x| + |y| + |z|_F + ‖u‖_{L²(ν)}`: the sum of the four channel norms
  of Assumption 2.3.
  <!-- def-review: Dissertation.WellPosedness.tupleNorm 61098158c3f1a41eecf2cb42633d0737 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.tupleNorm--claude-auditor--2026-10-19T03_56_56Z.md`).
  <!-- def-review: Dissertation.WellPosedness.tupleNorm 61098158c3f1a41eecf2cb42633d0737 by=claude-auditor -->
* `Aposteriori.DiagonalLipschitzHAt ℱ P t L C`: for strongly `ℱ_t`-measurable square-integrable
  `Θ, Θ'` with laws `μ, μ'`, a.s. `|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ L(tupleNorm(Θ − Θ') +
  W₂(μ, μ'))` at time `t`: the interior bound of Assumption 2.3 at `t` over `𝒟_t`.
  <!-- def-review: Dissertation.Aposteriori.DiagonalLipschitzHAt 293bf8650a7ec95c02cc9f5383adb4d9 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.DiagonalLipschitzHAt--claude-auditor--2026-10-19T03_59_31Z.md`).
  <!-- def-review: Dissertation.Aposteriori.DiagonalLipschitzHAt 293bf8650a7ec95c02cc9f5383adb4d9 by=claude-auditor -->
* `Aposteriori.sampledTuple ℱ P ν T N X Y Z U i = Θ̌ᵢ = (X_{tᵢ}, Y_{tᵢ}, Žᵢ, Ǔᵢ)`: the grid sampling
  of Definition 6.2 at the node `i`.
  <!-- def-review: Dissertation.Aposteriori.sampledTuple 6d66f52e4c52526ebd5c6829ff529d23 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sampledTuple--claude-auditor--2026-10-19T04_00_26Z.md`).
  <!-- def-review: Dissertation.Aposteriori.sampledTuple 6d66f52e4c52526ebd5c6829ff529d23 by=claude-auditor -->
* `Aposteriori.sampledIntegrand ... c i`: the row `c` of `Žᵢ` and the coordinate `c` of `Ǔᵢ`, in
  `ℝᵈ ⊕₂ L²(ν)`.
  <!-- def-review: Dissertation.Aposteriori.sampledIntegrand 66699bd5f64469ac894fc1d3186076a0 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.sampledIntegrand--claude-auditor--2026-10-19T04_00_22Z.md`).
  <!-- def-review: Dissertation.Aposteriori.sampledIntegrand 66699bd5f64469ac894fc1d3186076a0 by=claude-auditor -->
* `Aposteriori.sampledCand h hτ`: the grid sampling `(X̌, Y̌, Ž, Ǔ, 0)` as a candidate on the grid
  drivers: `X̌ᵢ = X_{tᵢ}`, `Y̌ᵢ = Y_{tᵢ}`, the integrands `(Žᵢ, Ǔᵢ)` and zero martingale.
  <!-- def-review: Dissertation.Aposteriori.sampledCand 5588140eb883c637f61b9c11aaa86492 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.sampledCand--claude-auditor--2026-10-19T04_00_11Z.md`).
  <!-- def-review: Dissertation.Aposteriori.sampledCand 5588140eb883c637f61b9c11aaa86492 by=claude-auditor -->
* `Aposteriori.freezeSq ... i s ω = |δᵢb(s)|² + |δᵢσ(s)|²_F + |δᵢf(s)|² + ‖δᵢh(s, ·)‖²_{L²(ν)}`
  with `b, σ, f` at `(s, Θ_s, μ_s)`, `h` at `(s, Θ⁻_s, μ⁻_s)` and all four at `(tᵢ, Θ̌ᵢ, μ̌ᵢ)`,
  `μ̌ᵢ = Law(Θ̌ᵢ)`; and `Aposteriori.freezeSum = ∑_{i<N} ∫_{tᵢ}^{tᵢ₊₁} E[freezeSq] ds`: the
  defects and the left side of (B:eq:freezesum) (appendices.tex:784–793), in `[0, ∞]`. The tuple
  maps carry conventions: `uLift`'s `0` for a mark function outside `L²(ν)`, `leftLim`'s value
  `X_s` where a path has no left limit, and `lawP2`'s `δ₀` for a state outside `L²`. For a tuple of
  `𝒮` each is reached only on a `dt ⊗ dP`-null set of `(s, ω)` or at a `dt`-null set of times,
  which the integral of `freezeSum` does not see; the sampled tuple `Θ̌ᵢ` is square integrable.
  <!-- def-review: Dissertation.Aposteriori.freezeSq 147bbd9b3be0bee2d21912654dd37348 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.freezeSq--claude-auditor--2026-10-19T04_00_01Z.md`).
  <!-- def-review: Dissertation.Aposteriori.freezeSq 147bbd9b3be0bee2d21912654dd37348 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.freezeSum 8556418dace05b41d1a4942e51eda6c0 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.freezeSum--claude-auditor--2026-10-19T04_00_07Z.md`).
  <!-- def-review: Dissertation.Aposteriori.freezeSum 8556418dace05b41d1a4942e51eda6c0 by=claude-auditor -->
* `Aposteriori.auxFwdStep a j = b̌_{a,j} τ + Iⱼ(σ̌, ȟ)_{a,j}` and `Aposteriori.auxBwdStep c j =
  f̌_{c,j} τ − Iⱼ(Ž_{c·,j}, Ǔ_{c,j})`, the coefficients read at `tⱼ` along the grid sampling at its
  own laws; `Aposteriori.auxSampled`: `X̄ₖ = X̌₀ + ∑_{j<k} auxFwdStep`, `Ȳₖ = Y̌₀ − ∑_{j<k}
  auxBwdStep`, `Z̄ = Ž`, `Ū = Ǔ`, `M̄ = 0`: the auxiliary tuple of (B:eq:auxcont)
  (body.tex:996–1008). The increments are `HGridDrivers.incr`, `0` off the square-integrable
  `ℱⱼ`-measurable integrands; `auxSampled` is formed under the joint measurability and the square
  integrability of the coefficients along the grid sampling (`HVecTuple.EvalMemLp`), which put
  `(σ̌, ȟ)ⱼ` in that class, and `(Žⱼ, Ǔⱼ)` is in it, so the `0` is not reached there.
  <!-- def-review: Dissertation.Aposteriori.auxFwdStep e7437d1d426c2c5eb61cf89c1724ca47 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.auxFwdStep--claude-auditor--2026-10-19T03_59_47Z.md`).
  <!-- def-review: Dissertation.Aposteriori.auxFwdStep e7437d1d426c2c5eb61cf89c1724ca47 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.auxBwdStep ace8e4778aeb73488b5e525e281eb5ae by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.auxBwdStep--claude-auditor--2026-10-19T03_59_39Z.md`).
  <!-- def-review: Dissertation.Aposteriori.auxBwdStep ace8e4778aeb73488b5e525e281eb5ae by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.auxSampled dc55467140dc0e0d60e574d78b0f9c1f by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.auxSampled--claude-auditor--2026-10-19T23_45_11Z.md`).
  <!-- def-review: Dissertation.Aposteriori.auxSampled dc55467140dc0e0d60e574d78b0f9c1f by=claude-auditor -->

Verdict: faithful with representation choices (the conventions of `incr`, `uLift`, `leftLim` and
`lawP2`, not reached for the tuples of the statements).

## Paper B: the closed forms of the sine-terminal benchmark of §8.1.3 (`Dissertation/Aposteriori/BenchmarkSineValue.lean`, `Dissertation/Aposteriori/BenchmarkSineIntegrand.lean`, `Dissertation/Aposteriori/BenchmarkSineRemainder.lean`, `Dissertation/Aposteriori/BenchmarkSineCell.lean`, `Dissertation/Aposteriori/Def33.lean`, `Dissertation/CoupledFBSDEJ/SineTailConstants.lean`, `LevyStochCalc/Poisson/ProfileCharacter.lean`)

* `LevyStochCalc.Poisson.levyCharIntegrand u x = e^{iux} − 1 − iux`, and
  `CoupledFBSDEJ.sineLevyExponent ν h σ₀ u = −u²σ₀²/2 + ∫ (e^{iuh} − 1 − iuh) dν`: the
  Lévy–Khintchine exponent `ψ(u)` of `σ₀W + ∫ h Ñ`.
  <!-- def-review: LevyStochCalc.Poisson.levyCharIntegrand edbdcb89d293b0e94f883db36e7cce30 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/LevyStochCalc.Poisson.levyCharIntegrand--claude-auditor--2026-10-19T03_55_02Z.md`).
  <!-- def-review: LevyStochCalc.Poisson.levyCharIntegrand edbdcb89d293b0e94f883db36e7cce30 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.sineLevyExponent 9a52a1e327a70b179745b4d09781f2ea by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.sineLevyExponent--claude-auditor--2026-10-19T03_54_56Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.sineLevyExponent 9a52a1e327a70b179745b4d09781f2ea by=claude-auditor -->
* `Aposteriori.sineStepChar ν σ₀ h₀ τ u = exp(τ ψ(u))`: the one-step characteristic factor
  `φ = E[e^{iu(σ₀ΔW + h₀ΔÑ)}]` of body.tex:1340–1343 at `u = k`.
  <!-- def-review: Dissertation.Aposteriori.sineStepChar 2b3f0128ec3a6e49052ec14ce9cf646f by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineStepChar--claude-auditor--2026-10-19T03_54_40Z.md`).
  <!-- def-review: Dissertation.Aposteriori.sineStepChar 2b3f0128ec3a6e49052ec14ce9cf646f by=claude-auditor -->
* `Aposteriori.sineYbar ν β₂ a ε k σ₀ h₀ T X i = A_i X_i + ε Im(Ψ_i e^{ikX_i})`, `A_i = a +
  β₂(T − t_i)`, `Ψ_i = φ^{N−i}`: the printed exact value process (body.tex:1344–1347).
  <!-- def-review: Dissertation.Aposteriori.sineYbar f53d2f2de8c4d9836f2da4c5359883dd by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineYbar--claude-auditor--2026-10-19T03_54_44Z.md`).
  <!-- def-review: Dissertation.Aposteriori.sineYbar f53d2f2de8c4d9836f2da4c5359883dd by=claude-auditor -->
* `Aposteriori.sineRot ... X i = Ψ_i e^{ikX_i}`: the rotated character.
  <!-- def-review: Dissertation.Aposteriori.sineRot 7d2df9957c842bdbf47f55f5e742984c by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineRot--claude-auditor--2026-10-19T03_54_34Z.md`).
  <!-- def-review: Dissertation.Aposteriori.sineRot 7d2df9957c842bdbf47f55f5e742984c by=claude-auditor -->
* `Aposteriori.sineFwdIntegrand ν σ₀ h₀ = (σ₀, h₀) ∈ ℝ ⊕₂ L²(ν)` and
  `Aposteriori.brownianUnit ν j = (e_j, 0)`: the forward integrand and the Brownian unit.
  <!-- def-review: Dissertation.Aposteriori.sineFwdIntegrand 00728508415d39728d7a6542bc258c30 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineFwdIntegrand--claude-auditor--2026-10-19T03_54_19Z.md`).
  <!-- def-review: Dissertation.Aposteriori.sineFwdIntegrand 00728508415d39728d7a6542bc258c30 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.brownianUnit 17a4c67e68e1d5078e2f0b6dedb4a50d by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.brownianUnit--claude-auditor--2026-10-19T03_53_54Z.md`).
  <!-- def-review: Dissertation.Aposteriori.brownianUnit 17a4c67e68e1d5078e2f0b6dedb4a50d by=claude-auditor -->
* `Aposteriori.sineGammaRe ν h₀ k = cos(k h₀) − 1` and `Aposteriori.sineGammaIm ν h₀ k =
  sin(k h₀)` in `L²(ν)`: the real and imaginary parts of the jump profile `e^{ikh₀} − 1`.
  <!-- def-review: Dissertation.Aposteriori.sineGammaRe 6e26181ad39d24cadf1cfd56516bf2f3 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineGammaRe--claude-auditor--2026-10-19T03_54_30Z.md`).
  <!-- def-review: Dissertation.Aposteriori.sineGammaRe 6e26181ad39d24cadf1cfd56516bf2f3 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.sineGammaIm 6e26181ad39d24cafc48976d659c97c9 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineGammaIm--claude-auditor--2026-10-19T03_54_24Z.md`).
  <!-- def-review: Dissertation.Aposteriori.sineGammaIm 6e26181ad39d24cafc48976d659c97c9 by=claude-auditor -->
* `Aposteriori.sineZbar ... X i = A_{i+1}(σ₀, h₀) + εkσ₀ Re c (1, 0) + ε Im c (0, cos(kh₀) − 1) +
  ε Re c (0, sin(kh₀))`, `c = Ψ_i e^{ikX_i}`: the closed form of the integrand pair `(Z_i, U_i)`
  that the manuscript describes as "evaluated in closed form through the one-step characteristic
  function" (body.tex:1348–1349); that it is the integrand of every exact solution is
  `sec8_sine_reference`.
  <!-- def-review: Dissertation.Aposteriori.sineZbar 9c0b6639e9b979d0626d4d851cca8d92 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.sineZbar--claude-auditor--2026-10-19T03_54_49Z.md`).
  <!-- def-review: Dissertation.Aposteriori.sineZbar 9c0b6639e9b979d0626d4d851cca8d92 by=claude-auditor -->
* `Aposteriori.sineCellRem D σ₀ h₀ k τ i = e^{ikξ_i} − φ − φ(ikσ₀ΔW_i + J(γ))`, `ξ_i` the cell
  increment of `(σ₀, h₀)`, `J(γ)` the cell integral of `e^{ikh₀} − 1`; and
  `Aposteriori.sineDMbar ... X i = ε Im(Ψ_{i+1} e^{ikX_i} R_i)`: the one-step remainder and the
  closed form of the martingale increment `M_{i+1} − M_i` of the exact solution.
  <!-- def-review: Dissertation.Aposteriori.sineCellRem 8ce10bd6b71512a9a1facfaa05ea4e58 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.sineCellRem--claude-auditor--2026-10-19T03_54_01Z.md`).
  <!-- def-review: Dissertation.Aposteriori.sineCellRem 8ce10bd6b71512a9a1facfaa05ea4e58 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.sineDMbar ae2a406273c04260a4831ca0e15a0928 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.sineDMbar--claude-auditor--2026-10-19T03_54_14Z.md`).
  <!-- def-review: Dissertation.Aposteriori.sineDMbar ae2a406273c04260a4831ca0e15a0928 by=claude-auditor -->

## Paper B: the state-law case of §2.3 (`Dissertation/Aposteriori/StateLaw.lean`, `Dissertation/Aposteriori/StateLawTransfer.lean`)

* `Aposteriori.ofStateLaw b σ h f g`: the coefficients `ψ(t, θ, μ) = ψ̃(t, θ, μ^X)`,
  `ψ ∈ {b, σ, h, f}`, with `μ^X = margX μ` the `X`-marginal, and terminal function `g`: "restricting
  the interior law argument to `Law(X_s)`" (body.tex:189–190).
  <!-- def-review: Dissertation.Aposteriori.ofStateLaw f04dbd3e135f1d55f88f088bfe58f873 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.ofStateLaw--claude-auditor--2026-10-19T03_56_30Z.md`).
  <!-- def-review: Dissertation.Aposteriori.ofStateLaw f04dbd3e135f1d55f88f088bfe58f873 by=claude-auditor -->
* `Aposteriori.StateLawBorel T b σ h f g`, with constructor `.mk`: each `(t, θ, ρ) ↦ ψ̃(t, θ, ρ)`
  Borel on `[0, T] × H × P₂(ℝⁿ)` (Euclidean `W₂`) and `(x, ρ) ↦ g(x, ρ)` Borel: the joint Borel
  measurability of §2.3 in the state-law case.
  <!-- def-review: Dissertation.Aposteriori.StateLawBorel 982ba704fd7e50f20000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawBorel--claude-auditor--2026-10-19T03_55_43Z.md`).
  <!-- def-review: Dissertation.Aposteriori.StateLawBorel 982ba704fd7e50f20000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.StateLawBorel.mk f53408fb78eb6bed0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawBorel.mk--claude-auditor--2026-10-19T03_55_49Z.md`).
  <!-- def-review: Dissertation.Aposteriori.StateLawBorel.mk f53408fb78eb6bed0000000000000000 by=claude-auditor -->
* `Aposteriori.StateLawLipschitzAt ℱ P t L b σ h f` and `Aposteriori.StateLawLipschitz` (for a.e.
  `t ∈ [0, T]`): for strongly `ℱ_t`-measurable square-integrable `Θ, Θ'` with forward parts
  `X, X'`, a.s. `|δb̃| + |δσ̃|_F + ‖δh̃‖_{L²(ν)} + |δf̃| ≤ L(tupleNorm(Θ − Θ') + W₂(Law X, Law X'))`:
  the interior bound of Assumption 2.3 with the Wasserstein term on `P₂(ℝⁿ)`.
  <!-- def-review: Dissertation.Aposteriori.StateLawLipschitzAt b3a3145ebd3b73f4df7f5589a9d3dbbe by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawLipschitzAt--claude-auditor--2026-10-19T03_56_01Z.md`).
  <!-- def-review: Dissertation.Aposteriori.StateLawLipschitzAt b3a3145ebd3b73f4df7f5589a9d3dbbe by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.StateLawLipschitz b3a3145ebd3b73f4bca96536e3d30e84 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawLipschitz--claude-auditor--2026-10-19T03_55_54Z.md`).
  <!-- def-review: Dissertation.Aposteriori.StateLawLipschitz b3a3145ebd3b73f4bca96536e3d30e84 by=claude-auditor -->
* `Aposteriori.StateLawOffDiagonal T L_μ b σ h f`, with constructor `.mk`:
  `‖ψ̃(t, θ, ρ) − ψ̃(t, θ, ρ')‖ ≤ L_μ W₂(ρ, ρ')` for `t ∈ [0, T]`, all `θ` and `ρ, ρ' ∈ P₂(ℝⁿ)`: the
  interior bound of Assumption C.1 in the state-law case.
  <!-- def-review: Dissertation.Aposteriori.StateLawOffDiagonal ef82e149e32353f40000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawOffDiagonal--claude-auditor--2026-10-19T03_56_07Z.md`).
  <!-- def-review: Dissertation.Aposteriori.StateLawOffDiagonal ef82e149e32353f40000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.StateLawOffDiagonal.mk 1c45cb0e844d7b000000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawOffDiagonal.mk--claude-auditor--2026-10-19T03_56_12Z.md`).
  <!-- def-review: Dissertation.Aposteriori.StateLawOffDiagonal.mk 1c45cb0e844d7b000000000000000000 by=claude-auditor -->
* `Aposteriori.coeffModulusSL T ψ τ`: the growth-weighted time modulus of `ψ̃` with weight
  `1 + |θ|_H + W₂(ρ, δ₀)`, `ρ ∈ P₂(ℝⁿ)`; `Aposteriori.StateLawTimeRegular`: the maximum over the four
  coefficients tends to `0` as `τ → 0⁺`: Assumption 6.4 in the state-law case.
  <!-- def-review: Dissertation.Aposteriori.coeffModulusSL d42d3405737809f4bbe619bbc32974b5 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.coeffModulusSL--claude-auditor--2026-10-19T03_56_24Z.md`).
  <!-- def-review: Dissertation.Aposteriori.coeffModulusSL d42d3405737809f4bbe619bbc32974b5 by=claude-auditor -->
  <!-- def-review: Dissertation.Aposteriori.StateLawTimeRegular 338892e2cc39179362f28867417e663e by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.StateLawTimeRegular--claude-auditor--2026-10-19T03_56_18Z.md`).
  <!-- def-review: Dissertation.Aposteriori.StateLawTimeRegular 338892e2cc39179362f28867417e663e by=claude-auditor -->

Verdict: faithful.

## Paper B: progressive tuples and cross-evaluation (`Dissertation/WellPosedness/Existence/WPZero.lean`, `Dissertation/WellPosedness/System/CrossEval.lean`, `Dissertation/WellPosedness/System/HilbertW2Space.lean`)

* `WellPosedness.Existence.ProgTuple ℱ P ν T X Y Z U`, with constructor `.mk`: `X, Y` adapted with
  right-continuous paths at every time, `Z` jointly and progressively measurable, `U` jointly and
  marked progressively measurable, both of finite energy on `[0, T]`: the progressive tuples along
  which `CoeffRegular` reads the coefficients.
  <!-- def-review: Dissertation.WellPosedness.Existence.ProgTuple f8659178ce7276550000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Existence.ProgTuple--claude-auditor--2026-10-19T03_53_16Z.md`).
  <!-- def-review: Dissertation.WellPosedness.Existence.ProgTuple f8659178ce7276550000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.WellPosedness.Existence.ProgTuple.mk e1108dc351d6859c0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Existence.ProgTuple.mk--claude-auditor--2026-10-19T03_53_20Z.md`).
  <!-- def-review: Dissertation.WellPosedness.Existence.ProgTuple.mk e1108dc351d6859c0000000000000000 by=claude-auditor -->
* `WellPosedness.System.CrossEval ℱ P T C X Y Z U γ`, with constructor `.mk`: along the tuple, the
  drift, diffusion and driver processes of `C` are jointly and progressively measurable, and `γ` is
  a jointly measurable, marked progressively measurable representative of `e ↦ h(s, Θ_s, e, μ_s)`
  in `L²(ν)` for a.e. `s ∈ [0, T]`, a.s. The first part is the progressive measurability of the
  coefficient evaluations of §2.4 (body.tex:223–224; the first line of (2.5) in the well-posedness
  paper). The jump part departs from the jump half of that sentence: it asks a marked progressive
  `L²(ν)` representative at `(Θ_s, μ_s)`, weaker than the predictability of the jump coefficient at
  `(Θ⁻_s, μ⁻_s)`, which is `sec2_predictable_jump`.
  <!-- def-review: Dissertation.WellPosedness.System.CrossEval c32e743968a018740000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.CrossEval--claude-auditor--2026-10-19T03_53_27Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.CrossEval c32e743968a018740000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.WellPosedness.System.CrossEval.mk 73ff8f763f31638d0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.CrossEval.mk--claude-auditor--2026-10-19T03_53_32Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.CrossEval.mk 73ff8f763f31638d0000000000000000 by=claude-auditor -->
* `WellPosedness.Existence.CoeffRegular ℱ P T C`: every tuple of `ProgTuple` has some `γ` with
  `CrossEval`: the progressive measurability of the coefficient evaluations along those tuples, the
  law argument being the tuple's law at each time, with the jump half weakened as in `CrossEval`.
  A tuple of `𝒮`, extended off `[0, T]` by `0` before `0` and by its value at `T` after
  (`exists_adapted_rightCont_extension`), is a `ProgTuple`, and the coefficient processes see only
  `[0, T]`.
  <!-- def-review: Dissertation.WellPosedness.Existence.CoeffRegular d55f353de2cd99bf9dda27c57cbbc263 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.Existence.CoeffRegular--claude-auditor--2026-10-19T03_53_08Z.md`).
  <!-- def-review: Dissertation.WellPosedness.Existence.CoeffRegular d55f353de2cd99bf9dda27c57cbbc263 by=claude-auditor -->
* `WellPosedness.System.P2WH.instMeasurableSpace`: the Borel σ-algebra of the Hilbert-norm
  2-Wasserstein topology on `P₂(H)`, the σ-algebra of "Borel law flows".
  <!-- def-review: Dissertation.WellPosedness.System.P2WH.instMeasurableSpace a4c49061e0a86f8748fc4dc167e3a85e by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.P2WH.instMeasurableSpace--claude-auditor--2026-10-19T03_53_37Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.P2WH.instMeasurableSpace a4c49061e0a86f8748fc4dc167e3a85e by=claude-auditor -->

Verdict: faithful with representation choices; the jump half of `CrossEval` and `CoeffRegular`
weaker than the printed predictability, which is `sec2_predictable_jump`.

## Paper B: the law-flow hypotheses of §2.2 (`Dissertation/WellPosedness/System/LawFlow.lean`, `Dissertation/WellPosedness/System/HilbertW2Space.lean`)

* `WellPosedness.System.CadlagPredTuple ℱ P ν T X Y Z U`, with constructor `.mk`: `X, Y` adapted
  with right-continuous paths having left limits everywhere, `Z, U` predictable (marked predictable
  for `U`), and every coordinate of finite energy on `[0, T]`: the hypotheses of Lemma A.1 of the
  well-posedness paper.
  <!-- def-review: Dissertation.WellPosedness.System.CadlagPredTuple 36dfb143d7b151d50000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.CadlagPredTuple--claude-auditor--2026-10-19T04_07_29Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.CadlagPredTuple 36dfb143d7b151d50000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.WellPosedness.System.CadlagPredTuple.mk b59a6e73ab9651290000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.WellPosedness.System.CadlagPredTuple.mk--claude-auditor--2026-10-19T04_07_40Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.CadlagPredTuple.mk b59a6e73ab9651290000000000000000 by=claude-auditor -->
* `Law.P2.toP2WH μ`: a law of finite second moment on the tuple space as a point of `P2WH`, the
  same laws with the Hilbert-norm 2-Wasserstein distance.
  <!-- def-review: Dissertation.Law.P2.toP2WH d1c4f8da3396bc50d397270158b14316 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Law.P2.toP2WH--claude-auditor--2026-10-19T04_07_17Z.md`).
  <!-- def-review: Dissertation.Law.P2.toP2WH d1c4f8da3396bc50d397270158b14316 by=claude-auditor -->

Verdict: faithful.

## Paper B: the scheme with a source and the homotopy (`Dissertation/CoupledFBSDEJ/HGridStability.lean`, `Dissertation/CoupledFBSDEJ/HGridPertHalves.lean`, `Dissertation/CoupledFBSDEJ/HGridVectorSources.lean`, `Dissertation/CoupledFBSDEJ/HGridVectorStabilityPert.lean`, `Dissertation/Aposteriori/HVecSolves.lean`, `Dissertation/Aposteriori/HVecHomotopy.lean`, `Dissertation/PaperSpec/B/AppA.lean`)

* `CoupledFBSDEJ.HPerturbation D`, with constructor and fields `χ, γ, φ, ζ`: square-integrable
  adapted perturbation data of one coordinate pair, the drift defects `χᵢ` and the
  `H`-valued forward-integrand defects `γᵢ` and the driver defects `φᵢ` (all `ℱᵢ`-measurable) and
  the `ℱ_N`-measurable terminal defect `ζ`: the source channels of (B:eq:pfwd)–(B:eq:pbwd).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation 7c4cbbc20569f9c20000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation 7c4cbbc20569f9c20000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.mk ca6d29d7d07a09030000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.mk--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.mk ca6d29d7d07a09030000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.χ 282c6f9a631e958f49aadc2fb83a92fc by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.χ--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.χ 282c6f9a631e958f49aadc2fb83a92fc by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.γ c7e3edaf26493eca5a0ebe738ffcbfb1 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.γ--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.γ c7e3edaf26493eca5a0ebe738ffcbfb1 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.φ 282c6f9a631e958fb452b587ac335eca by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.φ--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.φ 282c6f9a631e958fb452b587ac335eca by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.ζ 0f60feff5ff9b3878ff8e1baedd84511 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.ζ--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.ζ 0f60feff5ff9b3878ff8e1baedd84511 by=claude-auditor -->
* `HPerturbation.χv, φv, ζv`: the classes of `χᵢ, φᵢ, ζ` in `L²(P)`; `HPerturbation.eγ i =
  E‖γᵢ‖²`: the energy of the integrand defect.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.χv e44384a64c2f078d742fa94b6a9a207d by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.χv--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.χv e44384a64c2f078d742fa94b6a9a207d by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.φv e44384a64c2f078d61ee68f016e05147 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.φv--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.φv e44384a64c2f078d61ee68f016e05147 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.ζv 33aa0278683afb3622fcc24bf58f95a8 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.ζv--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.ζv 33aa0278683afb3622fcc24bf58f95a8 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.eγ 566a579f0db87fb4e80d2a14a6dc4a1e by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.eγ--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.eγ 566a579f0db87fb4e80d2a14a6dc4a1e by=claude-auditor -->
* `HPerturbation.ofHalves P Q`: the perturbation data with the forward defects `(χ, γ)` of `P` and
  the backward defects `(φ, ζ)` of `Q`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.ofHalves 88b13c88b8314d57982efc55151cd7ea by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HPerturbation.ofHalves--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HPerturbation.ofHalves 88b13c88b8314d57982efc55151cd7ea by=claude-auditor -->
* `HFwdPert.zero`, `HBwdPert.zero`: the zero forward and backward defects; the `Sub` instances of
  `HFwdPert`, `HBwdPert` and `HVecPert`: the componentwise differences `χ − χ'`, `γ − γ'`,
  `φ − φ'`, `ζ − ζ'` on every coordinate.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert.zero 0fadb875d6b0b8c05b6527b9fb0da5ac by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert.zero--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert.zero 0fadb875d6b0b8c05b6527b9fb0da5ac by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBwdPert.zero 8e9e260ae6cfac50cd2aaee16b242029 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HBwdPert.zero--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBwdPert.zero 8e9e260ae6cfac50cd2aaee16b242029 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert.instSub be1dc4d1e6ee6994a22053efb79a1944 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HFwdPert.instSub--claude-auditor--2026-10-19T03_46_53Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HFwdPert.instSub be1dc4d1e6ee6994a22053efb79a1944 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBwdPert.instSub ddbfb6e580d730bf3fcb81ea4d3bef96 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HBwdPert.instSub--claude-auditor--2026-10-19T03_46_52Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HBwdPert.instSub ddbfb6e580d730bf3fcb81ea4d3bef96 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.instSub 62e43122f22d6430a3b15aa542a25839 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.instSub--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.instSub 62e43122f22d6430a3b15aa542a25839 by=claude-auditor -->
* `HVecPert.fwdPert a`, `HVecPert.bwdPert c`: the perturbation data of the forward coordinate `a`
  (zero backward defects) and of the backward coordinate `c` (zero forward defects).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.fwdPert 594960640bbaf5c8c2feae0d94fd232b by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.fwdPert--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.fwdPert 594960640bbaf5c8c2feae0d94fd232b by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.bwdPert 710ba771d5346280ded4b14ca042ae8d by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.bwdPert--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.bwdPert 710ba771d5346280ded4b14ca042ae8d by=claude-auditor -->
* `HVecPert.pχ i = ∑ₐ E|χ_{a,i}|²`, `pγ i = ∑ₐ E‖γ_{a,i}‖²`, `pφ i = ∑_c E|φ_{c,i}|²`,
  `pζ = ∑_c E|ζ_c|²`, `pnode i = pχ i + pγ i + pφ i`, `normSq = ∑ᵢ τ pnode i`: the energies of the
  source and the perturbation norm `𝒫 = ∑ᵢ τ (E|χᵢ|² + E‖γᵢ‖² + E|φᵢ|²)` of Proposition 3.5, with
  the terminal energy `E|ζ|²` kept separate.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.pχ 84166bd1da98ae25630f953db5b264b3 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.pχ--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.pχ 84166bd1da98ae25630f953db5b264b3 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.pγ 84166bd1da98ae25801619d34511bd2f by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.pγ--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.pγ 84166bd1da98ae25801619d34511bd2f by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.pφ 84166bd1da98ae252f4bc62e53e4a227 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.pφ--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.pφ 84166bd1da98ae252f4bc62e53e4a227 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.pζ 04d2c43cbdf4639d8f019abbead0b44b by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.pζ--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.pζ 04d2c43cbdf4639d8f019abbead0b44b by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.pnode 84166bd1da98ae25c05ffb8bb8186871 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.pnode--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.pnode 84166bd1da98ae25c05ffb8bb8186871 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.normSq 04d2c43cbdf4639d9a0254435e3a515d by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.CoupledFBSDEJ.HVecPert.normSq--claude-auditor--2026-10-19T03_46_54Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.normSq 04d2c43cbdf4639d9a0254435e3a515d by=claude-auditor -->
* `HVecTuple.Solves C T s Θ`, with constructor: `Θ` satisfies, almost surely, the perturbed scheme
  (B:eq:pfwd)–(B:eq:pbwd) of the coefficients `C` evaluated at the nodes along `Θ` and its laws,
  with the source `s`: `X_{i+1} = X_i + τ(b_i + χ_i) + Iᵢ(σ_i + γ_i)`,
  `Y_{i+1} = Y_i − τ(f_i − φ_i) + Iᵢ Z_i + ΔM_i`, `Y_N = g(X_N, Law X_N) + ζ`, on every
  coordinate. The sign of `φ` is the printed convention ("`+φ_i τ` against `−f'_i τ`").
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.Solves 6c7709aed35b3e870000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.Solves--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.Solves 6c7709aed35b3e870000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.Solves.mk 2268b2d158c64eec0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.CoupledFBSDEJ.HVecTuple.Solves.mk--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.Solves.mk 2268b2d158c64eec0000000000000000 by=claude-auditor -->
* `PaperSpec.B.GridWP D C T`: for every adapted `L²` source and every `ℱ₀`-measurable `L²` initial
  datum the scheme of `C` with that source has a solution with that initial value almost surely,
  and every other such solution is at `Dπ`-distance `0` from it: "well-posed in `𝒮_π`". Choices:
  the datum ranges over every `ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)`, the form the continuation of Appendix A.3
  uses, of which the `ξ₀` of Assumption 2.2 is one instance; the drivers `D` are arbitrary
  `HGridDrivers` (broader), the paper's being `levyL2GridDriversEnl` of step `T/N`; uniqueness is
  `Dπ = 0`, equality of the states, integrands and terminal martingales almost everywhere, which
  gives the martingales at every node (`E|δMₖ|² ≤ E|δM_N|²`): the identification of `𝒮_π`.
  <!-- def-review: Dissertation.PaperSpec.B.GridWP 2d86e5c381b26119865cb90d24b97dbd by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.GridWP--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.GridWP 2d86e5c381b26119865cb90d24b97dbd by=claude-auditor -->
* `Coeffs.lincomb C₀ C₁ a₀ a₁ = a₀ C₀ + a₁ C₁` componentwise (terminal function included), and
  `Coeffs.interp C₀ C₁ λ = (1 − λ) C₀ + λ C₁`: the printed `𝒢^λ = (1−λ) 𝒢_lin + λ 𝒢_sch`.
  <!-- def-review: Dissertation.WellPosedness.System.Coeffs.lincomb bd34293e4ce7836011e05ce6ecb23dbd by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.Coeffs.lincomb--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.Coeffs.lincomb bd34293e4ce7836011e05ce6ecb23dbd by=claude-auditor -->
  <!-- def-review: Dissertation.WellPosedness.System.Coeffs.interp 01f523389a95cb5789285d74592b1205 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.Coeffs.interp--claude-auditor--2026-10-19T03_46_55Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.Coeffs.interp 01f523389a95cb5789285d74592b1205 by=claude-auditor -->

Verdict: faithful with representation choices; `GridWP` broader in the drivers and the initial
datum.

## Paper B: the NIG mark distribution of §8.1.6 (`Dissertation/PaperSpec/B/Sec8NIG.lean`)

* `PaperSpec.B.nigK1 z = ∫_{t>0} e^{−z cosh t} cosh t dt`: the integral representation
  `K_ν(z) = ∫₀^∞ e^{−z cosh t} cosh(νt) dt` of the modified Bessel function of the second kind
  at `ν = 1`, valid for `z > 0`; for `z ≤ 0` the integrand is not integrable and the value is the
  Bochner convention `0`, which no statement uses (the density evaluates it at `α|e| > 0`).
  <!-- def-review: Dissertation.PaperSpec.B.nigK1 29fbc050c7ff42ca607330a3fe9624a8 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.nigK1--claude-auditor--2026-10-19T03_42_24Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.nigK1 29fbc050c7ff42ca607330a3fe9624a8 by=claude-auditor -->
* `PaperSpec.B.nigDensity α δ e = (δα/π) K₁(α|e|)/|e|` for `e ≠ 0` and `0` at `e = 0`: the
  printed density of `ν₀` (body.tex:1455).
  <!-- def-review: Dissertation.PaperSpec.B.nigDensity b36ac5132ab71a9ce7f5e787fa567baf by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.nigDensity--claude-auditor--2026-10-19T03_44_36Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.nigDensity b36ac5132ab71a9ce7f5e787fa567baf by=claude-auditor -->
* `PaperSpec.B.nigMeasure α δ`: Lebesgue measure with that density, the printed `ν₀` on
  `ℝ∖{0}` as a measure on `ℝ` without mass at `0`.
  <!-- def-review: Dissertation.PaperSpec.B.nigMeasure ea818ead5580ae3c8ee4fbf192d7baa8 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.nigMeasure--claude-auditor--2026-10-19T03_42_24Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.nigMeasure ea818ead5580ae3c8ee4fbf192d7baa8 by=claude-auditor -->
* `PaperSpec.B.nigMixDensity α a v = a (2πv³)^{−1/2} exp(aα − a²/(2v) − α²v/2)` for `v > 0` and
  `0` otherwise: the inverse-Gaussian density `(λ/(2πv³))^{1/2} exp(−λ(v − μ)²/(2μ²v))` with mean
  `μ = a/α` and shape `λ = a²`.
  <!-- def-review: Dissertation.PaperSpec.B.nigMixDensity b36ac5132ab71a9cb7c82b4e70b402a7 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.nigMixDensity--claude-auditor--2026-10-19T03_42_24Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.nigMixDensity b36ac5132ab71a9cb7c82b4e70b402a7 by=claude-auditor -->
* `PaperSpec.B.nigMixMeasure α a`: Lebesgue measure with that density, the law of `V` in the
  printed mixture at `a = δτ`.
  <!-- def-review: Dissertation.PaperSpec.B.nigMixMeasure ea818ead5580ae3c91c7596cd3cc860e by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.nigMixMeasure--claude-auditor--2026-10-19T03_42_24Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.nigMixMeasure ea818ead5580ae3c91c7596cd3cc860e by=claude-auditor -->

## Paper B: monotonicity in the state-law case (`Dissertation/PaperSpec/B/Sec2StateLawMono.lean`)

* `PaperSpec.B.stateLawPairing G b̃ σ̃ h̃ f̃ t θ θ' ρ ρ'`:
  `⟨δb̃, Gᵀ δy⟩ + ⟨δσ̃, Gᵀ δz⟩_F + ⟨−δf̃, G δx⟩ + ∫_E ⟨δh̃(e), Gᵀ δu(e)⟩ ν(de)`, each coefficient at
  `(t, θ, ρ)` and `(t, θ', ρ')` with `ρ, ρ'` laws on `ℝⁿ`: the pairing of (2.7) with `pairing27`'s
  form and channel conventions.
  <!-- def-review: Dissertation.PaperSpec.B.stateLawPairing af745b75d3adc3060fc954a9f6a6af74 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.stateLawPairing--claude-auditor--2026-10-19T03_56_51Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.stateLawPairing af745b75d3adc3060fc954a9f6a6af74 by=claude-auditor -->
* `PaperSpec.B.StateLawMono27At ℱ P t G β₁ β₂ b̃ σ̃ h̃ f̃`: for all `(Θ, μ), (Θ', μ') ∈ 𝒟_t`, the
  state-law pairing at `(Θ, Law X)`, `(Θ', Law X')` is integrable and its expectation is at most
  the right-hand side of `Mono27At`, word for word: (2.7) at `t` in the state-law case.
  <!-- def-review: Dissertation.PaperSpec.B.StateLawMono27At f6d19c76d5a8f2714c3f9bd3fcd4b701 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.StateLawMono27At--claude-auditor--2026-10-19T03_56_45Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.StateLawMono27At f6d19c76d5a8f2714c3f9bd3fcd4b701 by=claude-auditor -->
* `PaperSpec.B.StateLawAssumption25 ℱ P T G α β₁ β₂ b̃ σ̃ h̃ f̃ g`, with constructor `.mk`: the
  fields of `Assumption25` with `C.g` replaced by `g` (terminal inequality, unchanged), the interior
  inequality replaced by `StateLawMono27At` at almost every `t ∈ [0, T]`, and the admissible
  constants: Assumption 2.5 in the state-law case.
  <!-- def-review: Dissertation.PaperSpec.B.StateLawAssumption25 276cb197d6bcbeee0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.StateLawAssumption25--claude-auditor--2026-10-19T03_56_35Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.StateLawAssumption25 276cb197d6bcbeee0000000000000000 by=claude-auditor -->
  <!-- def-review: Dissertation.PaperSpec.B.StateLawAssumption25.mk c1cac7b9fc6173da0000000000000000 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.PaperSpec.B.StateLawAssumption25.mk--claude-auditor--2026-10-19T03_56_40Z.md`).
  <!-- def-review: Dissertation.PaperSpec.B.StateLawAssumption25.mk c1cac7b9fc6173da0000000000000000 by=claude-auditor -->

Verdict: faithful.

## Paper B: the benchmark with nonlinear mean dependence of §8.2.2 (`Dissertation/Aposteriori/BenchmarkMean.lean`, `Dissertation/Aposteriori/NonlinearMean.lean`)

* `Coeffs.addMeanDriver C φ`: the coefficients `C` with the driver `f(t, θ, μ) + φ(m_X(μ))`,
  `m_X(μ)` the state channel of the mean of the tuple law (`tupleMean`), and the drift, diffusion,
  jump coefficient and terminal function of `C` unchanged. It is the "added law term" of §8.2.2
  (`body.tex:1617`) for an arbitrary `φ : ℝⁿ → ℝᵐ`; the law enters only through the state mean,
  which along a diagonal input is `𝔼X`.
  <!-- def-review: Dissertation.WellPosedness.System.Coeffs.addMeanDriver 08036fbeb2c74604d20e9a1b126d3633 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.WellPosedness.System.Coeffs.addMeanDriver--claude-auditor--2026-10-19T03_54_32Z.md`).
  <!-- def-review: Dissertation.WellPosedness.System.Coeffs.addMeanDriver 08036fbeb2c74604d20e9a1b126d3633 by=claude-auditor -->
* `benchMeanCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀ φ = (benchCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀).addMeanDriver φ`:
  the linear benchmark of §8.1.1 with the driver `β₂ G x + c̄ G m_X(μ) + φ(m_X(μ))`.
  <!-- def-review: Dissertation.Aposteriori.benchMeanCoeffs 46b5a38ffd8495fc29382f6182029842 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.benchMeanCoeffs--claude-auditor--2026-10-19T03_54_00Z.md`).
  <!-- def-review: Dissertation.Aposteriori.benchMeanCoeffs 46b5a38ffd8495fc29382f6182029842 by=claude-auditor -->
* `nonlinMeanDriver λ`: `x ↦ λ tanh(x₀ / (1/2)) e₀` on `ℝ¹`, the added term `λ tanh(m/0.5)` of
  §8.2.2 (`body.tex:1612`) as a map `ℝ¹ → ℝ¹`.
  <!-- def-review: Dissertation.Aposteriori.nonlinMeanDriver cf2b65ca114df2977cd728d304bdb133 by=claude-author -->
  Review by claude-auditor: faithful (report `reports/Dissertation.Aposteriori.nonlinMeanDriver--claude-auditor--2026-10-19T03_54_27Z.md`).
  <!-- def-review: Dissertation.Aposteriori.nonlinMeanDriver cf2b65ca114df2977cd728d304bdb133 by=claude-auditor -->
* `nonlinMeanCoeffs ν λ` (finite `ν`):
  `benchMeanCoeffs ν 1 (1/5) (1/5) (1/5) 1 1 (σ₀ = 1/2) (h₀ = 1/2) (nonlinMeanDriver λ)`, that is
  `b = 0.2m − y`, `σ = 0.5 − z`, `h = 0.5 − u`, `f = x + 0.2m + λ tanh(m/0.5)` and
  `g(x, ρ) = x + 0.2 𝔟(ρ)`, `m` the state mean of the tuple law and `𝔟(ρ)` the barycentre of the
  terminal law: the printed benchmark entry by entry (`body.tex:1608–1613`). `h₀ = 1/2` is the
  constant function in `L²(ν)`, which needs `ν` finite; unit-rate Poisson noise is `ν = δ` of mass
  one.
  <!-- def-review: Dissertation.Aposteriori.nonlinMeanCoeffs 76b675b654ee63b4c4c451452cef6355 by=claude-author -->
  Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.Aposteriori.nonlinMeanCoeffs--claude-auditor--2026-10-19T03_54_13Z.md`).
  <!-- def-review: Dissertation.Aposteriori.nonlinMeanCoeffs 76b675b654ee63b4c4c451452cef6355 by=claude-auditor -->

## The two-source stability of Proposition 3.5 (`Dissertation/PaperSpec/B/AppAThreshold.lean`)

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
<!-- def-review: Dissertation.PaperSpec.B.TwoSourceStability b9e12a3d1c923658c5f380534228ebb8 by=claude-author -->
Review by claude-auditor: faithful with representation choices (report `reports/Dissertation.PaperSpec.B.TwoSourceStability--claude-auditor--2026-10-19T09_31_44Z.md`).
<!-- def-review: Dissertation.PaperSpec.B.TwoSourceStability b9e12a3d1c923658c5f380534228ebb8 by=claude-auditor -->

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
  <!-- def-review: Dissertation.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-author source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->
* `Enlarged.enlJoint 𝒢₀ D h𝒢₀`: the right-continuous version of `initJoint`, frozen before time `0`
  and augmented by the null sets: the usual augmentation of line 137. The independence of `ℱ₀` from
  `(W, N)` is the hypothesis `hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P` of every statement over this
  filtration; that `ℱ₀` carries the auxiliary randomness of a candidate (lines 138–139) is a reading
  of its role, not an object. 'Assumptions 2.2–2.5 below are imposed on this enlarged basis' (line
  144): the statements pass `enlJoint 𝒢₀ D h𝒢₀` as the filtration of `Assumption22`, `Assumption23`
  and `Assumption25`.
  <!-- def-review: Dissertation.WellPosedness.Enlarged.enlJoint c9ac55281f8264f8917f56a053f4c361 by=claude-author source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->
* `System.TupleH ν n m d`: `ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`, the matrix channel with the Frobenius
  norm: the values of `Θ_t` (lines 148–151). The product carries the maximum of the channel norms;
  the Hilbert norm enters through `toL2` and `w2H` where a statement needs it.
  <!-- def-review: Dissertation.WellPosedness.System.TupleH fd49e3c7112f4155a292d8ceeae04f54 by=claude-author source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->
* `System.tupleAt ν X Y Z U s ω`: `Θ_s(ω)` read from the coordinate processes, the jump channel the
  `L²(ν)` class of `e ↦ U_s(ω, e)` (`uLift`, `0` off `L²(ν)`, a value a tuple of finite marked
  energy meets only on a `dt ⊗ dP`-null set).
  <!-- def-review: Dissertation.WellPosedness.System.tupleAt 0b900ec4a75a6b31755afe5c94aee280 by=claude-author source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->
* `System.leftLimProc X i s ω`: the left limit `X_{i,s−}(ω)`; `tupleAt` of the left limits of `X`,
  `Y` with `Z_s`, `U_s` unchanged is `Θ⁻_s` (line 152). Where a path has no left limit Mathlib's
  `leftLim` returns `X_s(ω)`, reached only on the null set of paths the solution notion excludes.
  <!-- def-review: Dissertation.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-author source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->
* `Law.lawP2 P Θ`: the law in `P₂` of a square-integrable random element, the Dirac mass at `0`
  otherwise: `μ_t = Law(Θ_t)` and `μ⁻_s = Law(Θ⁻_s)` (lines 151–153), the junk value not reached for
  the square-integrable tuples of the statements.
  <!-- def-review: Dissertation.Law.lawP2 8e02ec4a91100180227c044dc87cf8fe by=claude-author source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->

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
  <!-- def-review: Dissertation.WellPosedness.System.Coeffs fd49e3c7112f41550000000000000000 by=claude-author source=B:sec2:coefficients@0b7ed02c73dfd949eaa2125c1c830964befcaf18377a54e9605b08877e0e0934 -->
* `Spec.JointBorel T C`: each of `b, σ, h, f` Borel on `[0, T] × H × P₂(H)`, `h` into `L²(ν; ℝⁿ)`,
  and `g` Borel on `ℝⁿ × P₂(ℝⁿ)`, the spaces of laws with the 2-Wasserstein distances of the Hilbert
  norm of `H` and of the Euclidean norm: 'jointly Borel functions of their displayed arguments',
  assumed by the statements that use it. The pointwise reading `h(t, θ, e, μ)` of lines 182–187 is,
  in the Lean, the `L²(ν)` element `C.h t θ μ` read through a representative: along a solution the
  statements fix a jointly measurable `γ` representing `e ↦ h(s, Θ⁻_s, e, μ⁻_s)` in `L²(ν)` for
  almost every `s` (`PaperAdmissible`, in the solution notion of `B:eq:mvfbsdej`).
  <!-- def-review: Dissertation.WellPosedness.Spec.JointBorel 4b26c5076ea2f4260000000000000000 by=claude-author source=B:sec2:coefficients@0b7ed02c73dfd949eaa2125c1c830964befcaf18377a54e9605b08877e0e0934 -->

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
  <!-- def-review: Dissertation.Aposteriori.SolutionS 0dd47e8a79576bf20000000000000000 by=claude-author source=B:sec2:solution-class@1ce2ea72e18ca183186de067fd3e04e9c65e7bd6ec8a00a119a575a53c9d88b4 -->
* `Aposteriori.SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ`: `SolutionS` over `enlJoint 𝒢₀ D h𝒢₀`, on
  the standing basis (`B:sec2:basis`).
  <!-- def-review: Dissertation.Aposteriori.SolutionSEnl a03b8b3d0b5b5f35d41f043d8fe7b0de by=claude-author source=B:sec2:solution-class@1ce2ea72e18ca183186de067fd3e04e9c65e7bd6ec8a00a119a575a53c9d88b4 -->
* `PaperSpec.B.ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U`: some `γ` makes the tuple a
  `SolutionSEnl` with initial datum `ξ₀`: the square-integrable solution of (1.1), the
  representative absorbed by the existential.
  <!-- def-review: Dissertation.PaperSpec.B.ContinuousSolution bf42c97d226817aebf8e6f20218bbd92 by=claude-author source=B:sec2:solution-class@1ce2ea72e18ca183186de067fd3e04e9c65e7bd6ec8a00a119a575a53c9d88b4 -->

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
  <!-- def-review: Dissertation.WellPosedness.Spec.LipInteriorAt 0d5048c72ef913b66bcf6ee4c960f28a by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->
* `Spec.LipTerminal ℱ P T L g`: for strongly `ℱ_T`-measurable square-integrable `X_T, X′_T`, almost
  surely `|g(X_T, ρ) − g(X′_T, ρ′)| ≤ L (|X_T − X′_T| + W₂(ρ, ρ′))` with `ρ = lawP2 P X_T`, `ρ′ =
  lawP2 P X′_T`: `δX_T`, `δg_T` and the induced terminal laws of lines 238–243.
  <!-- def-review: Dissertation.WellPosedness.Spec.LipTerminal 50fea10a492649962d326ec49234e618 by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->
* `Spec.pairing27 G C t θ θ′ μ μ′`: `⟨δb, Gᵀ δY⟩ + ⟨δσ, Gᵀ δZ⟩_F + ⟨−δf, G δX⟩ + ∫ ⟨δh(e), Gᵀ δU(e)⟩
  ν(de)` at two points `θ, θ′` of `H` and two laws: the notation `δ` at points, as the typographical
  convention of lines 219–221 has it.
  <!-- def-review: Dissertation.WellPosedness.Spec.pairing27 ede49a3a3551d3de0749c24d2bf7198b by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->
* `Spec.Mono27At ℱ P t G β₁ β₂ C`: for all pairs of `𝒟_t` the expectation of `pairing27` at `Θ(ω),
  Θ′(ω), μ, μ′` exists and obeys the interior inequality of Assumption 2.5: the random tuples `Θ`
  evaluated pointwise, their laws those of the tuples.
  <!-- def-review: Dissertation.WellPosedness.Spec.Mono27At a59346236526d219b3e1099916102f71 by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->
* `Spec.Assumption23 ℱ P T L C`: `L ≥ 0`, `LipInteriorAt` for almost every `t ∈ [0, T]` and
  `LipTerminal`: Assumption 2.3 in this notation.
  <!-- def-review: Dissertation.WellPosedness.Spec.Assumption23 0d5048c72ef913b60000000000000000 by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->
* `Spec.Assumption25 ℱ P T G α β₁ β₂ C`: the terminal inequality at `X_T, X′_T` with their laws
  `lawP2 P X_T`, `lawP2 P X′_T`, `Mono27At` for almost every `t ∈ [0, T]`, and the admissible
  constants: Assumption 2.5 in this notation.
  <!-- def-review: Dissertation.WellPosedness.Spec.Assumption25 2ad64300a1211b960000000000000000 by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->
* `Law.lawP2 P X_T`: the induced terminal law `ρ = Law(X_T)` of line 239, never a free measure;
  `X_T` square integrable, so the junk value is not reached.
  <!-- def-review: Dissertation.Law.lawP2 8e02ec4a91100180227c044dc87cf8fe by=claude-author source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->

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
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand 59b5a292e64875950000000000000000 by=claude-author source=B:sec3:Spi@f0c12060c44e02bfafc1a9e6decca72d6529acaefba23c3de3196d63e65695c5 -->
* `HVecCand.Dpi Θ Θ′ = maxₖ E|δXₖ|² + maxₖ E|δYₖ|² + Σᵢ τ Σ_c E‖δZ_{c,i}‖² + E|δM_N|²`: the squared
  norm of lines 451–455 of the difference, with the martingale term `E|δM_N|²` in place of `maxᵢ
  E|δMᵢ|²`, equal by the martingality of line 456 (`def_Dpi_norm`), and the integrand term
  `E|δZᵢ|²_F + E‖δUᵢ‖²` through the norm of `ℝᵈ ⊕₂ L²(ν)`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.Dpi 28470905c599335c5f1a9d91d7baa692 by=claude-author source=B:sec3:Spi@f0c12060c44e02bfafc1a9e6decca72d6529acaefba23c3de3196d63e65695c5 -->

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
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert 59b5a292e64875950000000000000000 by=claude-author source=B:sec3:perturbation-norm@070132269d48675bcbf3affa4bed9b12639dd698a1f078cb3b1a2d7f2c7c073c -->
* `HVecPert.normSq = Σᵢ τ (E|χᵢ|² + Σₐ E‖(γ, η)_{a,i}‖² + E|φᵢ|²)`, at a Lévy driver `Σᵢ τ E[|χᵢ|² +
  |γᵢ|²_F + ‖ηᵢ‖²_{L²(ν)} + |φᵢ|²]`: the norm `𝒫` of lines 508–512, as the statements of Appendix
  A.3 use it; `prop_pert` writes the same sum out.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecPert.normSq 04d2c43cbdf4639d9a0254435e3a515d by=claude-author source=B:sec3:perturbation-norm@070132269d48675bcbf3affa4bed9b12639dd698a1f078cb3b1a2d7f2c7c073c -->

Verdict: faithful with representation choices (the integrand defects as pairs in `ℝᵈ ⊕₂ L²(ν)`).

## Paper B: the evaluation along a candidate, §3.3 (`B:sec3:candidate-evaluation`)

Manuscript (`body.tex` at `9d76681b`, lines 569–572): the estimator is defined for any candidate
tuple `Θ̂ ∈ 𝒮_π`, whether or not it satisfies the scheme (3.1)–(3.2); the coefficients `b̂ᵢ, σ̂ᵢ,
ĥᵢ, f̂ᵢ` are evaluated along `Θ̂` at its own law `μ̂ᵢ = Law(X̂ᵢ, Ŷᵢ, Ẑᵢ, Ûᵢ)`.

* `HVecCand.Epi C T ξ₀`: the estimator of Definition 3.9 as a function of a bare candidate, with no
  hypothesis that it solves the scheme: 'for any candidate tuple, whether or not it satisfies the
  discrete scheme'.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.Epi 9d339a46aa27739b21f71ac93f74437d by=claude-author source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->
* `HVecCand.toTuple`: the candidate as a tuple with zero coefficient values, used only to read the
  coefficients along its node states.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.toTuple 3ac4ab72ebc63a939ae31b73f186a44f by=claude-author source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->
* `HVecTuple.nodeState i ω = (Xᵢ(ω), Yᵢ(ω), Zᵢ(ω), Uᵢ(ω)) ∈ H` at the steps `i < N`: the interior
  tuple whose law is `μ̂ᵢ`.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.nodeState d22a7a1d0d27c7cd7cc8952d2d30280c by=claude-author source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->
* `HVecTuple.evalB C T i a ω = b(tᵢ, Θ̂ᵢ(ω), lawP2 Θ̂ᵢ)_a`, the drift along the candidate at its own
  law.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalB 04b3cad50987a2d62db5b4fa9836573b by=claude-author source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->
* `HVecTuple.evalS C T i a ω`: the row `a` of `σ(tᵢ, Θ̂ᵢ(ω), lawP2 Θ̂ᵢ)` with the coordinate `a` of
  `h(tᵢ, Θ̂ᵢ(ω), lawP2 Θ̂ᵢ)`, in `ℝᵈ ⊕₂ L²(ν)`: `σ̂ᵢ` and `ĥᵢ` along the candidate at its own law.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalS 24c716c97fbdc7cb1df6c0cbcd005f36 by=claude-author source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->
* `HVecTuple.evalF C T i c ω = f(tᵢ, Θ̂ᵢ(ω), lawP2 Θ̂ᵢ)_c`: `f̂ᵢ`. The node is `tᵢ = i T / N`; the
  laws are `lawP2` of square-integrable node states, so its junk value is not reached.
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecTuple.evalF 4513e8fea32b2586a6d07a039a85f2e2 by=claude-author source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->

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
  <!-- def-review: Dissertation.Aposteriori.sampledTuple 6d66f52e4c52526ebd5c6829ff529d23 by=claude-author source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->
* `Aposteriori.sampledCand h hτ`: the grid sampling `(X̌, Y̌, Ž, Ǔ, 0)` as a candidate over the grid
  drivers of the enlarged basis, so that the coefficients along it are read at `(tᵢ, Θ̌ᵢ, μ̌ᵢ)` by
  the evaluation of §3 (`evalB`, `evalS`, `evalF`), as line 994 says.
  <!-- def-review: Dissertation.Aposteriori.sampledCand 5588140eb883c637f61b9c11aaa86492 by=claude-author source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->
* `Aposteriori.auxFwdStep a j = b̌_{a,j} τ + Iⱼ(σ̌, ȟ)_{a,j}`: the forward step of (7.1).
  <!-- def-review: Dissertation.Aposteriori.auxFwdStep e7437d1d426c2c5eb61cf89c1724ca47 by=claude-author source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->
* `Aposteriori.auxBwdStep c j = f̌_{c,j} τ − Iⱼ(Ž_{c·,j}, Ǔ_{c,j})`: the backward step of (7.1),
  entering with a minus sign.
  <!-- def-review: Dissertation.Aposteriori.auxBwdStep ace8e4778aeb73488b5e525e281eb5ae by=claude-author source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->
* `Aposteriori.auxSampled`: `X̄ₖ = X̌₀ + Σ_{j<k} auxFwdStep`, `Ȳₖ = Y̌₀ − Σ_{j<k} auxBwdStep`, `Z̄ =
  Ž`, `Ū = Ǔ`, `M̄ = 0`: the auxiliary tuple of (7.1), a candidate, its interior law `μ̄ᵢ` the law
  of its node state. It is formed under the square integrability of the coefficients along the
  sampling, which puts the integrands of the steps in the domain of the increments, so their `0`
  branch is not reached.
  <!-- def-review: Dissertation.Aposteriori.auxSampled dc55467140dc0e0d60e574d78b0f9c1f by=claude-author source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->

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
  <!-- def-review: Dissertation.Aposteriori.benchCoeffs eb09909362514ec854422a773006fcba by=claude-author source=B:tab:setup@76fe58c3f54983a9c86d6b8f2739d01f8d8b2d6e2523acbb71b61a02329db8d1 -->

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
  <!-- def-review: Dissertation.Aposteriori.TrainBatch 20bde4b5641d2b320000000000000000 by=claude-author source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->
* `TrainBatch.resY C T b i c ω = Y_{c,i+1} − Y_{c,0} + ∑_{j ≤ i} (f(tⱼ, Θⱼ, μ̂ⱼ)_c τ −
  Iⱼ(Z_{c·,j}, U_{c,j}))`: the backward residual path (3.7) with `M̂ ≡ 0`, the coefficients at the
  same-batch laws. Without the term `−M̂_{i+1}` the whole backward variation that the driver and the
  stochastic integrals do not carry stays in the path: "any remaining backward variation then
  appears in `C_i^Y`".
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.resY 373bea195632aeac499cbbf9d0831e81 by=claude-author source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->
* `TrainBatch.estimator C T μ ξ₀`: the estimator (3.8) of the batch built from `resX` and `resY`,
  so the batch is scored with `M̂ ≡ 0`; its other conventions (the average over the particles,
  the same-batch laws) are those of the training-batch section above.
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.estimator 90c7da7cd6a80a0b997aeecc025312a4 by=claude-author source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->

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
  <!-- def-review: Dissertation.Aposteriori.benchCoeffs eb09909362514ec854422a773006fcba by=claude-author source=B:sec8:benchmark-coefficients@fe72f69bc0915ae204a840966e820f6f6e2a0af49ee9f3bf6a34fcded9d2ee46 -->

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
  <!-- def-review: Dissertation.Aposteriori.TrainBatch.loss 1c573cdab736b698b8f5eaebc0390d67 by=claude-author source=B:sec9:heldout-loss@ded25ce12d0c90484cc7570d9f7885922b1712fa09ef8945ab03a8170318603a -->
* `CoupledFBSDEJ.HVecCand.Epi C T ξ₀ = E|X₀ − ξ₀|² + E|Y_N − g(X_N, Law X_N)|² + maxᵢ E|Cˣᵢ|²
  + maxᵢ E|Cʸᵢ|²`, with the cumulative residual paths `Cˣ` and `Cʸ` (Definition 3.9): the
  cumulative forward and backward defects, with the initial and the terminal residual. It is the
  estimator of Theorem 4.3 (`thm_discrete`).
  <!-- def-review: Dissertation.CoupledFBSDEJ.HVecCand.Epi 9d339a46aa27739b21f71ac93f74437d by=claude-author source=B:sec9:heldout-loss@ded25ce12d0c90484cc7570d9f7885922b1712fa09ef8945ab03a8170318603a -->

Verdict: faithful.
