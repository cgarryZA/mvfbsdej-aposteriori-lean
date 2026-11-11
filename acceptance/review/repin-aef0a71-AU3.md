# Auditor readings at aef0a71f: AU3

* `APosteriori.SolutionS` (`B:lem:freezing-error`, `B:lem:regvanish`, `B:prop:discerr`,
  `B:sec6:martingale-vanishes`, `B:sec7:aux-tuple`, `B:sec:contres`, `B:thm:cont`). A
  `PaperWeakSolution` of (1.1) over the filtration `ℱ` (adapted, right-continuous paths, a.s. left
  limits, finite energy states; predictable finite-energy `Z`, `U` vanishing off `[0, T]`; the
  drift, diffusion and driver processes progressive with finite energy; a representative `γ` of
  `h(s, Θ⁻_s, ·, μ⁻_s)` a.e.; the forward and backward integral identities on `[0, T]` a.s.)
  together with `E sup_{t≤T}|X_t|² < ∞` and `E sup_{t≤T}|Y_t|² < ∞`. This is the class 𝒮 of body.tex
  173–187 (càdlàg adapted `S²` states, `H²_W × H²_N` integrands) with "satisfying (1.1)".
  Representation choices: coordinates `Fin n → ℝ → Ω → ℝ`; càdlàg encoded as right-continuity of
  every path and a.s. left limits; the existence of the stochastic integrals spelled out as
  admissibility fields; `γ` an explicit representative of the jump coefficient. Verdict: faithful
  with representation choices.
  <!-- def-review: APosteriori.SolutionS 327523dba68d2a760000000000000000 by=claude-auditor -->
* `APosteriori.SolutionS.mk` (`B:lem:freezing-error`, `B:lem:regvanish`, `B:prop:discerr`,
  `B:sec6:martingale-vanishes`, `B:sec7:aux-tuple`, `B:sec:contres`, `B:thm:cont`). The constructor
  of `SolutionS` from a `PaperWeakSolution` and the two `E sup` bounds; its meaning is that of the
  structure above. Verdict: faithful with representation choices (as for `SolutionS`).
  <!-- def-review: APosteriori.SolutionS.mk ab0e744caaae92910000000000000000 by=claude-auditor -->
* `APosteriori.PaperSpec.sec6_continuous_wellposed` (`B:sec:contres`). For `n, m, d ≥ 1`, `T > 0`,
  jointly Borel coefficients with (A1), (A2), the full-rank `G` of (A3) and (A4) on the enlarged
  basis, there is a `ContinuousSolution` (= `SolutionSEnl`, the class 𝒮 with `E sup` bounds, `γ`
  existential), and any two solutions have indistinguishable `X`, `Y` on `[0, T]` and `Z`, `U`
  differences of zero energy. Matches "admits a unique solution Θ ∈ 𝒮" (lines 752–754); uniqueness
  is uniqueness in 𝒮 up to its identifications; `d ≥ 1` is printed in §2.1 (line 138). Witness
  `sec4_hypotheses` (linear benchmark, Gaussian ξ₀) is non-degenerate. Verdict: faithful with
  representation choices (uniqueness as indistinguishability/zero energy).
  <!-- spec-review: APosteriori.PaperSpec.sec6_continuous_wellposed ed839d34f480cba13c2db498323fe325 by=claude-auditor source=B:sec:contres@bf1f2be6f37ca0ecdecaccfba49f7f854b24e2fcf5fda12c493af9e438a07348 -->
* `APosteriori.contErr` (`B:def:Dc`). In `[0, ∞]`: `⨆_{i<N} ⨆_{t∈[t_i,t_{i+1}]}` `(E|X̂_i − X_t|² +
  E|Ŷ_i − Y_t|²) + E|X̂_N − X_T|² + E|Ŷ_N − Y_T|²` `+ Σ_i E∫_{[t_i,t_{i+1}]} (|Ẑ_i − Z_t|²_F + ‖Û_i
  − U_t‖²_{L²(ν)}) dt + Σ_c E|M̂_{c,N}|²`, for a candidate `Θ̂ ∈ HVecCand` (square-integrable,
  adapted, admissible orthogonal martingale, i.e. 𝒮_π) on the uniform grid `gridPt T N i = iT/N`.
  Every printed term of (5.1) is present with the printed norms (`zMat` Frobenius, `uFib` in `L²(ν;
  ℝᵐ)`); `E|M̂_N|²` is measured against 0 as line 766 says. Representation choices: `ℝ≥0∞` values
  via lower integrals, iterated `∫ω∫t` (Tonelli), closed cells (endpoint overlap null), `uFib` = 0
  off the square-integrable fibres. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.contErr 024df5d2d23de1e6bdee2f17fa8cabba by=claude-auditor source=B:def:Dc@b64987558e18729c48e05d921e05e27f9798ab281e1a255e17bf2debd0c6b234 -->
* `APosteriori.reg` (`B:def:Reg`). `regState + regIntegrand`: `⨆_{i<N} ⨆_{t∈[t_i,t_{i+1}]} (E|X_t −
  X_{t_i}|² + E|Y_t − Y_{t_i}|²)` plus `Σ_{i<N} E∫_{[t_i,t_{i+1}]} (|Z_s − Z̄_i|²_F + ‖U_s −
  Ū_i‖²_{L²(ν)}) ds`, in `[0, ∞]`, indexed by `N` (τ = T/N). Equal to (5.2) with `X̄_i = X_{t_i}`,
  `Ȳ_i = Y_{t_i}` (Definition 5.2). Verdict: faithful with representation choices (indexing by `N`;
  `ℝ≥0∞`).
  <!-- def-review: APosteriori.reg 0a10238a60cdd9b0ced41e21a8e1bfcb by=claude-auditor source=B:def:Reg@5eb65ae67dbdf8eca866c34ae24e6a3ee4f2d5f48c872879fd60ea414ba1e76d -->
* `APosteriori.PaperSpec.lem_regvanish` (`B:lem:regvanish`). For every enlarged basis, `n, m ≥ 1`,
  `T > 0`, jointly Borel coefficients with (A1), (A2) and every `ContinuousSolution` (class 𝒮,
  exactly the printed class: `SolutionS` carries the `E sup` bounds), `reg … N → 0` as `N → ∞`.
  Lemma 5.4: "any solution Θ ∈ 𝒮", "Reg(τ) → 0 as τ → 0" along the uniform grids. Joint Borel
  measurability is the standing §2.2 hypothesis. Witness `sec6_hypotheses`: the linear benchmark
  with a solution, non-degenerate. Verdict: faithful with representation choices (τ → 0 read as N →
  ∞ for τ = T/N).
  <!-- spec-review: APosteriori.PaperSpec.lem_regvanish ed839d34f480cba16462c58f8cd22690 by=claude-auditor source=B:lem:regvanish@70356520cb4cde579b8199c77e47083bd8f8e1a7449efba504d8d0a7b6c79472 -->
* `APosteriori.timeModulus` (`B:ass:reg`). `max` over `b, σ, h, f` of `⨆_{t,s∈[0,T], |t−s|≤τ} ⨆_{θ,
  μ} ‖ψ(t,θ,μ) − ψ(s,θ,μ)‖ / (1 + ‖toL2 θ‖ + W₂(μ, δ₀))` in `[0, ∞]`, with `toL2` the Hilbert
  product norm of §2.1, `w2H` its 2-Wasserstein distance and each ψ normed in its own space
  (Euclidean, Frobenius, `L²(ν; ℝⁿ)`). This is (5.3). Choices: `s, t` restricted to `[0, T]`, the
  coefficients' domain (§2.2); `ℝ≥0∞` values. The docstrings call it "Assumption 5.4" (the paper's
  (A5)); naming only. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.timeModulus fa573250bc01eba8de289b13f8d7408f by=claude-auditor source=B:ass:reg@778e017cc5b4c2b6d393c208b8952c95bce110f686ad164f23c5dc2c10f7a30e -->
* `APosteriori.CoeffTimeRegular` (`B:ass:reg`). `Tendsto (timeModulus T C) (𝓝[>] 0) (𝓝 0)`:
  "vanishes as τ → 0" of (A5), τ > 0. Verdict: faithful.
  <!-- def-review: APosteriori.CoeffTimeRegular df2048a86e88b77049f462a01ba2c7c8 by=claude-auditor source=B:ass:reg@778e017cc5b4c2b6d393c208b8952c95bce110f686ad164f23c5dc2c10f7a30e -->
* `APosteriori.PaperSpec.sec5_time_regular_reps` (`B:sec5:time-regular-reps`). For `n, m, d ≥ 1`, `T
  > 0`, jointly Borel coefficients with (A1)–(A5), `Convention31 … T N G L β₁ β₂ C` for every `N`,
  with the constants of (A2) and (A4) and no redefinition of `C`. This is lines 816–817 ("satisfy
  the Lipschitz and monotonicity inequalities at every grid node, as required by Convention 3.1");
  `d ≥ 1` is printed in §2.1. Witness: the time-independent linear benchmark, non-degenerate.
  Verdict: faithful with representation choices ("every grid node" read as the nodes at which
  Convention 3.1 asks the inequalities).
  <!-- spec-review: APosteriori.PaperSpec.sec5_time_regular_reps ed839d34f480cba1597c4b70ec585c90 by=claude-auditor source=B:sec5:time-regular-reps@14ad766c38bfbb5b7b9443729c8a52497ce0ed66978e1cb8063baa9cf97dfa1b -->
* `APosteriori.discErr` (`B:prop:discerr`). The real number `max_{k≤N} Σ_a E(X_a(t_k) − Xπ_{a,k})² +
  max_{k≤N} Σ_c E(Y_c(t_k) − Yπ_{c,k})²` `+ Σ_{i<N} τ (E|Z̄_i − Zπ_i|²_F + E‖Ū_i − Uπ_i‖²) + Σ_c
  E(Mπ_{c,N})²`: the printed left side of Proposition 5.5 term by term (`X̄_i = X_{t_i}`). Choice:
  Bochner integrals, harmless as all terms are square-integrable for a solution in 𝒮 and a tuple in
  𝒮_π. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.discErr 97f001d307a2d101dd544dcc6eb56894 by=claude-auditor -->
* `APosteriori.PaperSpec.prop_discerr` (`B:prop:discerr`). `∃ τ₀(L, T, ‖G‖, c_G, α, β₁, β₂, rank
  case)`, `∃ K(same, moment)`, for every basis, data with joint Borel, (A1)–(A5), solution in 𝒮: `τ₀
  > 0`, `K < ⊤`, and for every `N` with `T/N < τ₀` and every exact discrete solution (`IsScheme ∧
  Follows ∧` initial datum `ξ₀`), `ofReal(discErr) ≤ K (ω(T/N)² + Reg)`. Printed: "there are τ₀ > 0
  and C < ∞ such that, for every 0 < τ < τ₀" the LHS ≤ C(ω² + Reg). No added hypothesis; the
  constants are quantified first as functions of structural data and the solution moment, which is
  stronger than printed. Witness `sec6_hypotheses` non-degenerate. Verdict: faithful with
  representation choices (uniform constants; exact solution as the scheme predicates; `ℝ≥0∞`
  comparison).
  <!-- spec-review: APosteriori.PaperSpec.prop_discerr ed839d34f480cba132a5e7c9e3893f92 by=claude-auditor source=B:prop:discerr@1d8622f8d500b5cc22d66da5d178223a441499f430b929320fc1a3c8cb61aa8d -->
* `APosteriori.sampledTuple` (`B:sec7:aux-tuple`). `Θ̄_i(ω) = (X_{t_i}(ω), Y_{t_i}(ω), Z̄_i(ω),
  Ū_i(ω)) ∈ H` with `Z̄_i = zCell = τ⁻¹ E[∫_{t_i}^{t_{i+1}} Z | ℱ_{t_i}]` and `Ū_i = uCell`
  (`cellAvg` with `(b − a)⁻¹ = τ⁻¹`). This is Θ̄_i of line 840 built from Definition 5.2. Verdict:
  faithful.
  <!-- def-review: APosteriori.sampledTuple 3663911781d8edaf2c7b9d0f0f70a40b by=claude-auditor source=B:sec7:aux-tuple@94f804dbaf7a50f18225bcc83c9cc388b35ca63749d4d0f6ee4ec4685f72bd3e -->
* `APosteriori.sampledCand` (`B:sec7:aux-tuple`). The grid sampling as an element of 𝒮_π: `X a i =
  X_a(t_i)`, `Y c i = Y_c(t_i)`, integrands the cell averages (`sampledIntegrand`), `M = 0`, with
  the square-integrability and adaptedness fields discharged from the solution. This is Θ̄ = (X̄, Ȳ,
  Z̄, Ū, 0) of Definition 5.2 and "Hence Θ̄ ∈ 𝒮_π" (line 838), the latter by construction. Verdict:
  faithful with representation choices (the m backward integrand coordinates are packed into
  `ℝ^{m×d} ⊕₂ L²(ν; ℝᵐ)` through `integrandCoordEquiv`).
  <!-- def-review: APosteriori.sampledCand e1caf3e223d1a1dc3eb835069423bf0a by=claude-auditor source=B:sec7:aux-tuple@94f804dbaf7a50f18225bcc83c9cc388b35ca63749d4d0f6ee4ec4685f72bd3e -->
* `APosteriori.auxFwdStep` (`B:sec7:aux-tuple`). `τ b̄_{a,j} + I_j(σ̄, h̄)_{a,j}` with `b̄, σ̄, h̄`
  read at `(t_j, Θ̄_j, Law Θ̄_j)` (`evalB`, `evalS` of `sampledCand`) and `I_j` the grid-driver
  increment `σ̄ ΔW_j + ∫_E h̄ ΔÑ_j`: the forward increment of (5.4). Verdict: faithful.
  <!-- def-review: APosteriori.auxFwdStep ca93831a246dca8d14ef52c223df83b6 by=claude-auditor source=B:sec7:aux-tuple@94f804dbaf7a50f18225bcc83c9cc388b35ca63749d4d0f6ee4ec4685f72bd3e -->
* `APosteriori.auxBwdStep` (`B:sec7:aux-tuple`). `τ f̄_{c,j} − I_j(Z̄, Ū)_{c,j}`, entering `Ỹ_k =
  Ȳ_0 − Σ_{j<k}`; so `ΔỸ_j = −f̄_j τ + Z̄_j ΔW_j + ∫ Ū_j ΔÑ_j`, (5.4). Verdict: faithful (sign
  convention of the step).
  <!-- def-review: APosteriori.auxBwdStep 8cdb2eed8b69cc96a9272a7405bc3de0 by=claude-auditor source=B:sec7:aux-tuple@94f804dbaf7a50f18225bcc83c9cc388b35ca63749d4d0f6ee4ec4685f72bd3e -->
* `APosteriori.auxSampled` (`B:sec7:aux-tuple`). The candidate `X̃ = X̄_0 + cum(auxFwdStep)`, `Ỹ =
  Ȳ_0 − cum(auxBwdStep)`, integrands those of `sampledCand`, `M = 0`, defined when the coefficients
  along Θ̄ are square integrable (`EvalMemLp`). This is Θ̃ = (X̃, Ỹ, Z̄, Ū, 0) with `X̃_0 = X̄_0`,
  `Ỹ_0 = Ȳ_0` and (5.4), lines 853–862. Verdict: faithful with representation choices (the
  integrability premise).
  <!-- def-review: APosteriori.auxSampled 99d8076223e5269d0720d603e2c97f64 by=claude-auditor source=B:sec7:aux-tuple@94f804dbaf7a50f18225bcc83c9cc388b35ca63749d4d0f6ee4ec4685f72bd3e -->
* `APosteriori.PaperSpec.sec6_discrete_martingale_vanishes` (`B:sec6:martingale-vanishes`). Under
  the hypotheses of Proposition 5.5, `∀ ε > 0 ∃ N₀ ∀ N ≥ N₀` and every exact discrete solution on
  the grid `T/N`, `Σ_c E(Mπ_{c,N})² ≤ ε`. Lines 887–890: "E|Mπ_N|² ≤ C(ω² + Reg) → 0 as τ → 0"; the
  bound is the last summand of `prop_discerr`, the limit is stated here, uniformly over exact
  solutions (stronger). Witness: the sine benchmark with an exact solution of nonzero `M` beyond
  every `N₀`, non-degenerate. Verdict: faithful with representation choices (the bound conjunct
  carried by `prop_discerr`).
  <!-- spec-review: APosteriori.PaperSpec.sec6_discrete_martingale_vanishes ed839d34f480cba1f594d9d295f83aed by=claude-auditor source=B:sec6:martingale-vanishes@6415fe12c2af85847c6529d3b5335b263eb55527770c27e11f82889d90162537 -->
* `APosteriori.PaperSpec.thm_cont` (`B:thm:cont`). `∃ τ₀(structural)`, `∃ c, K(structural, moment)`
  with `τ₀ > 0`, `0 < c ≤ K < ⊤`, (extra) `ω(T/N)² + Reg(T/N) → 0` as `N → ∞`, and for `T/N < τ₀`
  and every `Θ̂ ∈ HVecCand` (𝒮_π): `c Eπ − K R ≤ Dc ≤ K (Eπ + R)` with `ℝ≥0∞` truncated subtraction
  = the printed positive part. Against Theorem 5.6 (lines 892–898): the hypotheses are exactly
  (A1)–(A5) plus the standing joint Borel measurability (no Convention 3.1, as printed); `0 < c ≤ C
  < ∞`, `τ₀ > 0`, both bounds of (5.5) and the quantifier over 𝒮_π are present; constants quantified
  first (stronger). The vanishing-remainder conjunct is not printed in Theorem 5.6; it is the claim
  of the citing text (abstract line 27; §1.2(B) line 114, "The discretisation term vanishes under
  coefficient time regularity"), true by (A5) and Lemma 5.4. Witness `sec6_hypotheses`
  non-degenerate. Verdict: broader (the vanishing conjunct; dropping it gives the printed theorem),
  with representation choices (uniform constants; positive part as truncated subtraction).
  <!-- spec-review: APosteriori.PaperSpec.thm_cont ed839d34f480cba1bc0b6f5034ece1ba by=claude-auditor source=B:thm:cont@bb42a91a8bd50eb0d47d084e7397e39efb837d8b1eb61f799413db5f93b97fc1 -->
* `APosteriori.PaperSpec.rem_cont_rate` (`B:thm:cont`). With `τ₀, c, K` as in `thm_cont` (the
  two-sided bound restated) and a rate constant `Kr(structural, moment, K_ω, K_R)`: for all `K_ω,
  K_R ≥ 0`, `δ > 0` with `ω(τ) ≤ K_ω τ^{1/2}` on `(0, δ)` and `Reg(T/N) ≤ K_R T/N` on grids `T/N <
  δ`, `c ≤ Kr < ⊤` and on grids `T/N < min(τ₀, δ)`: `c Eπ − Kr τ ≤ Dc ≤ Kr (Eπ + τ)`. Lines 899–907:
  the O(·) hypotheses (∃ constant and range, quantified universally here), "after increasing C and
  decreasing τ₀" (`Kr ≥ c`, `min(τ₀, δ)`), same `c`. `Kr` not depending on `δ` is stronger and true
  (`R ≤ (K_ω² + K_R)τ`). Witness: benchmark with `K_ω = 0` and a `K_R` from Proposition 6.1, the
  paper's own instance (ω ≡ 0). Verdict: faithful with representation choices (`Reg = O(τ)` on grid
  values; explicit rate constants).
  <!-- spec-review: APosteriori.PaperSpec.rem_cont_rate ed839d34f480cba1b0360d557dcffc22 by=claude-auditor source=B:thm:cont@bb42a91a8bd50eb0d47d084e7397e39efb837d8b1eb61f799413db5f93b97fc1 -->
* `APosteriori.PaperSpec.lem_freezing_error` (`B:lem:freezing-error`). `∃ K(L, T, moment)`, for
  joint Borel, (A1), (A2) and a solution in `SolutionSEnl` (class 𝒮): `K < ⊤` and for every `N` with
  `ω(T/N) < ⊤`: `freezeSum ≤ K (ω² + Reg)` ((B.2): `freezeSq` has `b, σ, f` at `(s, Θ_s, μ_s)` and
  `h` at `(s, Θ⁻_s, μ⁻_s)` minus the values at `(t_i, Θ̄_i, μ̄_i)`, integrated over each cell and
  summed), and the coefficients along Θ̄ are square integrable with `ofReal(Dπ(Θ̄, Θ̃)) ≤ K (ω² +
  Reg)`; since Θ̃ shares `Z̄, Ū` and `M = 0` with Θ̄, `Dπ(Θ̄, Θ̃)` is exactly the two maxima of
  (B.3). Witness: benchmark plus an indicator time drift, failing (A5) with `ω ≤ 1`: exactly the
  regime the lemma (ω(τ) < ∞, no (A5)) is for. Verdict: faithful with representation choices (B.3
  through `Dpi`; the added, true, `EvalMemLp` conjunct that makes Θ̃ defined; closed cells).
  <!-- spec-review: APosteriori.PaperSpec.lem_freezing_error ed839d34f480cba19f4664fd371e48fc by=claude-auditor source=B:lem:freezing-error@e1558eca879574ee960eeaf2461fcaa16ea417f91cc0fc72425aab9a0d13c372 -->

## Not accepted

* `APosteriori.PaperSpec.def_reg_projection` (`B:def:grid-sampling`). The proposition itself reads
  correctly: for a Hilbert-valued, jointly strongly measurable `V` of finite energy on `[a, b]`, `a
  < b`, the conditional cell average is `ℱ_a`-measurable, in `L²`, and for every `ℱ_a`-measurable `A
  ∈ L²`, `err A = (b − a) E|A − V̄|² + err V̄`, so `V̄` minimises and is the unique minimiser a.e.:
  the orthogonal projection in `L²(dt ⊗ dP)` onto the `ℱ_a`-measurable time constants (lines
  779–780, as a generic instance). The witness does not meet the review requirement:
  `def_reg_projection_hypotheses` is the zero process `V ≡ 0 : Unit → ℝ → ℝ` on the one-point space
  with `Measure.dirac ()`, `H = ℝ`, cell `[0, 1]`, and no filtration at all. It is not an instance
  the manuscript intends (`V = Z` in `ℝ^{m×d}` or `V = U` in `L²(ν; ℝᵐ)` of a solution in 𝒮, `ℱ` the
  enlarged filtration, cell `[t_i, t_{i+1}]`). Fix: a witness at `zMat Z` / `uFib ν U` of the
  `sec6_hypotheses` solution (the hypotheses hold by `stronglyMeasurable_zMat_of_tuple`,
  `stronglyMeasurable_uFib_of_tuple` and the energy bounds).
