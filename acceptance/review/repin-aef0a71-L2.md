# Author readings at aef0a71f: Appendix C, Appendix D (Remark D.2) and the split scoring of §6.2

Readings by the session that wrote or restated the statements (`by=claude-author`), not
independent reviews. Line numbers are of `manuscript/paper/appendices.tex` (app) and `body.tex`
(body) at `aef0a71f`. The terms read are those at commit `a8823a6` of `repin-aef0a71`. In
Appendix D the Lean benchmark parameters named `β₁, β₂` (`correctedFullTupleCoeffs`,
`fulllawDissipation`) are the printed `κ_F, κ_B`.

The markers of `rem_lawplugin` (retired: the remark no longer goes through Proposition C.1),
`sec8_split_condindep` (retired: independence across scoring paths is no longer printed),
`app_exact_eff_shifts` (its entry is retired; the files are deleted) and of
`rem_fulllaw_dissipation_spectrum` at its earlier hash are retired in place in `B.md` and
`rereads.md`.

## Definitions of the statistic plug-in (`APosteriori/HVecStatPlugIn.lean`)

App 944–950: "Fix `Θ̂ ∈ 𝒮_π` and a deterministic statistic path `s = ((s_i)_{i<N}, s_N)` … Write
`Eπ^plug(s)` for (3.12) with `b̃, f̃` evaluated at `s_i` and `g̃` at `s_N`, and set
`ε_stat(s) := max{max_{i<N} |s_i − S_i(μ̂_i)|, |s_N − S_N(Law(X̂_N))|}`"; body 1423–1425: "for
scoring we take `M̂ ≡ 0`".

* `HVecCand.resXStat C T bt s i a = X_{a,i+1} − X_{a,0} − Σ_{j≤i}(τ b̃(t_j, Θ_j, s_j)_a +
  I_j((σ, h)(t_j, Θ_j, Law Θ_j))_a)`: the forward cumulative residual (3.11) with `b̃` at `s_j`;
  `(σ, h)` is read at the candidate's own laws, which is the printed object because Corollary C.2
  takes `σ, h` law-free (every proposition using it has that hypothesis, at the nodes).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resXStat 61ea4aeec3bda10fd969ff96a6cc2915 by=claude-author -->
* `HVecCand.resYStat T ft s i c = Y_{c,i+1} − Y_{c,0} + Σ_{j≤i}(τ f̃(t_j, Θ_j, s_j)_c − I_j(Z_{c,j}))
  − M_{c,i+1}`, with `I_j(Z_{c,j})` the stochastic increment of the integrand pair `(Z, U)` of
  coordinate `c`: the backward cumulative residual (3.11) with `f̃` at `s_j` and its term
  `−M_{i+1}`; at a candidate with `M ≡ 0` it is the residual "for scoring we take `M̂ ≡ 0`" uses.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resYStat 9333b2827552b53647dc6ec876e049f3 by=claude-author source=B:sec3:zero-M-scoring@36b2e7f3a4b0033657906657bafbac258bf3953a92c21324142dfccc4012259d -->
* `HVecCand.EpiStat C T bt ft gt s sN ξ₀ = Σ_a E|X_{a,0} − ξ_{0,a}|² + Σ_c E|Y_{c,N} −
  g̃(X_N, s_N)_c|² + max_i Σ_a E|resXStat_{i,a}|² + max_i Σ_c E|resYStat_{i,c}|²`: (3.12) with the
  Euclidean norms written as coordinate sums inside each expectation and each maximum over
  `i < N`, `b̃, f̃` at `s_i`, `g̃` at `s_N`. Read: `Eπ^plug(s)`. Integrals of non-integrable
  functions are `0` in Lean; every proposition that compares values assumes square integrability
  (see Corollary C.2).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.EpiStat 3d9fa43f52538dfe5fec7e3812afc80a by=claude-author source=B:sec3:zero-M-scoring@36b2e7f3a4b0033657906657bafbac258bf3953a92c21324142dfccc4012259d -->
* `HVecCand.statGap s sN S SN = max(max_i ‖s_i − S_i(lawFlow i)‖, ‖s_N − S_N(lawTerm)‖)`, with
  `lawFlow i = Law Θ_i = μ̂_i` and `lawTerm = Law X_N`: `ε_stat(s)`, the norms Euclidean when the
  statistic spaces are `EuclideanSpace ℝ (Fin q)`, as in every proposition here.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.statGap 39235c9d27686fc493ea483172127ac8 by=claude-author -->
* `StatFactor C T N S SN bt ft gt Kb Kf Kg`: at every node `t_i = gridPt T N i`,
  `b = b̃(t_i, θ, S_i(μ))`, `f = f̃(t_i, θ, S_i(μ))`, `g(x, ρ) = g̃(x, S_N(ρ))` (app 932–935),
  `‖b̃(t_i, θ, s) − b̃(t_i, θ, s')‖ ≤ K_b ‖s − s'‖` and likewise `f̃` (`K_f`), `g̃` (`K_g`)
  (app 937–942), and `θ ↦ b̃(t_i, θ, s)`, `θ ↦ f̃(t_i, θ, s)`, `x ↦ g̃(x, s)` measurable for every
  `s`. The measurability fields are not printed; they are what makes `Eπ^plug(s)` defined at a
  statistic outside the range of `S_i, S_N`, and a reader grants them (the printed maps are
  continuous). The factorisation and the bounds are required at the nodes only (the scheme reads
  the coefficients there), which broadens the corollary.
  <!-- def-review: APosteriori.CoupledFBSDEJ.StatFactor ff6f8af0cc3309ef0000000000000000 by=claude-author -->
  <!-- def-review: APosteriori.CoupledFBSDEJ.StatFactor.mk 5e6f11ecf8fc233e0000000000000000 by=claude-author -->

## Corollary C.2: `cor_statbridge_own`, `cor_statbridge` (`B:cor:statbridge`)

App 927–957. Hypotheses, as printed: the factorisation through `S_i : P₂(H) → ℝ^q` and
`S_N : P₂(ℝⁿ) → ℝ^{q_N}` with the Lipschitz bounds in the Euclidean norm (`StatFactor` with
`EuclideanSpace ℝ (Fin q)`, `EuclideanSpace ℝ (Fin qN)`, `q, qN` free); "`σ` and `h` do not depend on
the law" (law-freeness at the nodes, two hypotheses); "Fix `Θ̂ ∈ 𝒮_π`" (`HVecCand` on the grid
drivers of the enlarged basis, uniform grid `τ = T/N`); "a deterministic statistic path `s`"
(`s : Fin N → ℝ^q`, `sN : ℝ^{q_N}`, quantified after `Θ`). Standing: joint Borel measurability
(§2.2). The initial datum `ξ₀` of `r_0^X` is any random vector.

* `cor_statbridge_own`: "`Eπ^plug(s) = Eπ` at the own statistic path" (app 951–952) is
  `EpiStat … (fun i => S i (lawFlow i)) (SN lawTerm) ξ₀ = Epi C T ξ₀`. No finiteness is needed.
  <!-- spec-review: APosteriori.PaperSpec.cor_statbridge_own ed839d34f480cba1e2161f0dcf3317c6 by=claude-author source=B:cor:statbridge@a2589321456e06d7096008f377ca029ab96cb48c9947485812e721220f65f096 -->
* `cor_statbridge`: the bound (app 953–956) with the printed constant
  `√(T²K_b² + T²K_f² + K_g²)` times `statGap`. Implicit hypothesis made explicit: the coefficients
  read at the candidate's own laws are square integrable (`EvalMemLp`, `MemLp evalG`), the
  reading of Proposition C.1 (`prop_lawbridge`). The corollary assumes no growth condition, and
  without one the display can be `∞ − ∞` (law-free `b̃(t, θ, s) = x³`, Gaussian `X̂`, all `K = 0`:
  `Eπ = Eπ^plug = ∞`); the printed difference of square roots presupposes finite values, and
  under the Lipschitz bound in `s` finiteness of `Eπ` gives that of `Eπ^plug(s)`. It narrows the
  claim only to candidates whose estimator is finite, which is what the display means. Witness
  `cor_statbridge_hypotheses`: the linear benchmark of §6.1.1 (instance of `sec4_hypotheses`)
  with `S_i = m_X`, `S_N = 𝔟`, every hypothesis, and a candidate on every fine grid.
  <!-- spec-review: APosteriori.PaperSpec.cor_statbridge ed839d34f480cba1aeca9c43c5005296 by=claude-author source=B:cor:statbridge@a2589321456e06d7096008f377ca029ab96cb48c9947485812e721220f65f096 -->

## Remark C.3: `rem_lawplugin_stat` (`B:rem:lawplugin`)

App 997–1012: "Set `K_A := (T²K_b² + T²K_f² + K_g²)^{1/2} ε_stat`. Corollary C.2 gives
`√Eπ ≥ (√Eπ^plug − K_A)₊`, `√Eπ ≤ √Eπ^plug + K_A`, and efficiency … and reliability … of
Theorem 4.1, on grids satisfying the reliability restriction, then give
`C_eff⁻¹(√Eπ^plug − K_A)₊² ≤ Dπ ≤ C_rel(√Eπ^plug + K_A)²`". The proposition takes the constants of
Theorem 4.1 as given: for every `C_eff, K', τ₀, C_rel` with which the body of `thm_discrete`
holds (its current form, `C_rel` and `τ₀` functions of `L, T, ‖G‖, c_G, α, β₁, β₂`), on the
enlarged basis, under §2.2 and (A1)–(A4), Convention 3.1 at `N`, `0 < T/N < τ₀` (the reliability
restriction), an exact discrete solution `Θπ` with initial value `ξ₀`, the hypotheses of
Corollary C.2 (the remark uses `K_b, K_f, K_g` without restating them; implicit, granted), a
candidate with square-integrable coefficients (implicit, as in Corollary C.2) and every
deterministic statistic path `s^A`: both square-root displays and the two-sided bound, with
`K_A = √(…) · statGap s^A`, `(·)₊ = max(·, 0)`, `Dπ = Θ.Dpi Θπ.cand`. "`ε_stat` is measured
against the approximation's own statistics on this evaluation space" is `statGap` at the laws
of `Θ`. The randomness of `s^A` (fixed after conditioning, app 990–993) is the convention of
`rem_lawplugin_sample_split`; the proposition is for every deterministic path. Witness
`rem_lawplugin_stat_hypotheses`: `thm_discrete` holds (so `τ₀ > 0` and the grid condition holds
for large `N`), and the linear benchmark meets every other hypothesis on every grid `N ≥ N₀`.
<!-- spec-review: APosteriori.PaperSpec.rem_lawplugin_stat ed839d34f480cba1ecc5571aafa06a7a by=claude-author source=B:rem:lawplugin@e66bd335ac90f9a4eb8fa0f9c0fdf91c94d116146d7b3434130f9c1ec2d45074 -->

## The benchmarks of the solver studies: `app_statbridge_benchmarks`

App 985–987: "In the reported solver studies, the law dependence factors through the nodewise
mean of `X`, and additionally that of `Y` in the inventory driver; the displayed coefficients are
globally Lipschitz in these statistics"; body 1412–1414: "Corollary C.2 relates the plug-in score
`Eπ^plug(s^A)` to the own-law estimator `Eπ`", which applies the corollary to these
coefficients. The proposition: for the linear benchmark (`benchCoeffs`, every `n, m, d`, `G`,
parameters, mark measure), the nonlinear-mean benchmark (`nonlinMeanCoeffs`, finite `ν`, every
`λ`) with `S_i(μ) = m_X(μ)` and `S_N = 𝔟`, and the inventory benchmark at `n = 1` (printed scalar,
app 1137) with `S_i(μ) = (m_X(μ), m_Y(μ)) ∈ ℝ²` (the Euclidean norm of the pair) and `S_N = 𝔟`,
there are `b̃, f̃, g̃, K_b, K_f, K_g` with `StatFactor` on every grid, and `σ`, `h` take the same
value under any two laws at every time. "Globally Lipschitz" is the existence of the constants
(the proof gives them; the paper prints none). The σ-finiteness and countable generation of the
mark space are the standing setting of §2.1. Witness: the instance hypotheses hold at `δ₀` on `ℝ`.
For `B:sec:deepsolver` the clause is the part of the cited application that concerns the
coefficients; the other hypothesis, `Θ̂ ∈ 𝒮_π`, is `sec8_split_rollout(_c1)` below.
<!-- spec-review: APosteriori.PaperSpec.app_statbridge_benchmarks ed839d34f480cba185ab9cc51ba9dc6c by=claude-author source=B:app:statbridge-benchmarks@c4ae81c0d95da1bc8da0675aefe5814b5627039f5591fe8042b8169cde2b35f6 source=B:sec:deepsolver@8686b118418a270d43d4f5d433c161c8450a1effd59b82ab3cecaffc55e11279 -->

## §6.2: `sec8_split_plugin_stat`, and the scope decision on the rollout clauses (`B:sec:deepsolver`)

Body 1404–1408: "We freeze these estimates as the statistic path `s^A` … The same frozen path
`s^A` is used both to propagate these trajectories and to evaluate their residuals. Thus the batch
estimates `Eπ^plug(s^A)`". The clauses `sec8_split_forward`, `sec8_split_rollout(_c1)` read the
frozen inputs as a law flow `ϱ`. `sec8_split_plugin_stat` states the link: on the enlarged basis,
for coefficients factoring through statistics into `ℝ^q, ℝ^{q_N}` at the nodes and `σ, h`
law-free at the nodes, for every candidate, `ξ₀`, `ϱ` and `ρ`,
`EpiPlug C T ξ₀ ϱ ρ = EpiStat C T bt ft gt (S ∘ ϱ) (S_N ρ) ξ₀`. So the frozen-law reading is the
printed statistic-path score at `s^A` whenever `ϱ_i` has the statistics `s^A_i` (a Dirac at the
node point with those coordinates is one such law); the Lipschitz bounds are not needed for the
identity. Witness `sec8_split_plugin_stat_hypotheses`: the linear benchmark factors through
`m_X` and `𝔟` with `σ, h` law-free.
<!-- spec-review: APosteriori.PaperSpec.sec8_split_plugin_stat ed839d34f480cba19220ee327a1dad4e by=claude-author source=B:sec:deepsolver@8686b118418a270d43d4f5d433c161c8450a1effd59b82ab3cecaffc55e11279 -->

Scope decision on `sec8_split_rollout` and `sec8_split_rollout_c1`: the sentence they read at
`3d0a2127` ("Theorem 4.1 applies to their own-law estimator") is gone. They are kept, renamed, as
the presupposition of the printed application of Corollary C.2 to the solver tuple (body
1412–1414 with app 944 "Fix `Θ̂ ∈ 𝒮_π`"): the tuple built by the forward recursion with
`M̂ ≡ 0` (body 1424–1425) lies in `𝒮_π`. That membership and the growth hypotheses are unprinted;
the clauses state it under linear growth at the frozen law (`sec8_split_rollout`), and under
(A2) at the nodes with (A6) (`sec8_split_rollout_c1`). They propagate at a law flow; with `σ, h`
law-free and `b` factoring through statistics (`app_statbridge_benchmarks`), the propagation at
`s^A` is the instance noted above. The terms are unchanged since their last readings.
<!-- spec-review: APosteriori.PaperSpec.sec8_split_rollout ed839d34f480cba1c4f601a60c82fdc0 by=claude-author source=B:sec:deepsolver@8686b118418a270d43d4f5d433c161c8450a1effd59b82ab3cecaffc55e11279 -->
<!-- spec-review: APosteriori.PaperSpec.sec8_split_rollout_c1 ed839d34f480cba1cb928b154df7ac19 by=claude-author source=B:sec:deepsolver@8686b118418a270d43d4f5d433c161c8450a1effd59b82ab3cecaffc55e11279 -->

Body 1411–1412: "Conditional on the trained parameters and the pilot statistics `s^A`, all laws
and expectations refer to the fresh evaluation trajectories": a convention fixing the space on
which expectations are taken; batch `B` is "generated from initial data and driving noise
independent of the training and pilot data" (body 1405–1406). `rem_lawplugin_sample_split`
states it: for independent `θ ~ Q` (here the trained parameters and `s^A`) and `x ~ P` (the
evaluation noise), `E[F(θ, x) | θ] = ∫ F(θ, x) dP(x)` on the product space. Representation: the
product space is the canonical form of independence; broader in `F`. `sec8_split_condindep`
(independence across scoring paths) is no longer printed and is retired.
<!-- spec-review: APosteriori.PaperSpec.rem_lawplugin_sample_split ed839d34f480cba183f486fee2ee9818 by=claude-author source=B:sec:deepsolver@8686b118418a270d43d4f5d433c161c8450a1effd59b82ab3cecaffc55e11279 -->

## Remark D.2: `rem_fulllaw_pairing`, `rem_fulllaw_assumption25`, `rem_fulllaw_dissipation_spectrum`

* `rem_fulllaw_dissipation_spectrum` (restated). App 1417–1422: "the spectrum of `M` is
  `{1, 1, (38 − √17)/40, (38 + √17)/40}`. Thus `λ_min(M) = (38 − √17)/40 ≥ 0.84`". The term: the
  characteristic polynomial of `fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06` is
  `(X − 1)²(X − λ₋)(X − λ₊)` (the spectrum with multiplicity), and `0.84 ≤ λ₋`. The ten-decimal
  value and `λ₋ < 0.85` of the earlier term are not printed and are dropped. `λ_min = λ₋` is
  `rem_fulllaw_dissipation_min_corr`. For `B:macros:mono` and `B:macros:fulllaw` the term states
  the printed weights and the bound `0.84`; the reading "0.84 ≤ λ₋ < 0.85" of the
  `B:macros:mono` note is no longer the term (only `0.84 ≤ λ₋`).
  <!-- spec-review: APosteriori.PaperSpec.rem_fulllaw_dissipation_spectrum ed839d34f480cba18da6f725f1720222 by=claude-author source=B:rem:fulllaw-dissipation@a635c084a9686000f7e1465d620dc313755028bc79b8485be7f74037eb60002a source=B:macros:mono@49179d8fcbd4953bd59db4ac762b4d991d6503d928e2fda1a25c1ae3b329847a source=B:macros:fulllaw@179fdc2f393bef515c1d09d2ef90751ab0c364abce77f1f2866e498b4f2ee022 -->
* `rem_fulllaw_pairing`. App 1423–1432: "For any two diagonal inputs,
  `E[δb δY + δσ δZ + δh δU − δf δX] = −E‖δΘ − v‖²_H − vᵀMv ≤ −λ_min(M) E‖δΘ‖²_H`", in the
  context "For the parameters of Section 6.1.2, `κ_F = κ_B = ν(E) = c_G = 1` and
  `(λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06)`" (app 1417–1419); `v` is the vector of
  component means (app 1391). The term, at those parameters (`correctedFullTupleCoeffs ν 1 1 0.15
  0.10 0.08 0.06 σ₀ h₀`, `G = 1`): for every probability space, finite `ν` with `ν(E) = 1`, floors
  `σ₀, h₀`, time `t` and square-integrable `Θ, Θ'` read at their own laws (two diagonal inputs,
  Definition 2.1), with `x, y, z = E δX, E δY, E δZ` and `w = ν(E)⁻¹ ∫_E E δU dν`,
  `v = (x, y, z, w)`: the expected pairing (written with inner products, `δψ` the coefficient
  differences at `(Θ, Law Θ)`, `(Θ', Law Θ')`) equals `−E(|δX − x|² + |δY − y|² + |δZ − z|² +
  ‖δU − w·1‖²_{L²(ν)}) − v ⬝ (M v)`, and for the least element `λ` of the spectrum of `M` it is at
  most `−λ E(|δX|² + |δY|² + |δZ|² + ‖δU‖²)`. Readings recorded: `δU`'s mean component
  `\overline{δU}` is the `ν`-average of `E δU` (the only reading under which `vᵀMv` is defined),
  and `v` as an element of `H` has `U`-component the constant `w`; `‖·‖_H` is the Hilbert norm,
  written as the coordinate sum (Lean's norm on `TupleH` is the maximum of the channel norms). The
  identity holds only at `κ_F = κ_B = c_G = 1`, which is where it is printed.
  Witness `rem_fulllaw_hypotheses`: `ν = δ_∗` on the one-point space, `Θ = Θ' = 0`.
  <!-- spec-review: APosteriori.PaperSpec.rem_fulllaw_pairing ed839d34f480cba1649f4278ba4f8612 by=claude-author source=B:rem:fulllaw-dissipation@a635c084a9686000f7e1465d620dc313755028bc79b8485be7f74037eb60002a -->
* `rem_fulllaw_assumption25`. App 1433–1437: "Since `g(x, ρ) = x`, Assumption (A4) therefore holds
  with the choice `α = 1`, `β₁ = β₂ = 0.84`". The term: over every filtered probability space,
  horizon `T`, finite `ν` with `ν(E) = 1` and floors, `Assumption25 ℱ P T 1 1 0.84 0.84` for the
  benchmark at the parameters of §6.1.2. Exactly the printed constants.
  <!-- spec-review: APosteriori.PaperSpec.rem_fulllaw_assumption25 ed839d34f480cba181fc796400cd848e by=claude-author source=B:rem:fulllaw-dissipation@a635c084a9686000f7e1465d620dc313755028bc79b8485be7f74037eb60002a -->
