# Author readings at aef0a71f: T5 (§6.2, body.tex 1395–1894) and T6 (§7, body.tex 1895–2278)

Readings by the session that wrote the statements (`by=claude-author`), not independent reviews.
Line numbers are of `manuscript/paper/body.tex` at `aef0a71f` unless marked `app`
(`appendices.tex`). Lean terms were read at commit `6ca8bf1` (none of the files read is modified
in the working tree). τ = T/N; "the s^A instance" below means: for a deterministic statistic path
s^A = ((s^A_i)_{i<N}, s^A_N), the law flow ϱ^A_i := P2.dirac of the node point with state
coordinate s^A_i (inventory: state s^A_{X,i}, value s^A_{Y,i}), zero integrands, and
ρ^A := P2.dirac s^A_N; `tupleMean (P2.dirac a) = a`, so ϱ^A_i has the statistics s^A_i.

* `APosteriori.PaperSpec.sec8_split_forward` (`B:sec:deepsolver`). Passage: the pilot estimates are
  frozen "as the statistic path s^A" (1404–1405); "The same frozen path s^A is used both to
  propagate these trajectories and to evaluate their residuals. Thus the batch estimates
  Eπ^plug(s^A)" (1407–1408); "Because the same frozen pilot statistics are used to propagate X̂ and
  to evaluate the forward coefficients, C_i^X ≡ 0 analytically under this protocol ... The imposed
  initial condition also gives r_0^X = 0. Hence Eπ^plug = max_{i<N} E|C_i^Y|² + E|r_T^Y|²"
  (1416–1421, now a display). Eπ^plug(s) is (3.12) with b̃, f̃ at s_i and g̃ at s_N, σ and h
  law-free (Corollary C.2, app 927–946). The proposition: on the grid drivers of the enlarged
  filtration of any Lévy driver (σ-finite ν on a countably generated E, 𝒢₀ independent of the
  driver), T/N > 0, for all coefficients C, law flows ϱ ∈ P₂(H)^N, terminal laws ρ, initial data ξ₀
  and candidates Θ (`HVecCand`, i.e. Θ ∈ 𝒮_π) with X₀ = ξ₀ a.s. and X_{i+1} = X_i + τ b(t_i, Θ_i,
  ϱ_i) + I_i (σ, h)(t_i, Θ_i, ϱ_i) a.s. at every step: `resXAt` C T ϱ i a = 0 a.s. for every i, a,
  and `EpiPlug` C T ξ₀ ϱ ρ = Σ_c E|Y_{c,N} − g(X_N, ρ)_c|² + max_i Σ_c E|C^Y_{c,i} (ϱ)|². The
  unfolded definitions (`HVecPlugInBridge.lean`) are (3.10)–(3.12) with every interior coefficient
  read at ϱ_i and the terminal datum at ρ, the four summands of (3.12) in order. Relation to the
  frozen statistic path: the proposition reads the plug-in at a frozen law flow, the text at a
  frozen statistic path. The printed claim is the s^A instance: by `sec8_split_statistics` the
  coefficients of the three solver benchmarks at ϱ^A_i are those at any law with the statistics
  s^A_i, so b̃(t, θ, s) := b(t, θ, δ_s) (and f̃, g̃ likewise) is the factorisation of Corollary C.2,
  the hypothesis "X propagated at ϱ^A" is the printed propagation at s^A, and, σ and h being
  law-free in `benchCoeffs`, `nonlinMeanCoeffs` and `inventoryCoeffs` (checked in their
  definitions), EpiPlug(ϱ^A, ρ^A) is Eπ^plug(s^A) term by term (the implementation records this as
  `HVecCand.EpiPlug_eq_EpiStat`, which is not part of the proposition). s^A is deterministic in the
  proposition, as in Corollary C.2 ("a deterministic statistic path s, fixed on the probability
  space that carries Θ̂", app 944–945) and Remark C.3 ("Fix a realisation of the training and
  independent pilot data", app 990). Representation choices: any law flow and terminal law stand for
  the frozen input, the statistic path entering through the s^A instance; r_0^X = 0 is carried by
  the identity (the initial summand drops out) rather than stated apart; squared norms are
  coordinate sums; "appears numerically only at round-off level" is a numerical output. Broader than
  printed (any coefficients, law flow and candidate obeying the recursion). Witness
  `sec8_split_forward_hypotheses` (an exact solution of the scalar benchmark at its own law flow),
  as recorded at earlier readings. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_split_forward ed839d34f480cba10488c94785666d5f by=claude-author source=B:sec:deepsolver@8686b118418a270d43d4f5d433c161c8450a1effd59b82ab3cecaffc55e11279 -->

* `APosteriori.PaperSpec.sec8_split_statistics` (`B:sec:deepsolver`). Passage: "the pilot batch
  estimates E[X] in the neural studies of the linear and nonlinear-mean benchmarks and in the
  Picard/LSMC study. In the inventory study, batch A estimates both E[X] and E[Y]. We freeze these
  estimates as the statistic path s^A" (1402–1405), and s^A alone is "used both to propagate these
  trajectories and to evaluate their residuals" (1406–1407); in support, "the pilot freezes both
  E[X] and E[Y], the latter being required by the backward coefficient −ā E[Y_t]" (1625–1626) and
  "In the reported solver studies, the law dependence factors through the nodewise mean of X, and
  additionally that of Y in the inventory driver" (app 985–986). The Picard/LSMC study is on the
  linear benchmark (1534). The proposition has three conjuncts. (i) For `benchCoeffs ν G ā c̄ Ḡ β₁
  β₂ σ₀ h₀` at every ν, G ∈ ℝ^{m×n} and parameters: b, σ, h, f take the same value at every t, θ
  under two laws μ, μ' on H with the same state mean, and g the same value at every x under two
  terminal laws with the same barycentre. (ii) The same for `nonlinMeanCoeffs ν λ` at every finite ν
  and every λ (b = 0.2m − y, σ = 0.5 − z, h = 0.5 − u, f = x + 0.2m + λ tanh(m/0.5), g = x + 0.2m:
  the printed coefficients of 1501–1502 through `benchMeanCoeffs` at G = 1, ā = c̄ = Ḡ = 1/5, β₁ =
  β₂ = 1, σ₀ = h₀ = 1/2). (iii) For `inventoryCoeffs` at every ν and parameters, the same under two
  interior laws with the same state mean and the same value mean (the definition is the displayed
  system of 1580–1582). Relation to the frozen statistic path: this is what freezing the path s^A
  presupposes and the sentence "s^A is used ... to evaluate their residuals" asserts, namely that
  the plug-in coefficients are functions of the statistics; with it, b̃(t, θ, s) := b(t, θ, δ_s) is
  a factorisation b = b̃(·, ·, S(μ)) through the mean S (any point of ℝⁿ, resp. ℝⁿ × ℝⁿ, is the mean
  of a Dirac law), which is how the law-flow propositions of this entry are read at s^A.
  Representation choices: "depends only on the statistic" as invariance under laws with equal
  statistics; the terminal statistic is the barycentre of the terminal law; for the inventory the
  interior invariance is stated under equality of both means jointly (b reads only the state mean, f
  both), which is what freezing (E[X], E[Y]) needs; parameters general (the printed models are
  instances). The proposition does not state that σ and h are law-free, which Corollary C.2 also
  requires; that is true by the definitions and belongs to the new clause of this entry. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_split_statistics ed839d34f480cba119ae7d134e3c2de2 by=claude-author source=B:sec:deepsolver@8686b118418a270d43d4f5d433c161c8450a1effd59b82ab3cecaffc55e11279 -->

* `APosteriori.CoupledFBSDEJ.HVecCand.resYAt` (`B:sec3:zero-M-scoring`). Passage: "The neural and
  Picard/LSMC solvers fit only (Ŷ, Ẑ, Û). The forward component X̂ is generated by the forward
  recursion, and for scoring we take M̂ ≡ 0" (1423–1425); the score is Eπ^plug(s^A) (1408), with
  C_i^Y of (3.11) (543): Ŷ_{i+1} − Ŷ_0 + Σ_{j≤i}(f̂_jτ − Ẑ_jΔW_j − ∫Û_jΔÑ_j) − M̂_{i+1}. The
  definition: for a candidate Θ, coefficients C, horizon T and a law flow ϱ, `resYAt` ϱ i c ω =
  Y_{c,i+1}(ω) − Y_{c,0}(ω) + cum(j ↦ τ f(t_j, Θ_j(ω), ϱ_j)_c − I_j(Z_{c·,j}, U_{c,j})(ω))_{i+1} −
  M_{c,i+1}(ω), `cum F (i+1)` = Σ_{j≤i} F_j, I_j the realised L² increment of the grid driver (ZΔW +
  ∫UΔÑ for an adapted square-integrable integrand), Θ_j = (X_j, Y_j, Z_j, U_j). This is (3.11) on
  coordinate c with the driver read at ϱ_j, the plug-in residual of Proposition C.1 (app 863–866).
  The convention "for scoring we take M̂ ≡ 0" is this residual at a candidate whose martingale is
  zero (the term −M_{i+1} vanishes), so the remaining backward variation is in C^Y. Relation to the
  statistic path: at the s^A instance f(t_j, θ, ϱ^A_j) = f̃(t_j, θ, s^A_j) for the solver benchmarks
  (`sec8_split_statistics`), so `resYAt` ϱ^A is the residual of Eπ^plug(s^A); the implementation's
  `HVecCand.resYStat` is that residual written over the statistic path. Representation choices:
  general M (the convention is imposed by the candidate, not by the definition); law flow in place
  of statistic path; coordinatewise. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resYAt 968a215001062602e91339b3a09bd556 by=claude-author source=B:sec3:zero-M-scoring@36b2e7f3a4b0033657906657bafbac258bf3953a92c21324142dfccc4012259d -->

* `APosteriori.CoupledFBSDEJ.HVecCand.EpiPlug` (`B:sec3:zero-M-scoring`). Passage as for `resYAt`:
  the solver tuple is scored by Eπ^plug(s^A) (1408) with M̂ ≡ 0 (1424–1425). The definition:
  `EpiPlug` C T ξ₀ ϱ ρ = Σ_a E|X_{a,0} − ξ₀_a|² + Σ_c E|Y_{c,N} − g(X_N, ρ)_c|² + max_i Σ_a
  E|`resXAt` ϱ i a|² + max_i Σ_c E|`resYAt` ϱ i c|², with `resXAt` the cumulative forward residual
  (3.10) whose drift and integrands (σ, h) are read at ϱ_i; at ϱ = the node laws of Θ and ρ = Law
  X_N it is `Epi` by definition (`EpiPlug_lawFlow`, rfl). This is Eπ^plug(ϱ) of Proposition C.1,
  "(3.12) with μ̂_i replaced by ϱ_i in every interior coefficient evaluation and Law(X̂_N) by ϱ_N in
  the terminal datum" (app 863–866). With the candidate's M = 0 it is the score of the convention.
  Relation to the statistic path: Eπ^plug(s) of Corollary C.2 reads b̃, f̃ at s_i, g̃ at s_N and σ,
  h along the candidate (law-free); at the s^A instance and for law-free σ, h the two agree term by
  term (`HVecCand.EpiPlug_eq_EpiStat`, with `HVecCand.EpiStat` the statistic form). Representation
  choices: law flow and terminal law in place of the statistic path; squared norms as coordinate
  sums; maxima over i < N as `Finset.sup'`. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.EpiPlug bc771bf150222c6d03d370f8249cef71 by=claude-author source=B:sec3:zero-M-scoring@36b2e7f3a4b0033657906657bafbac258bf3953a92c21324142dfccc4012259d -->

* `APosteriori.PaperSpec.eq_training_backward_bound` (`B:sec8:training-bound`). Passage: ρ_j^Y :=
  Ŷ_{j+1} − Ŷ_j + f̂_j^tr τ − Ẑ_jΔW_j − ∫_E Û_jΔÑ_j (1461–1463); μ_i^tr := (1/n)Σ_ℓ δ_{(X̂_i^(ℓ),
  Ŷ_i^(ℓ), Ẑ_i^(ℓ), Û_i^(ℓ))}, ρ_N^tr := (1/n)Σ_ℓ δ_{X̂_N^(ℓ)} for a training batch of n paths
  (1471–1478); "Since C_i^Y = Σ_{j=0}^i ρ_j^Y, Cauchy–Schwarz gives max_{i<N} E|C_i^Y|² ≤ T
  Σ_{j=0}^{N−1} τ⁻¹E|ρ_j^Y|²" (1482–1486). The proposition: for every sample space, σ-finite ν on a
  countably generated E, B, N ≥ 1, n, m, d, T, every training batch 𝔅 (states, integrands and
  arbitrary increment maps I^(b)_i per particle), coefficients C and measure μ on Ω, if every
  `defect` is a.e.-measurable then for every i: (1/B)Σ_b Σ_c ∫ |C^Y_{b,c,i}|² dμ ≤ N · (1/B)Σ_b Σ_j
  Σ_c ∫ |ρ_{b,j,c}|² dμ, and for T > 0 that right side equals T·(τ⁻¹·(1/B)Σ_bΣ_jΣ_c ∫|ρ|² dμ), in
  [0, ∞]. `TrainBatch.defect` is ρ_j^Y with f read at `lawHat` i ω = (1/B)Σ_b δ_{Θ^(b)_i(ω)} (the
  empirical tuple law, Z and U included, as μ^tr) and no martingale term; `TrainBatch.resY` is
  (3.11) at the same laws with M = 0. The bound for every i is the printed bound on the maximum; N Σ
  = T τ⁻¹ Σ is the printed rewriting. Representation choices: the batch expectation as (1/B)Σ_b ∫ ·
  dμ with μ any measure (the Dirac mass of one realised batch gives the batch average, the sampling
  law gives the expectation); n is B; increments as arbitrary maps (the realised ZΔW + ∫UΔÑ an
  instance); no martingale in training (as ρ^Y is printed); the measurability hypothesis is
  technical. Broader than printed in the data. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.eq_training_backward_bound ed839d34f480cba1b20021521749ecf8 by=claude-author source=B:sec8:training-bound@7f431370061d1c5988811702279fe2fae7e8d0e2bf62089e5b3223e750736677 -->

* `APosteriori.PaperSpec.sec8_training_bound` (`B:sec8:training-bound`). Passage: ℒ = E|Ŷ_N −
  g(X̂_N, ρ_N^tr)|² + Σ_j τ⁻¹E|ρ_j^Y|² (1467–1469); "Evaluating (3.12) with these laws gives
  Eπ^train" (1480); "Since r_0^X = 0 and C_i^X = 0, including the terminal residual yields Eπ^train
  ≤ max(1, T) ℒ" (1487–1489). The proposition: in the setting of `eq_training_backward_bound`, with
  initial data ξ₀^(b), if T > 0, the batch `IsForwardSimulated` (X^(b)_0 = ξ₀^(b) pointwise and
  X^(b)_{i+1} = X^(b)_i + τ b(t_i, Θ^(b)_i, μ̂_i) + I^(b)_i (σ, h)(t_i, Θ^(b)_i, μ̂_i) pointwise)
  and the defects are a.e.-measurable, then `estimator` ≤ max(1, T)·`loss`. `estimator` is
  (1/B)Σ_b(E|X^(b)_0 − ξ₀^(b)|² + E|e^(b)|²) + max_i (1/B)Σ_b E|C^X_i|² + max_i (1/B)Σ_b E|C^Y_i|²,
  e = Y_N − g(X_N, `lawHatT`), all coefficients at the same-batch laws: (3.12) at μ^tr, ρ^tr; `loss`
  is (1/B)Σ_b(E|e^(b)|² + τ⁻¹Σ_i E|ρ^(b)_i|²) = ℒ. The forward simulation gives the printed r_0^X =
  0 and C_i^X = 0 (it is equivalent to them, step by step); the display follows from the previous
  clause and max(1, T). Representation choices: those of the previous clause; r_0^X = 0 and C^X = 0
  encoded by the forward simulation, pointwise as the simulation produces them (an a.e. initial
  condition is reduced to it by taking ξ₀ := X_0, which leaves the estimator unchanged). Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_training_bound ed839d34f480cba195734bb056042892 by=claude-author source=B:sec8:training-bound@7f431370061d1c5988811702279fe2fae7e8d0e2bf62089e5b3223e750736677 -->

* `APosteriori.PaperSpec.sec8_lsmc_identities` (`B:sec8:lsmc-identities`). Passage: "In the scalar
  single-mark benchmark, the backward step and Lemma 3.3 give Y_i = E_i[Y_{i+1}] + f_iτ, Z_i =
  τ⁻¹E_i[Y_{i+1}ΔW_i], U_i = (τν(E))⁻¹E_i[Y_{i+1}ΔÑ_i]" (1540–1547), on the linear benchmark (1534);
  E_i = E[· | F_{t_i}] (328). The proposition: over the enlarged filtration of any Lévy driver, T/N
  > 0, any coefficients C, n, m, d, every exact discrete solution Θπ (`IsScheme`, `Follows C T`):
  for every i < N and c, a.s. Y_{c,i} = E[Y_{c,i+1} | F_{t_i}] + τ f(t_i, Θ_i, Law Θ_i)_c; for every
  j, Z_{c j,i} = τ⁻¹E[Y_{c,i+1}ΔW^j_i | F_{t_i}] a.s. (`gridDW` = W^j_{t_{i+1}} − W^j_{t_i}); and
  E[Y_{c,i+1}∫aΔÑ_i | F_{t_i}] = τ∫U_{c,i} a dν a.s. for every square-integrable F_{t_i}-measurable
  random a ∈ L²(ν). The first two are the printed Y and Z identities; the third is the weak form of
  Lemma 3.3 from which the printed U identity follows in the single-mark case (next clause).
  Representation choices: general C and dimensions (the scalar single-mark linear benchmark is an
  instance); f read at the node state and its law, as in the scheme; "the exact discrete solution"
  as every exact discrete solution. Broader than printed. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_lsmc_identities ed839d34f480cba1b2b7783763c4e62e by=claude-author source=B:sec8:lsmc-identities@a17d9fc78ab09df7601d396508b851d09347f9512e7ba40ef7e49d6ae8f03e49 -->

* `APosteriori.PaperSpec.sec8_lsmc_single_mark` (`B:sec8:lsmc-identities`). Passage as above, the
  third identity U_i = (τν(E))⁻¹E_i[Y_{i+1}ΔÑ_i] (1546) "in the scalar single-mark benchmark". The
  proposition: for ν = λδ_{e₀} with λ > 0, any n, m, every tuple Θπ solving the scheme (`IsScheme`),
  every i < N and c: a.s., for ν-a.e. e, U_{c,i}(e) = (τ ν(E))⁻¹ E[Y_{c,i+1} (N((t_i, t_{i+1}] × E)
  − τν(E)) | F_{t_i}], the compensated count of the cell. Representation choices: the single mark as
  an atom of mass λ (the printed ν(E) = 1 is λ = 1); U compared ν-a.e., which at an atom is at the
  mark; the identity needs only the scheme, not that the coefficients follow the tuple, so it holds
  for every solving tuple; general dimensions. Broader than printed. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_lsmc_single_mark ed839d34f480cba1f69f8fb6cab73258 by=claude-author source=B:sec8:lsmc-identities@a17d9fc78ab09df7601d396508b851d09347f9512e7ba40ef7e49d6ae8f03e49 -->

* `APosteriori.PaperSpec.sec8_inventory_hamiltonian` (`B:ssec:lqinv`). Passage: "With the adjoint
  normalisation p_t = 2Y_t, the mean-field Pontryagin principle gives u⋆_t = −R⁻¹Y_t" (1572–1576),
  for the objective J with running control cost Ru_t² and drift term +u_t (1565–1570). The
  proposition: for all R > 0 and y, u ∈ ℝ, Ru² + 2yu − (R(−y/R)² + 2y(−y/R)) = R(u + y/R)², and Ru²
  + 2yu ≤ R(−y/R)² + 2y(−y/R) iff u = −y/R. That is: the control part Ru² + pu of the Hamiltonian at
  p = 2y is minimised exactly at u = −y/R, with the exact gap. Representation choices: the
  Hamiltonian is not printed; its control part is read off J (no factor 1/2) and the drift; R > 0 is
  the printed R⁻¹ (R = 1 in the data). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_hamiltonian ed839d34f480cba144a73b67f846b44f by=claude-author source=B:ssec:lqinv@2dae6657bba01f4a542edfd8c962058f4db467df0386ab856f6e88fa03594a01 -->

* `APosteriori.PaperSpec.sec8_inventory_optimality` (`B:ssec:lqinv`). Passage: the controlled state
  dX = [−κX − ām + u]dt + σ₀dW + h₀dÑ, m = E X, and J(u) (1565–1570); the Pontryagin principle
  "gives u⋆_t = −R⁻¹Y_t and the optimality system" (1573–1584); "The backward mean term −ā E[Y_t] is
  the mean-field adjoint of the forward crowding term −ā m_t" (1585–1586). The proposition: on the
  enlarged basis of a Lévy driver with d = 1, T > 0, any κ, ā, σ₀, h₀, ξ₀ and R, Q, Q̄, Q_T, Q̄_T >
  0, every solution (X, Y, Z, U) in 𝒮 of `inventoryCoeffs` (n = 1; b = −κx − ām − R⁻¹y, σ = σ₀, h =
  h₀, f = −κy − āE[Y] + Q(x − m) + Q̄m, g = Q_T(x − m_T) + Q̄_T m_T: the displayed system), with u =
  −Y/R, and every progressively measurable du with E∫|du|² < ∞ and dx progressive, a.s. continuous,
  with E sup|dx|² < ∞ and dx_t = ∫_0^t(−κdx_s − āE[dx_s] + du_s)ds: J(X + dx, u + du) − J(X, u) =
  J(dx, du) and J(X, u) ≤ J(X + dx, u + du), J the printed objective (`inventoryCost`).
  Representation choices: the principle in verification form (the displayed system yields an optimal
  feedback) rather than the necessary-condition derivation; the competitors are the
  square-integrable adapted controls with the same initial datum and noise, whose states are X + dx;
  the adjoint relation is carried by the term −āE[Y] in the driver, without which the cross terms do
  not cancel; the cost positivity is that of the reported data (1613–1614), not printed as a
  hypothesis; Lévy driver with h₀ ∈ L²(ν) for the Poisson channel of ν(E) = 1. "Scalar
  additive-noise specialisation" (1562) is the n = d = 1, constant σ₀, h₀ model stated. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_optimality ed839d34f480cba143fa3354f7e4f605 by=claude-author source=B:ssec:lqinv@2dae6657bba01f4a542edfd8c962058f4db467df0386ab856f6e88fa03594a01 -->

* `APosteriori.PaperSpec.sec8_inventory_continuous` (`B:ssec:lqinv`). Passage: "The exact
  continuous-time solution is affine, Y_t = P_t(X_t − m_t) + Π_t m_t, Z_t = P_tσ₀, U_t = P_th₀"
  (1588–1590), for the optimality system (1578–1584). The proposition: for every Lévy driver, T > 0,
  n, σ₀ ∈ ℝ^{n×d}, h₀ ∈ L²(ν; ℝⁿ), R > 0, Q, Q̄ > 0, Q_T, Q̄_T ≥ 0: (i) the Riccati equations P' =
  2κP + P²/R − Q, P(T) = Q_T and Π' = 2(κ + ā)Π + Π²/R − Q̄, Π(T) = Q̄_T have solutions on [0, T];
  (ii) for any such P, Π and every solution in 𝒮 of `inventoryCoeffs` from any ξ₀, on every
  coordinate: a.s. Y_t = P_t(X_t − m_t) + Π_t m_t for all t ∈ [0, T], and at a.e. t, a.s., Z_t =
  P_tσ₀ and U_t = P_th₀ ν-a.e. I checked the equations against the system: with x̃ = X − m, d(Px̃) =
  (P' − κP − P²/R)x̃dt + … must equal −(−κPx̃ + Qx̃)dt + …, giving P' = 2κP + P²/R − Q; the mean
  part gives Π' = 2(κ + ā)Π + Π²/R − Q̄; Z = Pσ₀, U = Ph₀ are the martingale parts; these are the
  continuous limits of the printed recursions of 1595–1598. Representation choices: P and Π are not
  defined in the passage; the proposition supplies them as solutions of the Riccati equations the
  affine form forces and shows every solution has that form; integrands a.e. in t; general n, d, ν
  (printed n = d = 1, ν(E) = 1); cost signs of the data. Existence and uniqueness of the solution
  are the next clause. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_continuous ed839d34f480cba16fc28f1b0200fe4b by=claude-author source=B:ssec:lqinv@2dae6657bba01f4a542edfd8c962058f4db467df0386ab856f6e88fa03594a01 -->

* `APosteriori.PaperSpec.sec8_inventory_continuous_wellposed` (`B:ssec:lqinv`). Passage: "The exact
  continuous-time solution" (1588), the definite description asserting that the optimality system
  (1578–1584) has exactly one solution (in 𝒮, the class of §2.2); "Appendix D.2 verifies Assumptions
  (A1)–(A4)" (1621). The proposition: for d, n ≥ 1, T > 0, R, Q, Q̄, Q_T, Q̄_T > 0, any κ, ā, σ₀, h₀
  and every ξ₀ ∈ L²(Ω, 𝒢₀; ℝⁿ), `inventoryCoeffs` has a `ContinuousSolution` from ξ₀, and any two
  such solutions have indistinguishable X and Y on [0, T] and Z, U of zero energy difference,
  coordinatewise. Representation choices: existence and uniqueness read from the definite article;
  the solution class 𝒮; general dimensions and ν (printed n = d = 1); positive costs as in the data
  (1613–1614) and Appendix D.2. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_continuous_wellposed ed839d34f480cba131a8f372c6d0f174 by=claude-author source=B:ssec:lqinv@2dae6657bba01f4a542edfd8c962058f4db467df0386ab856f6e88fa03594a01 -->

* `APosteriori.PaperSpec.sec8_inventory_reference` (`B:ssec:lqinv`). Passage: "For the Euler scheme,
  the exact discrete reference is determined by P_N = Q_T, P_i = ((1 − κτ)P_{i+1} + τQ)/(1 + κτ +
  τP_{i+1}/R), Π_N = Q̄_T, Π_i = ((1 − (κ + ā)τ)Π_{i+1} + τQ̄)/(1 + (κ + ā)τ + τΠ_{i+1}/R)"
  (1592–1599); "m_{i+1} = m_i[1 − τ(κ + ā + Π_i/R)], m_0 = E[X_0]" (1603); "Y_i = P_i(X_i − m_i) +
  Π_i m_i, Z_i = P_{i+1}σ₀, U_i = P_{i+1}h₀" (1607). The proposition: on the grid drivers of the
  enlarged filtration, for R > 0, Q, Q̄, Q_T, Q̄_T ≥ 0, a grid with 1 + κτ > 0 and 1 + (κ + ā)τ > 0,
  sequences P, Π satisfying exactly the printed recursions, every exact discrete solution Θ of
  `inventoryCoeffs` (any n, d, ν) and m the printed mean recursion from m_0 = E X_0 (coordinatewise,
  with Π_i): both denominators are positive at every step; E X_k = m_k; Y_k = P_k(X_k − m_k) + Π_k
  m_k a.s.; Z_i = P_{i+1}σ₀ (row c) and U_i = P_{i+1}h₀ ν-a.e.; M_k = 0 a.s. Representation choices:
  "is determined by" as: every exact discrete solution has this form (existence and uniqueness are
  the next clause); R > 0, cost signs and the two grid conditions are not printed, and hold at the
  data (κ = 0.5, ā = 0.3 > 0 give them on every grid); positive denominators, E X_k = m_k and M = 0
  are conclusions the printed formulas use; general n, d. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_reference ed839d34f480cba1feefa9adc7135751 by=claude-author source=B:ssec:lqinv@2dae6657bba01f4a542edfd8c962058f4db467df0386ab856f6e88fa03594a01 -->

* `APosteriori.PaperSpec.sec8_inventory_wellposed` (`B:ssec:lqinv`). Passage: "the exact discrete
  reference is determined by" (1592), presupposing one exact discrete solution for the initial
  datum. The proposition: in the setting of `sec8_inventory_reference` (R > 0, costs ≥ 0, 1 + κτ >
  0, 1 + (κ + ā)τ > 0), for every ξ₀ ∈ L²(Ω, F_0; ℝⁿ), F_0 the enlarged filtration at 0, there is a
  tuple solving the scheme and following `inventoryCoeffs` with X_0 = ξ₀, and every such tuple
  started a.s. at ξ₀ agrees with it a.s. in X, Y, (Z, U) and M at every node. Representation
  choices: the definite article as existence and uniqueness for each initial datum; unprinted grid
  and sign conditions that hold at the data. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_wellposed ed839d34f480cba1f6575acf77700cb1 by=claude-author source=B:ssec:lqinv@2dae6657bba01f4a542edfd8c962058f4db467df0386ab856f6e88fa03594a01 -->

* `APosteriori.PaperSpec.app_inventory_admissible` (`B:ssec:lqinv`). Also attached to
  `B:ass:offdiag` and `B:app:inv-admiss`, outside these parts. Passage: "Appendix D.2 verifies
  Assumptions (A1)–(A4) with β₁ = 0, β₂ = 0.8 and α = 0.7" (1621–1622), (A1)–(A4) being
  `B:ass:integ`–`B:ass:mono` (240–301), at the data R = Q = 1, Q̄ = 0.8, Q_T = 0.9, Q̄_T = 0.7
  (1613–1614). The proposition: over every filtered probability space and σ-finite ν, for n ≥ 1, any
  d, T > 0, any κ, ā, σ₀, h₀, R, Q, Q̄, Q_T, Q̄_T > 0 and every ℱ₀-measurable ξ₀ ∈ L², with C =
  `inventoryCoeffs` and L = max(`inventoryLip`, `inventoryLipT`): JointBorel; Assumption 2.2 with ξ₀
  ((A1)); Assumption 2.3 with L ((A2)); Assumption 2.5 with G = I_n, α = min(Q_T, Q̄_T), β₁ = 0, β₂
  = min(Q, Q̄) ((A4)); rank I_n = min(n, n) and s_min(I_n)⁻² = 1 ((A3), c_G = 1); Convention 3.1 on
  every grid; Assumption C.1 with L; the time regularity of Assumption 5.4. At the data α = min(0.9,
  0.7) = 0.7 and β₂ = min(1, 0.8) = 0.8: the printed constants (the arithmetic is
  `app_inventory_reported_constants`, app 1163–1164). Representation choices: the vector system with
  G = I_n, the printed n = m = d = 1 an instance; general ν; positive costs (the data's) as
  hypotheses; extra true conclusions (JointBorel, Convention 3.1, C.1, Assumption 5.4, explicit L)
  beyond (A1)–(A4); the printed decimals are the instance of the minima. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_admissible ed839d34f480cba15eea9ad66dcdc61b by=claude-author source=B:ssec:lqinv@2dae6657bba01f4a542edfd8c962058f4db467df0386ab856f6e88fa03594a01 -->

* `APosteriori.PaperSpec.rem_exact_effectivity_base` (`B:sec9:sigma0-zero`, `B:ssec:matched`).
  Passages: "When σ₀ = 0, the exact Brownian integrand Z^π_i vanishes. A Z-only perturbation
  introduces the forward diffusion coefficient −κ_F Ẑ_i. At κ_F = 1, the measured effectivity ranges
  from … to …, close to the exact value ½ from Section 6.1.1" (1920–1923); "Section 6.1.1 predicts
  effectivities of ½, approximately 0.917, and ⅕ at κ_F = 1, 0.3, 2, respectively" (2058–2060), the
  prediction being "For nonzero perturbations confined to Z and U in the scalar benchmark, … Dπ/Eπ =
  1/(1 + κ_F²)" (1063–1067). The proposition: on the enlarged basis of a Lévy driver with d = 1, any
  σ-finite ν, T/N > 0, any ā, c̄, Ḡ, β₂ (κ_B), σ₀ and h₀ ∈ L²(ν), an exact discrete solution Θπ of
  `benchCoeffs ν 1 ā c̄ Ḡ 1 β₂ σ₀ h₀` (κ_F = β₁ = 1) with X₀ = ξ₀, and a candidate Θ with the X, Y
  and M of Θπ a.e. and any integrands, if A = Σ_i τ E‖(Ẑ_i, Û_i) − (Z_i, U_i)‖² > 0 then Dπ/Eπ = 1/2
  (`HVecCand.Dpi` against Θπ, `HVecCand.Epi` at own laws). For the σ₀ = 0 sentence: σ₀ is free, so
  σ₀ = 0 is an instance, and the Z-only perturbation δZ_i = ε(cos X_i + ½) (1081) is a candidate of
  this form with A > 0; for §7.1.4 the continuous-mark benchmark is the instance ν = Λde on [0, 1],
  h₀ := h₀χ (1205–1211). Representation choices: the "exact value" is the population ratio at own
  laws (the measured values use the control-variate convention and are empirical); κ_B, ā, c̄, Ḡ, ν,
  h₀ free; "nonzero perturbation" as A > 0. The witness `rem_exact_effectivity_hypotheses` is itself
  at σ₀ = h₀ = 0, β₁ = β₂ = 1, with a Brownian-integrand shift: exactly the case of the σ₀ = 0
  sentence. The vanishing of Z^π at σ₀ = 0 and the forward diffusion −κ_F Ẑ_i are the new clause of
  `B:sec9:sigma0-zero`, not this one. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_base ed839d34f480cba13326b23903dc49f9 by=claude-author source=B:sec9:sigma0-zero@34b76320e46007183778f623b2892fd1568ac7aaf553afcaa914c4dfa384b2c0 source=B:ssec:matched@adaff6d0d64e8db5665812505b06b5967eb60924a7beeb656b194d0a719c593a -->

* `APosteriori.PaperSpec.sec8_sine_nonzero_M` (`B:sec9:sine-effectivity`). Also attached to
  `B:ssec:sine`, outside these parts. Passage: "the sine-terminal benchmark, whose exact discrete
  solution has a nonzero orthogonal martingale" (1933–1934), the benchmark of §6.1.3 (X_{i+1} = X_i
  + σ₀ΔW_i + h₀ΔÑ_i, f = κ_B x, g = ax + c_sin sin(kx), 1168–1170). The proposition: on the enlarged
  basis of a Lévy driver with d = 1, any σ-finite ν, T > 0, any β₂, a, ε (c_sin), k, σ₀, h₀ and N ≥
  1, if ε ≠ 0, k ≠ 0 and (σ₀ ≠ 0 or sin(kh₀) ≠ 0 on a set of positive ν-measure), every exact
  discrete solution of `sineCoeffs` (b = 0, σ = σ₀, h = h₀, f = β₂x, g = ax + ε sin(kx), law-free)
  has E|M_N|² > 0. At the printed data (c_sin = 0.3, k = 2, σ₀ = 0.4; results-macros.tex 39–46) the
  hypotheses hold. Representation choices: "nonzero" as positive terminal energy; general data and
  grids (N = 80 an instance); every exact discrete solution. Unchanged apart from the deleted
  spread. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_nonzero_M ed839d34f480cba12b530aff6a001b98 by=claude-author source=B:sec9:sine-effectivity@2c3f368f350e5a40b6138943a2e003aeb1b18056788799a97b847b72f8975633 -->

* `APosteriori.PaperSpec.sec8_sine_printed_data` (`B:sec9:sine-effectivity`). Also attached to
  `B:ssec:sine`, `B:macros:settings`, `B:macros:sine`, outside these parts. Passage as for
  `sec8_sine_nonzero_M`, read at the printed data of §6.1.3 (a = 1, c_sin = 0.3, k = 2, κ_F = 0, κ_B
  = 0.5, σ₀ = 0.4, h₀ = 0.3, ν(E) = 1, T = 1, X₀ ∼ N(0.3, 0.5²); 1174–1180 through
  results-macros.tex 39–46 and figs/aposteriori_sine.tex 5–6). The proposition, at σ₀ = 2/5, h₀ =
  3/10 constant on ν = δ_{e₀}, a = 1, ε = 3/10, k = 2, β₂ = 1/2, T = 1: εk ≠ 0, σ₀ ≠ 0, a − εk = 2/5
  > 0; on every filtered space g' ≥ 2/5 and Assumption 2.5 with α = 2/5, β₁ = 0, β₂ = 1/2; and on
  every grid every exact discrete solution has E|M_N|² > 0, whatever the initial datum. For this
  entry the last conjunct is the printed sentence ("exact discrete solution has a nonzero orthogonal
  martingale" at the data); the other conjuncts are the sentences of §6.1.3 (1182–1186), still
  printed there. Representation choices: ν(E) = 1 as a single mark δ_{e₀}; σ₀ as the 1 × 1 matrix;
  every grid and initial datum (N = 80 and N(0.3, 0.5²) instances). Broader than this passage by the
  §6.1.3 conjuncts. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_printed_data ed839d34f480cba156e51ba65f7d6a3a by=claude-author source=B:sec9:sine-effectivity@2c3f368f350e5a40b6138943a2e003aeb1b18056788799a97b847b72f8975633 -->

* `APosteriori.PaperSpec.sec8_sine_M_mass` (`B:sec9:sine-effectivity`). Also attached to
  `B:macros:sine-mass`, outside these parts. Passage: "E|M^π_N|² = \sineMmassVal at N = 80"
  (1934–1935), the macro 1.7 × 10⁻⁴ (figs/aposteriori_sine.tex 4, unchanged). The proposition: at
  the data of the previous clause, on the grid N = 80 (τ = 1/80) of every Lévy driver with d = 1 and
  ν = δ_{e₀}, every exact discrete solution of `sineCoeffs` with X₀ of law `gaussianReal (3/10)
  (1/4)` = N(0.3, 0.5²) has |E[M_80²] − 1.7·10⁻⁴| < 5·10⁻⁶. Representation choices: "1.7 × 10⁻⁴" as
  agreement to its two significant digits (the open interval (1.65, 1.75)·10⁻⁴); the variance
  parameter of `gaussianReal`; every exact discrete solution. The value's truth is the proof's
  matter (an earlier reading records an independent computation, 1.7355·10⁻⁴); the term states the
  printed number. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_M_mass ed839d34f480cba13aceac473b924746 by=claude-author source=B:sec9:sine-effectivity@2c3f368f350e5a40b6138943a2e003aeb1b18056788799a97b847b72f8975633 -->

* `APosteriori.PaperSpec.sec9_rank_kernel_state` (`B:ssec:rank`). Passage: "For m < n, the
  effectivity is about 1.02 for state perturbations in ker G and 0.30 for those in ran(G*). A
  perturbation in ker G leaves b, f and g unchanged, so only the initial and cumulative forward
  residuals contribute: Eπ = E|δX_0|² + max_{0≤i<N} E|δX_{i+1} − δX_0|²" (1954–1960); the protocol
  projects δX_i onto ker G at every node (1119–1123). The proposition: for the linear benchmark
  `benchCoeffs ν G …` with any G ∈ ℝ^{m×n} (b = āG⁺G E X − κ_F G*Y, σ = σ₀ − κ_F G*Z, h = h₀ − κ_F
  G*U, f = κ_B GX + c̄G E X, g = GX + ḡG E X; 967–968), an exact discrete solution Θπ with X₀ = ξ₀,
  and a candidate with the Y, (Z, U), M of Θπ and GδX_k = 0 a.s. at every node: the drift, driver
  and terminal value read along the candidate equal those along Θπ a.s., Eπ = Σ_a E|δX_{a,0}|² +
  max_i Σ_a E|δX_{a,i+1} − δX_{a,0}|², and Dπ = max_k E|δX_k|². Checked: GδX = 0 a.s. gives G E δX =
  0, hence G⁺G E δX = 0, so b, f, g (through G and G E X) do not move, nor σ, h; the residuals of Θπ
  vanish, so C^X_i = δX_{i+1} − δX_0, r_0^X = δX_0, C^Y = r_T^Y = 0. Representation choices: general
  m, n (m < n is where ker G ≠ 0); population Eπ at own laws (the measured effectivities are
  empirical); the Dπ conjunct is an extra true conclusion, never printed, used to compute the
  effectivity. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_rank_kernel_state ed839d34f480cba156b65a5c8d981b03 by=claude-author source=B:ssec:rank@4d79d9b7304805044f137b13f2b2fe052edf6a47252ca96c6281fb030797b535 -->

* `APosteriori.PaperSpec.sec9_inftrap_factor` (`B:sec9:inftrap`). Also attached to
  `B:macros:inftrap`, outside these parts. Passage: "At η = 0.05, the off-profile effectivity is
  0.498 when both the driver and the error norm use the truncated measure. Evaluating Dπ with the
  full measure on the same paths raises the effectivity to 0.552, a factor of \infTrapFacVal as
  predicted in Section 6.1.6" (2004–2007), \infTrapFacVal = 1.11 (figs/aposteriori_infmark.tex 16);
  §6.1.6: ν = Λe⁻²de on (0, 1] (1301), q_j = eφ_j (1309), Σ(η)_jk = ∫_0^η q_j q_k dν (1336), "On the
  same truncated paths, the squared amplitude ε²(sin X_i + ½)² is common to both evaluations of the
  perturbation energy. Using the full norm in Dπ therefore multiplies the effectivity Dπ/Eπ by Λ/(Λ
  − Σ(η)₂₂)" (1349–1353). The proposition: for any measure space (Ω, P), Λ > 0, N, τ and random
  amplitudes a_i, with Dfull = Σ_i τ E∫(a_i q₂)² dν_∞ and Dtrunc = Σ_i τ E∫_{(0.05, ∞)}(a_i q₂)²
  dν_∞ (`nuInf` Λ = Λe⁻²de on (0, 1], `weightedFeature 2` = eφ₂): Σ(0.05)₂₂ (`markGram` on (0,
  0.05], J = 4) = Λ(0.05 + sin(0.2π)/(4π)); Dfull = Λ/(Λ − Σ₂₂)·Dtrunc; Λ/(Λ − Σ₂₂) = 1/(0.95 −
  sin(π/5)/(4π)); and |that − 1.11| < 0.005. Correspondence: the off-profile perturbation is U-only,
  so its Dπ is the U-energy Σ_i τE‖δU_i‖²; under the full and the truncated measure these are Dfull
  and Dtrunc with the same amplitudes a_i = ε(sin X_i + ½) on the same paths; the effectivity's Eπ
  is the same in both evaluations, so the factor on the effectivity is Dfull/Dtrunc. Arithmetic:
  Σ₂₂/Λ = 0.05 + 0.5878/12.566 = 0.0968, factor 1.1071, so 1.11 to two decimals. Representation
  choices: Dπ of the U-only perturbation written as its U-energy; the common Eπ left implicit (it
  cancels); any measure P (the path average of a Monte Carlo run is an instance, so "on the same
  paths" is covered); arbitrary amplitudes; "1.11" read to two decimals. 0.498, 0.552, 0.500 and 2%
  are numerical outputs. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_inftrap_factor ed839d34f480cba14e49eaff5b96f620 by=claude-author source=B:sec9:inftrap@05f0ac60765cad8710ab0e301c2c3593a7bcabe37585b35946c31b1471742895 -->

* `APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr` (`B:ssec:matched`, `B:fig:matched`). Also
  attached to `B:app:exact-eff-proof` and `B:sec8:integrand-effectivity`, outside these parts.
  Passages: "For perturbations confined to the integrands, Section 6.1.1 predicts effectivities of
  ½, approximately 0.917, and ⅕ at κ_F = 1, 0.3, 2" with "κ_B = 1" for the repeats (2058–2062), on
  the continuous-mark benchmark of §6.1.4 (2056); "In particular, an off-profile mark-shape error is
  detected at comparable effectivity to an equal-energy error along the driving profile"
  (2068–2069); Figure 3: "The curve is the population prediction (1 + κ_F²)⁻¹ … The three integrand
  markers overlap near their common predicted values" (2089–2091). The proposition: in the setting
  of `rem_exact_effectivity_base` with β₁ (κ_F) free: if A > 0 then Eπ > 0 and Dπ/Eπ = 1/(1 + β₁²).
  Correspondence: the "prediction"/"population prediction" is the identity; its values at κ_F = 1,
  0.3, 2 are 1/2, 1/1.09, 1/5 (the numerals are `sec9_matched_predictions`); the continuous-mark
  benchmark (ν = Λde on [0, 1], h = h₀χ − κ_F U, other data of (6.1); 1205–1211) is the instance h₀
  := h₀χ ∈ L²(ν); the identity holds for every integrand direction (Z, U along χ, U along φ₂) and
  depends on the perturbation only through A, which is the population side of "comparable
  effectivity to an equal-energy error" and of the markers' "common predicted values".
  Representation choices: population ratio at own laws; κ_B, ā, c̄, Ḡ, σ₀, ν, h₀ free (the identity
  needs no (A4), so κ_F ≠ κ_B is covered); "nonzero" as A > 0. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr ed839d34f480cba18513cc687a8742c2 by=claude-author source=B:ssec:matched@adaff6d0d64e8db5665812505b06b5967eb60924a7beeb656b194d0a719c593a source=B:fig:matched@fe7efcb0fb6fa5cd4e8b87fef456e65bbf17ebf96ab33e6df14fd3fe783c36e4 -->

* `APosteriori.PaperSpec.sec9_matched_shares` (`B:ssec:matched`). Passage: "For integrand-only
  errors, C_i^X = −κ_F C_i^Y on each path, so the forward and backward residual contributions have
  ratio κ_F² : 1. They are equal at κ_F = 1 (Table 7)" (2066–2068). The proposition: in the setting
  of `rem_exact_effectivity` (scalar linear benchmark with G = 1, any ν, h₀, ā, c̄, Ḡ, β₁, β₂, σ₀,
  exact Θπ with X₀ = ξ₀, a candidate with the X, Y, M of Θπ a.e. and any integrands): E|X̂₀ − ξ₀|² =
  0, E|Ŷ_N − g(X̂_N, Law X̂_N)|² = 0, max_i E|C^X_i|² = β₁²A and max_i E|C^Y_i|² = A. So the two
  cumulative contributions to Eπ are in the ratio β₁² : 1 = κ_F² : 1, equal at κ_F = 1, the boundary
  contributions being zero (Table 7's "Initial" and "Terminal" columns). Representation choices:
  "residual contributions" as the summands max_i E|C^X_i|² and max_i E|C^Y_i|² of Eπ (the
  four-column decomposition of Table 7's caption, 2073–2075); population identity (the measured
  shares are empirical); general ν, h₀ (the continuous-mark benchmark an instance); for A = 0 the
  ratio is 0 : 0 and the sentence is read for a nonzero perturbation. The pathwise identity C^X_i =
  −κ_F C^Y_i is the new clause of this entry; the proposition gives its energy consequence. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_matched_shares ed839d34f480cba1d36424845c43e4c9 by=claude-author source=B:ssec:matched@adaff6d0d64e8db5665812505b06b5967eb60924a7beeb656b194d0a719c593a -->

## Findings

Clauses with verdict `reread` in T5/T6 for which I wrote no reading, because the proposition no
longer states a sentence printed in the entry's passage:

1. `APosteriori.PaperSpec.sec8_split_rollout` (`B:sec:deepsolver`). It concludes ∃ Θ ∈ 𝒮_π
   (`HVecCand`: adapted, square integrable, admissible M) with X₀ = ξ₀, X propagated at a law flow
   ϱ, Y_k = y_k(X_k), (Z_i, U_i) = zu_i(X_i), M ≡ 0, under continuity and linear growth K of the
   learned fields and of b, σ, h at ϱ. The sentence it read ("The resulting five-component tuple is
   adapted and square-integrable" at 4fe69c21, "Theorem 4.1 applies to their own-law estimator" at
   3d0a2127) is gone. What aef0a71f prints is the construction (1423–1425: "The forward component
   X̂ is generated by the forward recursion, and for scoring we take M̂ ≡ 0") and a pointer to
   Corollary C.2 (1412–1414), whose hypothesis "Fix Θ̂ ∈ 𝒮_π" (app 944) the application
   presupposes. Membership in 𝒮_π, and every growth hypothesis, is unprinted. Relation to s^A: it
   propagates at a law flow; the printed propagation at s^A is the s^A instance (σ, h law-free).
   Decide by scope decision: record it as the implicit hypothesis of the printed application of
   Corollary C.2 (then a reading can be written against that decision), or retire it from the
   entry.
2. `APosteriori.PaperSpec.sec8_split_rollout_c1` (`B:sec:deepsolver`). Same conclusion under
   (A2) at the nodes and Assumption C.1 instead of the growth at ϱ; same discrepancy and the same
   decision as item 1.
3. `APosteriori.PaperSpec.sec8_split_condindep` (`B:sec:deepsolver`). It concludes conditional
   independence across scoring paths: P[⋂_{r∈s}{Φ(θ, S_r) ∈ A_r} | σ(θ)] = Π_{r∈s} P[Φ(θ, S_r) ∈
   A_r | σ(θ)] a.s., from mutually independent S_r independent of θ. That was the 4fe69c21
   sentence "Conditional on the trained parameters and ϱ^A, the scoring trajectories are
   independent". aef0a71f prints "Conditional on the trained parameters and the pilot statistics
   s^A, all laws and expectations refer to the fresh evaluation trajectories" (1411–1412), a
   convention fixing the space on which laws and expectations are taken (Remark C.3, app 990–993:
   training and pilot data fixed, Θ̂ random on the evaluation space). Batch B is printed as
   independent of the training and pilot data (1405–1406), which is the hypothesis IndepFun θ S.
   No sentence asserts independence across the scoring paths, or the product form. The triage's
   "unchanged" compares with 3d0a2127, where the sentence was already the convention. Relation to
   s^A: the proposition is generic in θ; the instance is θ := (trained parameters, s^A) (the
   docstring still says ϱ^A). Proposed: restate as the freezing identity the sentence uses
   (conditional on θ, E[F(Φ(θ, S)) | θ] = (t ↦ E F(Φ(t, S)))(θ) a.s.), or retire the clause and
   record the sentence as a convention.
4. `APosteriori.PaperSpec.app_inventory_beta1_forced` on `B:ssec:lqinv`. It states that (A4) at
   G = I_n with any (α, β₁, β₂) forces β₁ = 0. In §6.2.4 this was printed at 4fe69c21 ("h₀ is
   independent of U, so the model lies in the β₁ = 0, G-injective branch"). At aef0a71f the
   passage prints only "verifies (A1)–(A4) with β₁ = 0, β₂ = 0.8 and α = 0.7" (1621–1622), the
   instance of `app_inventory_admissible`, not forcing. Retire it from `B:ssec:lqinv`. It keeps its
   printed sentence on `B:app:inv-admiss` ("β₁ = 0 is unavoidable", app 1156–1157), where it should
   be read. The triage's "the β₁ = 0 of the printed sentence" confuses the two.
5. `APosteriori.PaperSpec.sec9_matched_scaling` (`B:sec9:twosided-scaling`). The printed sentence
   "For a fixed perturbation direction in the linear benchmark, both Dπ and Eπ scale as ε², so the
   effectivity is independent of amplitude" (1910–1911) matches the conjuncts D̂π(Θᵉ) =
   ε²D̂π(Θ¹), Êπ(Θᵉ) = ε²Êπ(Θ¹) and the ratio identity for ε ≠ 0 (Monte Carlo estimates on shared
   scoring paths under the control-variate mean of 1110–1117). It also has a calibration conjunct:
   for every target d ≥ 0, ε = (d/D̂π(Θ¹))^{1/2} gives D̂π(Θᵉ) = d on the same paths. That is no
   longer printed, and it describes a protocol the paper no longer uses. Calibration is now "on an
   independent calibration batch ... then use the same scale on fresh scoring paths" (1128–1129;
   also 1234–1240). Restate it without that conjunct. Also add the population clause the triage
   proposes (`HVecCand.Dpi_smul_sub`, `HVecCand.Epi_bench_smul_sub`), since the sentence uses the
   population symbols Dπ, Eπ. The docstring quotes 4fe69c21 text.
6. `APosteriori.PaperSpec.sec8_contmark_basis` on `B:ssec:matched`. It states the Gram identity
   ∫φ_jφ_k dν = Λδ_{jk}, χ = φ₀ + ½φ₁ and ∫φ_jχ dν = 0 for j ≥ 2. At 4fe69c21 §7.1.6 printed "U_⊥
   is φ₂ …, orthogonal to χ in L²(ν)". At aef0a71f §7.1.4 (2056–2069) prints none of it: it only
   uses the terms "off-profile mark-shape error" and "along the driving profile", defined in §6.1.4
   (1216–1228). Retire it from `B:ssec:matched`, as the triage did for `tab_certcard_rank_geometry`
   on `B:ssec:rank`. Coverage stays through `B:ssec:contmark` and `B:sec9:offprofile`. The scope
   note's "stays here as the object of the comparison" should be revisited.

Stale scope notes and titles (inventory text, not hashed into the propositions):

* `B:sec:deepsolver`: the title still says "frozen pilot law", "residual vectors independent
  across scoring paths", "adapted and square-integrable so the population estimates apply". The
  note still maps the removed 'Theorem 4.1 applies' (to the rollout clauses) and lines 1433–1434.
  It maps sec8_split_condindep to the conditioning sentence (see item 3).
* `B:sec3:zero-M-scoring`: the note opens with the removed quotation ('These solvers learn only
  ... as in Definition 3.6, so any remaining backward variation appears in Cʸᵢ'). The aef0a71f
  quotation comes only at the end. Adding `HVecCand.EpiStat` and `HVecCand.resYStat` to the defs
  would name the statistic form actually scored. It is not needed for the readings above.
* `B:sec8:training-bound`: the note quotes 'Let ρ_j denote the step-j backward residual in ℒ',
  replaced by the definition of ρ^Y_j (1459–1463).
* `B:ssec:lqinv`: the note still says app_inventory_admissible is "(with
  app_inventory_beta1_forced)" (item 4). The title still lists "beta1=0 branch".
* `B:ssec:rank`: the note says sec9_rank_kernel_value "stays" (T6 retires it) and names
  `sec9_rank_range_state_respond` (the declaration is `sec9_rank_range_state_respond_det`). The
  title keeps "analogous for m>n".
* `B:ssec:matched`: the title still lists "U_perp = phi_2 orthogonal to chi", "both estimates
  quadratic in eps", "M only in the backward cumulative residual", "1/1.09".
* `B:sec9:inftrap`: the note still quotes the 3d0a2127 text and maps
  sec8_infmark_truncated_scoring, which T6 retires.

For a later auditor:

* Docstrings quote superseded text: `Sec8Split.lean` (4fe69c21 sentences, ϱ^A, "Definition 3.7"),
  `Sec8LSMC.lean` ("Lemma 3.4", now 3.3), `Sec9InfTrap.lean` ("truncation-only scoring inflates",
  §7.1.5/§6.1.5), `Sec8Sine.lean` ("Assumption 2.5", now (A4)), `Sec9Matched.lean` (§7.1.6, β
  notation). Only the docstrings are affected, not the meaning.
* `sec8_split_statistics` does not state that σ and h are law-free. Corollary C.2 requires it and
  the definitions satisfy it. The new clause "Corollary C.2 relates …" of `B:sec:deepsolver` should
  state it. That clause is the only place where the plug-in at a frozen law flow (all propositions
  here) is formally linked to the printed Eπ^plug(s^A). `HVecCand.EpiPlug_eq_EpiStat` does it in
  the implementation, but no proposition of this entry does.
* The application of Corollary C.2 to the random pilot path s^A rests on the conditional reading
  (1411–1412, app 990). It is the reason items 1–3 need a scope decision rather than a quiet
  re-anchoring.
