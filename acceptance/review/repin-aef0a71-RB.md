# Author readings at aef0a71f: T4 (§6.1, closed-form benchmarks, body.tex 959–1394)

Reader: claude-author. Paper at aef0a71f (manuscript/paper/, vendored); Lean at 6ca8bf1 (no file
read here is modified in the working tree). Line numbers are of body.tex at aef0a71f unless marked.
One reading per proposition; a proposition attached to two T4 entries names both. Two propositions
are not read (Findings 1–2).

* `APosteriori.benchCoeffs` (`B:sec8:benchmark-coefficients`). body.tex 964–971: "The benchmark is
  the monotone linear MV-FBSDEJ with coefficients b = ā G⁺G 𝔼X − κ_F GᵀY, σ = σ₀ − κ_F GᵀZ, h(e) =
  h₀ − κ_F GᵀU(e), f = κ_B GX + c̄ G 𝔼X, g = GX + ḡ G 𝔼X, with a single jump mark of intensity mass
  ν(E)" (`\Gstar` is G^⊤, macros.tex 38). The definition (Benchmark.lean 166–171), for θ = (x, y, z,
  u), a law μ on the tuple space and a law ρ on ℝⁿ: b = abar • kerPerpProj G (tupleMean μ).1 − β₁ •
  (GX G)† y, σ = σ₀ − β₁ • (GZ G)† z, h = h₀ − β₁ • (GU G ν)† u, f = β₂ • GX G x + cbar • GX G
  (tupleMean μ).1, g x ρ = GX G x + Gbar • GX G (barycentre ρ). Term by term this is the printed
  system: the adjoints of G acting on ℝⁿ, ℝ^{n×d} and L²(ν; ℝⁿ) are Gᵀ in each channel, kerPerpProj
  G is G⁺G (the orthogonal projection onto (ker G)^⊥, Benchmark.lean 77), 𝔼X is the state channel of
  the mean of μ in the interior and the barycentre of ρ at the terminal time, and Gbar is ḡ.
  Notation check: the Lean parameters β₁, β₂ multiply Gᵀ(Y, Z, U) and GX respectively, so they are
  the printed feedback constants κ_F, κ_B of 967–968, not the (A4) constants β₁, β₂ of Assumption
  (A4); the definition takes no (A4) constant. Representation choices: σ₀ ∈ ℝ^{n×d} as a vector
  indexed by Fin n × Fin d; h₀ any element of L²(ν; ℝⁿ) and ν any measure, the single mark with a
  constant h₀ ∈ ℝⁿ (971, 976–989) a special case; "monotone" is not part of the definition (it is
  Remark D.1, rem_joint_admiss). Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.benchCoeffs b488f235b1b4b5d3609884ab063da8cf by=claude-author source=B:sec8:benchmark-coefficients@9ae0c2b20c4e3f550eedf80e95cd401264f76a2a57536696e1b624a31a48e209 -->

* `APosteriori.PaperSpec.sec8_benchmark_pinv` (`B:sec8:linear-benchmark`). body.tex 973–974: "Here
  G⁺ is the Moore–Penrose pseudoinverse, so G⁺G is the orthogonal projector onto (ker G)^⊥." The
  proposition: for every G ∈ ℝ^{m×n}, there is exactly one H ∈ ℝ^{n×m} with the four Penrose
  equations GHG = G, HGH = H, (GH)ᵀ = GH, (HG)ᵀ = HG, and every such H has GX (H G) = kerPerpProj G,
  kerPerpProj G being by definition the orthogonal projection (starProjection) of ℝⁿ onto (ker G)^⊥.
  Existence and uniqueness are what makes "the Moore–Penrose pseudoinverse" a well-defined object;
  the second conjunct is "so G⁺G is the orthogonal projector onto (ker G)^⊥". Representation choice:
  the matrix product HG read as a linear map through GX. The sentence does not involve κ_F, κ_B.
  Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_benchmark_pinv ed839d34f480cba1336ed9d1fdd27e20 by=claude-author source=B:sec8:linear-benchmark@1b3d3f6626ac9f86041a1ffd99818b31f0982dbf5ce4d18314df0552760e2339 -->

* `APosteriori.PaperSpec.sec8_benchmark_projector` (`B:sec8:linear-benchmark`). body.tex 973–974:
  G⁺G "is the orthogonal projector onto (ker G)^⊥. The mean-field terms depend on the law only
  through G 𝔼X = 𝔼[GX]." The proposition: for every G ∈ ℝ^{m×n}, kerPerpProj G is idempotent and
  self-adjoint, ‖G⁺Gx‖ ≤ ‖x‖ and G(G⁺Gx) = Gx for all x, and Gx = Gy implies G⁺Gx = G⁺Gy. The first
  three conjuncts restate "orthogonal projector" (with the contraction bound used in Remark D.1,
  "‖G⁺G‖ ≤ 1"); the last makes the drift's mean term ā G⁺G 𝔼X a function of G𝔼X, while f and g
  contain 𝔼X only as G𝔼X by the coefficient formula. Together with sec8_benchmark_state_law (the law
  enters only through 𝔼X) this gives "depend on the law only through G𝔼X". Representation choices:
  "G 𝔼X = 𝔼[GX]" (linearity of the Bochner integral under the linear map G) is a notational identity
  that no conjunct states (see Findings); the clause name's "norm at most one" is the third
  conjunct. No κ parameter occurs. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_benchmark_projector ed839d34f480cba1409da2bd48e8ef05 by=claude-author source=B:sec8:linear-benchmark@1b3d3f6626ac9f86041a1ffd99818b31f0982dbf5ce4d18314df0552760e2339 -->

* `APosteriori.PaperSpec.sec8_benchmark_state_law` (`B:sec8:linear-benchmark`). body.tex 974: "The
  mean-field terms depend on the law only through G 𝔼X = 𝔼[GX]." (The 3d0a2127 continuation ",
  giving the state-law specialisation of §2.2" is no longer printed.) The proposition: for every
  σ-finite ν on a countably generated E, all n, m, d, G, ā, c̄, Ḡ, β₁, β₂, σ₀, h₀, benchCoeffs ν G ā
  c̄ Ḡ β₁ β₂ σ₀ h₀ equals ofStateLaw of the coefficients b = ā G⁺G 𝔟(ρ) − β₁Gᵀy, σ = σ₀ − β₁G_Zᵀz, h
  = h₀ − β₁G_Uᵀu, f = β₂Gx + c̄G𝔟(ρ), g = Gx + ḠG𝔟(ρ), where ofStateLaw (StateLaw.lean 139–149)
  evaluates each interior coefficient at the X-marginal of the tuple law and 𝔟 is the barycentre. So
  the coefficients see the law only through the state mean 𝔼X; with sec8_benchmark_projector, only
  through G𝔼X. This is the surviving sentence; the proposition makes no reference to §2.2, so the
  deletion removes nothing it states. Lean β₁, β₂ are κ_F, κ_B (they multiply Gᵀ(y, z, u) and Gx).
  Representation choices: "depend only through" as a factorisation through the state marginal and
  its barycentre (an equation of coefficient systems); 𝔼[GX] = G𝔼X as for the projector clause. The
  clause name in claims.json and the docstring still carry the deleted half (Findings). Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_benchmark_state_law ed839d34f480cba1b32db6042a5c5351 by=claude-author source=B:sec8:linear-benchmark@1b3d3f6626ac9f86041a1ffd99818b31f0982dbf5ce4d18314df0552760e2339 -->

* `APosteriori.PaperSpec.rem_joint_admiss` (`B:subsec:benchmark-protocol`). body.tex 1004–1007: "The
  scalar experiments also test κ_F = κ_B ∈ {0.3, 2} and, separately, zero exogenous diffusion σ₀ =
  0. The vector cases cover m < n, m = n and m > n. Remark D.1 verifies Assumption (A4) for these
  choices, with positive interior coercivity constants and α = 1." Remark D.1 (appendices.tex
  1337–1385) gives (A4) with "β₁ = min{κ_F, λ_min(M)}, β₂ = min{κ_B, λ_min(M)}, α = 1", M = [[κ_B +
  c̄, −|ā|√c_G/2], [−|ā|√c_G/2, κ_F]], "provided κ_B ≥ 0, with κ_B > 0 when m > n, and ḡ ≥ 0",
  together with L, L_μ and ω ≡ 0. The proposition: for n, m ≥ 1, T > 0, any σ-finite ν, rank G =
  min(m, n), Lean β₁ > 0, β₂ ≥ 0 with β₂ > 0 when n < m, Gbar ≥ 0 and ā²c_G/4 < (β₂ + c̄)β₁, with
  lam = benchLambdaMin = λ_min of lambdaMin2(β₂ + c̄, −ā√c_G/2, β₁): 0 < lam, Assumption 2.3 with
  the printed L, Assumption25 … G 1 (min β₁ lam) (min β₂ lam) (argument order G, α, β₁, β₂:
  Assumptions.lean 192), Convention 3.1 on every grid, Assumption C.1 with the printed L_μ, and ω ≡
  0. Notation check: the Lean β₁, β₂ are the feedback constants κ_F, κ_B (they enter benchCoeffs and
  M exactly where κ_F, κ_B are printed); the (A4) constants are the separate terms min β₁ lam, min
  β₂ lam, which are Remark D.1's β₁ = min{κ_F, λ_min}, β₂ = min{κ_B, λ_min}. Correspondence with
  1004–1007: σ₀ is arbitrary, so σ₀ = 0 is covered; G of any shape of full rank covers m < n, m = n,
  m > n; α = 1; the interior constants min(κ, lam) are positive when κ_F, κ_B > 0 (all reported
  settings) since lam > 0. The determinant condition with κ_F > 0 is Sylvester's criterion (κ_B + c̄
  > 0 follows). That the reported settings meet the hypotheses is tab_certcard_scalar and
  tab_certcard_rank_geometry. Representation choices: broader in ν, h₀, T and parameters; the extra
  conjuncts (L, L_μ, ω ≡ 0, Convention 3.1) are printed in Remark D.1, to which the sentence defers.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_joint_admiss ed839d34f480cba1c32a2491ca4778f8 by=claude-author source=B:subsec:benchmark-protocol@001768207b9d65318a77ecba5b9c82ef8f50afea0a1c26e34dcbe1557f7caf79 -->

* `APosteriori.PaperSpec.tab_certcard_scalar` (`B:subsec:benchmark-protocol`). body.tex 976–983 and
  1004–1007: the base scalar data n = m = d = 1, G = `apocert.G` = 1, κ_F = κ_B = `apocert.betaOne`
  = 1, ā = c̄ = ḡ = `apocert.coupling` = 0.2, and the tested κ_F = κ_B ∈ {`apocert.betaWeak`,
  `apocert.betaStrong`} = {0.3, 2} (results-macros.tex 3, 5–8), with "Remark D.1 verifies Assumption
  (A4) for these choices, with positive interior coercivity constants and α = 1". The proposition:
  for any σ-finite ν, T > 0, σ₀, h₀ and β ∈ {1, 2, 3/10}, with lam = β + (1 − √2)/10: 0 < lam,
  benchLambdaMin 1 (1/5) (1/5) β β = lam, Assumption25 … 1 1 lam lam (benchCoeffs ν 1 (1/5) (1/5)
  (1/5) β β σ₀ h₀), 0 < β and 0 < 1/5. Check: at c_G = 1 the matrix M = [[β + 0.2, −0.1], [−0.1, β]]
  has eigenvalues β + 0.1 ± 0.1√2, so λ_min = β + (1 − √2)/10 (0.9586, 1.9586, 0.2586 > 0), and
  min{β, λ_min} = λ_min, which is why both (A4) constants are lam. Notation check: β enters
  benchCoeffs in the κ_F and κ_B slots (κ_F = κ_B = β); the (A4) constants are lam, distinct from β.
  The values 1, 2, 3/10, 1/5, G = 1 are exactly the macros. Representation choices: σ₀ arbitrary (σ₀
  = 0.5 and σ₀ = 0 both covered), ν and h₀ general (the single mark of mass 1 an instance), T
  general; 0.3 as 3/10 and 0.2 as 1/5. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.tab_certcard_scalar ed839d34f480cba133cb38b53eab430e by=claude-author source=B:subsec:benchmark-protocol@001768207b9d65318a77ecba5b9c82ef8f50afea0a1c26e34dcbe1557f7caf79 -->

* `APosteriori.PaperSpec.tab_certcard_rank_geometry` (`B:subsec:benchmark-protocol`). body.tex
  984–1005: the vector cases with ā = c̄ = ḡ = `vector.coupling` = 0.15, κ_F = κ_B =
  `vector.betaOne` = 1, and the matrices (n, m) = (2, 1): G = (`vector.G.mltn.11`, `.12`) = (1,
  0.5); (2, 2): [[1, 0.3], [0.2, 1]] (`vector.G.meqn.*`); (1, 2): (1, 0.5)ᵀ (`vector.G.mgtn.*`)
  (results-macros.tex 13–31); "The vector cases cover m < n, m = n and m > n. Remark D.1 verifies
  (A4) for these choices". The proposition: Gwide = !![1, 1/2] (1×2), Gsquare = !![1, 3/10; 1/5, 1],
  Gtall = !![1; 1/2] (2×1) have ranks 1, 2, 1, each satisfies (3/20)²c_G/4 < (1 + 3/20)·1 with c_G =
  s_min⁻², and 0 < 1, 0 < 3/20. The matrices are the printed ones with G ∈ ℝ^{m×n} (wide for m < n,
  tall for m > n), full rank, the determinant condition (κ_B + c̄)κ_F > ā²c_G/4 at κ_F = κ_B = 1 and
  ā = c̄ = 0.15, and κ_B = 1 > 0, ḡ = 0.15 > 0: with rem_joint_admiss these give (A4) with α = 1 and
  positive constants for each rank case. Notation: the "1" factors are κ_F, κ_B. The printed s_min
  and c_G columns are not stated here (they belong to B:macros:settings); I checked them against the
  matrices: GGᵀ = 1.25 for the wide and GᵀG = 1.25 for the tall case (s_min = √1.25, c_G = 0.8), and
  for the square case λ_min(GᵀG) = 0.5643754, s_min = 0.7512492, c_G = 1.771870, matching 0.75125
  and 1.7719. Representation choices: 0.5, 0.3, 0.2, 0.15 as 1/2, 3/10, 1/5, 3/20; the conclusion
  (A4) obtained through rem_joint_admiss rather than stated here. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.tab_certcard_rank_geometry ed839d34f480cba1f821d495c5d2f2f7 by=claude-author source=B:subsec:benchmark-protocol@001768207b9d65318a77ecba5b9c82ef8f50afea0a1c26e34dcbe1557f7caf79 -->

* `APosteriori.PaperSpec.sec8_riccati_affine` (`B:sec8:riccati-ref`, `B:ssec:nigmark`). body.tex
  1009–1011: "The exact discrete solution has the affine form Y^π_i = P_i X^π_i + p_i, P_N = G", P_i
  given by (6.2) at 1029–1032, "P_i = (I + κ_F τ P_{i+1}Gᵀ)⁻¹(P_{i+1} + κ_B τ G)"; and in §6.1.5
  (1284–1288) "Along the exact reference, the coefficients of Section 6.1.4, with χ replaced by
  χ_NIG" for ν = Σ_j δ_j ⊗ ν₀. The proposition: in the standing setting (Lévy driver with mark
  measure ν σ-finite on a countably generated E, enlarged filtration with an independent 𝒢₀, grid τ
  = T/N > 0), for every G ∈ ℝ^{m×n}, all ā, c̄, Ḡ, Lean β₁, β₂ ≥ 0, σ₀, h₀ ∈ L²(ν; ℝⁿ), every Pr
  with Pr_N = G and Pr_i = (1 + (β₁·T/N)(Pr_{i+1}Gᵀ))⁻¹(Pr_{i+1} + (β₂·T/N)G), and every vector
  tuple solving the scheme and following benchCoeffs: at every node there is a deterministic p ∈ ℝᵐ
  with Y_i = Pr_i X_i + p a.s., coordinatewise. Notation check: β₁·τ multiplies Pr_{i+1}Gᵀ and β₂·τ
  multiplies G, so Lean β₁, β₂ are κ_F, κ_B of (6.2); no (A4) constant appears. Representation
  choices: "the exact discrete solution" as every exact solution (no uniqueness needed); broader in
  G, ν, h₀, grid and coefficients, the §6.1.1 data and the NIG mark space (count ⊗ ν₀, σ-finite)
  instances; the matrix inverse is Lean's total inverse, invertibility being sec8_riccati_solvable.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_riccati_affine ed839d34f480cba13493cc61aa553723 by=claude-author source=B:sec8:riccati-ref@06ad8977dec323c219fd3d98af6b175cab51d1739363afe5c4b4ceba284f2ee3 source=B:ssec:nigmark@3c785ab5299a126fff791d6d0ce6f4e2d26f1320e5596969f489829df78ca8d5 -->

* `APosteriori.PaperSpec.sec8_riccati_centred` (`B:sec8:riccati-ref`). body.tex 1013–1017: "By
  centring and uniqueness, 𝔼X^π_i = 𝔼Y^π_i = 0, and hence p_i = 0", the centred datum being X₀ ~
  `apocert.xZeroLaw` = N(0, 1) (979). The proposition: in the standing setting, for every G, ā, c̄,
  Ḡ ≥ 0 and Lean β₁, β₂ ≥ 0, σ₀, h₀, every grid, every square-integrable 𝒢₀-measurable ξ₀ with 𝔼ξ₀ =
  0, Pr the recursion (6.2) (β₁τ, β₂τ = κ_Fτ, κ_Bτ), and every exact discrete solution with X₀ = ξ₀
  a.s.: Y_i = Pr_i X_i a.s. at every node and coordinate. That is "p_i = 0" for the centred
  benchmark. Notation: β₁, β₂ are κ_F, κ_B; the printed data (couplings 0.2 or 0.15, κ ∈ {0.3, 1,
  2}) are all nonnegative, so every reported setting is an instance. Representation choices:
  "centring" as 𝔼ξ₀ = 0 (Gaussianity unused); "uniqueness" is not a hypothesis, it is used inside
  the proof (discrete uniqueness for nonnegative data); the intermediate 𝔼X^π_i = 𝔼Y^π_i = 0 is not
  a conjunct: it is the route to p_i = 0, and it follows back from Y_i = P_iX_i and the mean of the
  forward step, which is linear in (𝔼X_i, 𝔼Y_i) and starts at 0 (see Findings). Broader than printed
  in every parameter. Verdict: faithful with representation choices.
  <!-- retired spec-review: APosteriori.PaperSpec.sec8_riccati_centred ed839d34f480cba1bdb80cbb9db287e1 by=claude-author source=B:sec8:riccati-ref@06ad8977dec323c219fd3d98af6b175cab51d1739363afe5c4b4ceba284f2ee3 -->

* `APosteriori.PaperSpec.sec8_riccati_feedback` (`B:sec8:riccati-ref`). body.tex 1033–1048: the
  centred increment has two representations, "By Lemma 3.3, Z^π_i = P_{i+1}σ_i, U^π_i = P_{i+1}h_i",
  and "σ_i = σ₀ − κ_F GᵀZ^π_i, h_i = h₀ − κ_F GᵀU^π_i". The proposition: under the hypotheses of
  sec8_riccati_affine, at every step, a.s., (I + β₁P_{i+1}Gᵀ)Z_i = P_{i+1}σ₀ (Z_i the m×d matrix of
  Brownian components, σ₀ as an n×d matrix) and, for ν-a.e. e, (I + β₁P_{i+1}Gᵀ)U_i(e) =
  P_{i+1}h₀(e). Substituting σ_i, h_i in Z_i = P_{i+1}σ_i gives Z_i + κ_F P_{i+1}GᵀZ_i = P_{i+1}σ₀,
  and likewise for U: the proposition states the two identifications of 1043 after the substitution
  of 1047. Notation check: β₁ is κ_F here (it multiplies P_{i+1}Gᵀ, without τ). Representation
  choices: the identifications stated in the substituted form; the Lemma 3.3 step and ΔM_i = 0 are
  not conjuncts (the latter is sec8_affine_M_zero); broader as for sec8_riccati_affine. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_riccati_feedback ed839d34f480cba14bb729e879ad7f5f by=claude-author source=B:sec8:riccati-ref@06ad8977dec323c219fd3d98af6b175cab51d1739363afe5c4b4ceba284f2ee3 -->

* `APosteriori.PaperSpec.sec8_riccati_feedback_explicit` (`B:sec8:riccati-ref`, `B:ssec:nigmark`).
  body.tex 1049–1055: "Solving for the integrands gives Z^π_i = (I + κ_F P_{i+1}Gᵀ)⁻¹P_{i+1}σ₀,
  U^π_i = (I + κ_F P_{i+1}Gᵀ)⁻¹P_{i+1}h₀"; §6.1.5 uses the same coefficients with χ_NIG (1284–1288).
  The proposition: under the hypotheses of sec8_riccati_affine, at every step, a.s., Z_i = (1 +
  β₁(P_{i+1}Gᵀ))⁻¹P_{i+1}σ₀ and, ν-a.e., U_i(e) = ((1 + β₁(P_{i+1}Gᵀ))⁻¹P_{i+1}) h₀(e). Exactly the
  printed display with Lean β₁ = κ_F. Representation choices: as for sec8_riccati_affine (general ν,
  so the NIG marks count ⊗ ν₀ and h₀ = hχ_NIG are an instance; the printed h₀ is the floor field);
  the inverse is meaningful by sec8_riccati_solvable. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_riccati_feedback_explicit ed839d34f480cba1a706663165d983d6 by=claude-author source=B:sec8:riccati-ref@06ad8977dec323c219fd3d98af6b175cab51d1739363afe5c4b4ceba284f2ee3 source=B:ssec:nigmark@3c785ab5299a126fff791d6d0ce6f4e2d26f1320e5596969f489829df78ca8d5 -->

* `APosteriori.PaperSpec.sec8_riccati_solvable` (`B:sec8:riccati-ref`). body.tex 1056–1057: "Both
  matrices inverted above are invertible along the positive Riccati branch (Appendix A.3)", the
  matrices being I + κ_Fτ P_{i+1}Gᵀ of (6.2) and I + κ_F P_{i+1}Gᵀ of 1052–1053. The proposition:
  for any ν, T/N > 0, G, Lean β₁, β₂ ≥ 0, σ₀, h₀, and Pr the recursion with Pr_N = G: at every step
  P_{i+1}Gᵀ is positive semidefinite (symmetric), every point of the spectrum of I + β₁P_{i+1}Gᵀ is
  at least 1, and the systems (I + β₁P_{i+1}Gᵀ)Z = P_{i+1}σ₀ and (I + β₁P_{i+1}Gᵀ)U(e) =
  P_{i+1}h₀(e) have unique solutions Z ∈ ℝ^{m×d}, U ∈ L²(ν; ℝᵐ). The second conjunct is the
  invertibility of the feedback matrix of 1052–1053 (β₁ = κ_F); the invertibility of the (6.2)
  matrix is not a separate conjunct but is immediate from the first: with S = P_{i+1}Gᵀ positive
  semidefinite and κ_Fτ ≥ 0, I + κ_FτS is positive definite with spectrum in [1, ∞). "Along the
  positive Riccati branch" is read as the branch the recursion produces from P_N = G for κ_F, κ_B ≥
  0, which the proposition covers in full (broader than the reported settings). Representation
  choices: the τ-matrix through the PSD conjunct (Findings); the unique solvability is the form of
  the invertibility used for Z and U. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_riccati_solvable ed839d34f480cba1ba8d4b667c6cf2db by=claude-author source=B:sec8:riccati-ref@06ad8977dec323c219fd3d98af6b175cab51d1739363afe5c4b4ceba284f2ee3 -->

* `APosteriori.PaperSpec.sec8_affine_M_zero` (`B:sec8:Mmode`). body.tex 1043 and 1058: "ΔM^π_i = 0"
  and "Since every increment vanishes, M^π ≡ 0." The proposition: in the standing setting, for n, m
  ≥ 1, T > 0, every grid, every G, ā, c̄, Ḡ, Lean β₁, β₂ ≥ 0 (κ_F, κ_B), σ₀, h₀ and every exact
  discrete solution of benchCoeffs: (Θπ.bwd c).M k = 0 a.s. for every coordinate c and node k. The
  M-process with M₀ = 0 (HVecCand.M_zero) is identically zero exactly when every increment vanishes.
  Representation choices: broader in G, ν, grid and coefficients (the reported settings instances).
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_affine_M_zero ed839d34f480cba1020b95e2a594d96d by=claude-author source=B:sec8:Mmode@eb0513c299609c8a5f778318e1313bee6de1f3383c884d5701e0accffb17651b -->

* `APosteriori.PaperSpec.sec8_Mmode` (`B:sec8:Mmode`). body.tex 1058–1062: "Perturbing only M gives
  Dπ = Eπ = 𝔼|M̂_N|², so the effectivity is one." The proposition: in the standing setting, for any
  coefficient system C, any exact discrete solution Θπ of C whose M vanishes, and any candidate Θ
  (an HVecCand, whose M is square-integrable, adapted, a martingale started at 0 and orthogonal to
  every stochastic integral, HVecBare.lean 81–105) with the X, Y and integrands of Θπ: Dπ = Σ_c
  𝔼|M̂_{c,N}|² and Eπ (with X̂₀ = X^π₀) = Σ_c 𝔼|M̂_{c,N}|². With M^π ≡ 0 (sec8_affine_M_zero) the
  candidate differs from the exact tuple only in M, so this is "perturbing only M", and Σ_c
  𝔼|M̂_{c,N}|² is 𝔼|M̂_N|². Representation choices: "the effectivity is one" read from Dπ = Eπ
  (ratio one whenever the perturbation is nonzero; not stated as a quotient); broader: every
  coefficient system with vanishing exact martingale, the linear benchmark an instance; the
  protocol's increment ε((ΔW)² − τ)/√(2τ) is an admissible M (centred, orthogonal to ΔW and to the
  Poisson increments), which is the protocol, not the clause. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_Mmode ed839d34f480cba1896e80480260aabd by=claude-author source=B:sec8:Mmode@eb0513c299609c8a5f778318e1313bee6de1f3383c884d5701e0accffb17651b -->

* `APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr` (`B:sec8:integrand-effectivity`).
  body.tex 1063–1067: "For nonzero perturbations confined to Z and U in the scalar benchmark,
  Appendix D.1 gives Dπ/Eπ = 1/(1 + κ_F²)." Appendix D.1 (appendices.tex 1101–1128): V_i, H_i
  arbitrary square-integrable ℱ_{t_i}-measurable, X, Y, M unchanged, A = Σ τ𝔼(|V_i|² + ‖H_i‖²), "Dπ
  = A, Eπ = (1 + κ_F²)A, Dπ/Eπ = (1 + κ_F²)⁻¹ (A > 0)". The proposition: in the standing setting
  with d = 1, for the scalar linear benchmark benchCoeffs ν 1 ā c̄ Ḡ β₁ β₂ σ₀ h₀ (n = m = 1, G = 1)
  with any ā, c̄, Ḡ, β₁, β₂, σ₀, any σ-finite ν and h₀ ∈ L²(ν), an exact solution Θπ with initial
  datum ξ₀, and a candidate Θ with X, Y, M a.s. those of Θπ (its integrand pair (Ẑ, Û) ∈ ℝ ⊕₂ L²(ν)
  free): if A = Σ_i τ Σ_c 𝔼‖Ẑ_i − Z_i‖² > 0 then Eπ > 0 and Dπ/Eπ = 1/(1 + β₁²). Notation check: β₁
  is the feedback constant of σ = σ₀ − β₁Z, h = h₀ − β₁U, i.e. κ_F; κ_B (Lean β₂) is free,
  consistent with the printed ratio depending on κ_F only. "Nonzero" is A > 0; "confined to Z and U"
  is the X, Y, M hypotheses; "the scalar benchmark" is G = 1, n = m = d = 1. Representation choices:
  broader in ν and h₀ (the single mark of 971/981 an instance, the deterministic profile of Appendix
  D.1 included) and in ā, c̄, Ḡ, κ_B, σ₀, grid. The identity needs G = 1, which the printed scalar
  benchmark has. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr ed839d34f480cba18513cc687a8742c2 by=claude-author source=B:sec8:integrand-effectivity@0095688b5853a93618c01d7b3349a46fe3a4989fa0556f5cc2fe89e67388e738 -->

* `APosteriori.PaperSpec.sec8_fulllaw_reference` (`B:ssec:fulllaw-setup`). body.tex 1135–1160: G =
  1, b = 𝔪 − κ_F Y, σ = σ₀ − κ_F Z, h = h₀ − κ_F U, f = κ_B X, g = x, 𝔪 = λ_X𝔼X + λ_Y𝔼Y + λ_Z𝔼Z +
  λ_U𝔼∫U dν; "The exact discrete solution has the affine form Y^π_i = A_iX^π_i + C_i, where A_i
  satisfies (6.2)", and the recursion 𝔪_i = λ_X x̄_i + λ_Y(A_i x̄_i + C_i) + λ_Z Z_i + λ_U ν(E) U_i,
  x̄_{i+1} = x̄_i + τ(𝔪_i − κ_F(A_i x̄_i + C_i)), (1 + κ_Fτ A_{i+1})C_i = C_{i+1} + τA_{i+1}𝔪_i, x̄₀
  = 𝔼X₀, C_N = 0. The proposition: in the standing setting with d = 1 and finite ν, for Lean β₁, β₂
  ≥ 0, any λ's, σ₀, h₀, A with A_N = 1, A_i = (A_{i+1} + τβ₂)/(1 + τβ₁A_{i+1}) ((6.2) at G = 1), and
  every exact solution of correctedFullTupleCoeffs (BenchmarkFullTuple.lean 157–162: b = 𝔪(μ) − β₁y,
  σ = σ₀ − β₁z, h = h₀ − β₁u, f = β₂x, g = x): the denominators are ≥ 1; there is C with C_N = 0 and
  Y_k = A_kX_k + C_k a.s.; Z_i = κ_{i+1}σ₀, U_i = κ_{i+1}h₀ (κ = A/(1 + β₁A)); M = 0; and with x̄_k
  = 𝔼X_k and 𝔪_i = λ_X x̄_i + λ_Y(A_i x̄_i + C_i) + λ_Zκ_{i+1}σ₀ + λ_Uκ_{i+1}∫h₀dν, the two printed
  recursions hold. Notation check: β₁ multiplies Y, Z, U and the τA_{i+1} term, β₂ multiplies X:
  they are κ_F, κ_B. The term λ_Uκ_{i+1}∫h₀dν is λ_U∫U_i dν, which is the printed λ_Uν(E)U_i for a
  constant h₀ (single mark). Representation choices: Z_i, U_i, M as explicit deterministic feedbacks
  (they are what the printed 𝔪_i reads; their formula is that of 1052–1055 at G = 1); broader in
  finite ν, h₀ and parameters, the data of 1142–1143 (`fulllaw.*`, `\flLamVal`) an instance; "Picard
  iteration" is the numerical method, not a claim. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_fulllaw_reference ed839d34f480cba1c05ee7d770370ab6 by=claude-author source=B:ssec:fulllaw-setup@01dec40d3ab6269125ecc3a82a909bd96ea05ba258375bf05fcf692452bc3511 -->

* `APosteriori.PaperSpec.fulllaw_certificate_assumption25` (`B:ssec:fulllaw-setup`). body.tex
  1161–1162: "Remark D.2 verifies Assumption (A4) for this benchmark, with λ_min ≥ 0.84". Remark D.2
  (appendices.tex 1388–1420): the 4×4 matrix M with rows (κ_B, −λ_X√c_G/2, 0, 0), (−λ_X√c_G/2, κ_F −
  λ_Y, −λ_Z/2, −λ_Uν(E)/2), (0, −λ_Z/2, κ_F, 0), (0, −λ_Uν(E)/2, 0, κ_Fν(E)). The proposition: for
  finite ν with ν(E) > 0, T, Lean β₁, β₂ > 0, any λ's, σ₀, h₀: if fulllawDissipation β₁ β₂ ν(E) 1
  λ_X λ_Y λ_Z λ_U is positive definite, there are b₁, b₂ > 0 with Assumption25 … 1 1 b₁ b₂
  (correctedFullTupleCoeffs ν β₁ β₂ …). fulllawDissipation (AppD.lean 32–36) is the printed M with
  β₂ at (1,1) and β₁ at (2,2), (3,3), (4,4): β₂ = κ_B, β₁ = κ_F, matching their roles in the
  coefficients; c_G = 1 for G = 1. The (A4) constants are the separate b₁, b₂ and α = 1.
  Correspondence: positive definiteness at the printed data is rem_fulllaw_dissipation_min_corr
  (λ_min > 0.84 > 0); this clause turns it into (A4). Representation choices: the (A4) constants
  existential (the Remark gives none explicitly); broader in ν, parameters. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.fulllaw_certificate_assumption25 ed839d34f480cba18b44bb63af641258 by=claude-author source=B:ssec:fulllaw-setup@01dec40d3ab6269125ecc3a82a909bd96ea05ba258375bf05fcf692452bc3511 -->

* `APosteriori.PaperSpec.rem_fulllaw_dissipation_min_corr` (`B:ssec:fulllaw-setup`). body.tex 1162:
  "λ_min ≥ \monoFullLawVal", `\monoFullLawVal` = 0.84 (figs/aposteriori_mono.tex 4), at the data κ_F
  = κ_B = `fulllaw.betaOne` = 1, ν(E) = `fulllaw.nuE` = 1, G = 1, (λ_X, λ_Y, λ_Z, λ_U) = `\flLamVal`
  = (0.15, 0.10, 0.08, 0.06) (figs/aposteriori_fulllaw.tex 5). The proposition: (38 − √17)/40 is the
  least element of the spectrum of fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06, and 0.84 < (38 −
  √17)/40. I checked: the determinant of M − λI vanishes at λ = (38 ∓ √17)/40 and at 1 (numerically
  ≈ 1e−20), so the spectrum is {1, 1, 0.8469224, 1.0530776}, least 0.8469224 > 0.84. The arguments
  are in the printed order (κ_F = κ_B = 1, ν(E) = 1, c_G = 1, then the λ's). Representation: "λ_min
  ≥ 0.84" as the exact minimum together with a strict bound (stronger than printed, the printed
  bound a consequence). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_fulllaw_dissipation_min_corr ed839d34f480cba10c6fe7f963a8d0cc by=claude-author source=B:ssec:fulllaw-setup@01dec40d3ab6269125ecc3a82a909bd96ea05ba258375bf05fcf692452bc3511 -->

* `APosteriori.PaperSpec.sec8_sine_monotonicity` (`B:ssec:sine`). body.tex 1166–1186: X_{i+1} = X_i
  + σ₀ΔW_i + h₀ΔÑ_i, f(x) = κ_Bx, g(x) = ax + c_sin sin(kx), κ_F = 0; "Since g′(x) = a + c_sin k
  cos(kx) ≥ a − c_sin k = 0.4, Assumption (A4) holds with α = 0.4, β₁ = 0 and β₂ = 0.5". The
  proposition: for any σ-finite ν, T, Lean β₂, a, ε, k, σ₀, h₀ with ε, k ≥ 0, a − εk > 0, β₂ > 0: a
  − εk ≤ a + εk cos(kx) for all x, and Assumption25 … 1 (a − εk) 0 β₂ (sineCoeffs ν β₂ a ε k σ₀ h₀).
  sineCoeffs (BenchmarkSine.lean 42–47) is b = 0, σ = σ₀, h = h₀, f = β₂x, g = ax + ε sin(kx): the
  printed system with κ_F = 0, c_sin = ε and the coefficient κ_B = Lean β₂. Notation check: here the
  same number appears twice, as the coefficient κ_B (sineCoeffs argument) and as the (A4) constant
  β₂ (last Assumption25 constant), and the (A4) β₁ = 0; the paper also makes β₂ = κ_B = 0.5 and β₁ =
  0 (1175, 1186), so the identification is the printed one. Representation choices: general a, ε, k,
  ν, h₀, σ₀ under the stated sign conditions, the printed data an instance (sec8_sine_printed_data).
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_monotonicity ed839d34f480cba1bda3dfca3f4692c7 by=claude-author source=B:ssec:sine@16a192ff5c35e723130967f108079bd9744273e44eb480f01c4987d8c5ecc7c3 -->

* `APosteriori.PaperSpec.sec8_sine_reference` (`B:ssec:sine`). body.tex 1188–1199: φ :=
  𝔼e^{ik(σ₀ΔW_i + h₀ΔÑ_i)}, Ψ_i := φ^{N−i}, A_i := a + κ_B(T − t_i), "Y^π_i = A_iX_i + c_sin Im(Ψ_i
  e^{ikX_i})", with Z, U, ΔM "given by the one-step decomposition of Lemma 3.3". The proposition: in
  the standing setting with d = 1, for T > 0, any β₂, a, ε, k, σ₀, h₀, every grid and every exact
  solution of sineCoeffs: Y_j = sineYbar(X)_j a.s. at every node, Z_i = sineZbar(X)_i a.s., and ΔM_i
  = sineDMbar a.s. sineYbar (BenchmarkSineValue.lean 127–130) is (a + β₂(T − iτ))X_i + ε
  Im(φ(k)^{N−i}e^{ikX_i}) with φ(k) = exp(τψ(k)), ψ the Lévy exponent of (σ₀, h₀): this is the
  printed A_i, Ψ_i, and φ = 𝔼e^{ik(σ₀ΔW + h₀ΔÑ)} by the Lévy–Khintchine formula for one cell. Lean
  β₂ is κ_B. sineZbar, sineDMbar are explicit forms of the integrand pair and martingale increment
  that the paper leaves to Lemma 3.3; the passage asserts only that they are given by it.
  Representation choices: the Lemma 3.3 decomposition written out (the formaliser's closed forms);
  broader in ν, data and grid. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_reference ed839d34f480cba1aa37f85393b43c0b by=claude-author source=B:ssec:sine@16a192ff5c35e723130967f108079bd9744273e44eb480f01c4987d8c5ecc7c3 -->

* `APosteriori.PaperSpec.sec8_sine_nonzero_M` (`B:ssec:sine`). body.tex 1188: "The nonlinear
  terminal datum yields M^π ≠ 0." The proposition: in the standing setting with d = 1, for T > 0,
  any β₂, a, σ₀, h₀, every grid, ε ≠ 0, k ≠ 0, and σ₀ ≠ 0 or sin(kh₀) not ν-a.e. zero: every exact
  solution of sineCoeffs has 𝔼|M_N|² > 0. M^π ≠ 0 is read as 𝔼|M_N|² > 0 (equivalently, M not a.s.
  zero at N); the nondegeneracy hypotheses are the formaliser's and hold at the printed data (c_sin
  k = 0.6 ≠ 0, σ₀ = 0.4 ≠ 0: sec8_sine_printed_data). Lean β₂ is κ_B (arbitrary here).
  Representation choices: "≠ 0" as positive terminal energy; broader in data and grid (every N ≥ 1,
  every initial law). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_nonzero_M ed839d34f480cba12b530aff6a001b98 by=claude-author source=B:ssec:sine@16a192ff5c35e723130967f108079bd9744273e44eb480f01c4987d8c5ecc7c3 -->

* `APosteriori.PaperSpec.sec8_sine_printed_data` (`B:ssec:sine`). body.tex 1173–1186 with
  results-macros.tex 39–46 and figs/aposteriori_sine.tex 5–6: a = `sine.a` = 1, c_sin = `sine.csin`
  = 0.3, k = `sine.k` = 2, κ_F = 0, κ_B = `\sineBetaTwoVal` = 0.5, σ₀ = `sine.sigmaZero` = 0.4, h₀ =
  `sine.hZero` = 0.3, ν(E) = `sine.nuE` = 1, T = `sine.T` = 1, X₀ ~ N(0.3, 0.5²); "g′(x) ≥ a − c_sin
  k = 0.4, (A4) holds with α = 0.4 (`\sineAlphaVal`), β₁ = 0 and β₂ = 0.5"; "M^π ≠ 0". The
  proposition: for any countably generated E and mark e₀, with σ₀ the 1×1 matrix 2/5 and h₀ the
  constant 3/10 in L²(δ_{e₀}): (3/10)·2 ≠ 0, σ₀ ≠ 0, 1 − (3/10)·2 = 2/5 > 0; on every filtered
  probability space 2/5 ≤ 1 + 0.6 cos(2x) for all x and Assumption25 … 1 1 (2/5) 0 (1/2) (sineCoeffs
  δ_{e₀} (1/2) 1 (3/10) 2 σ₀ h₀); and every exact solution on every grid of the horizon T = 1 has
  𝔼|M_N|² > 0. Each value matches its macro (0.4 = 2/5, 0.3 = 3/10, 0.5 = 1/2); the sineCoeffs
  argument 1/2 is the coefficient κ_B and the last Assumption25 constant 1/2 the (A4) β₂, both
  printed as 0.5. Representation choices: ν(E) = 1 as a single unit mark δ_{e₀}; the initial law
  left free (every initial datum, N(0.3, 0.5²) included); c_sin k ≠ 0 and σ₀ ≠ 0 are facts of the
  data that the M ≠ 0 conclusion uses. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_printed_data ed839d34f480cba156e51ba65f7d6a3a by=claude-author source=B:ssec:sine@16a192ff5c35e723130967f108079bd9744273e44eb480f01c4987d8c5ecc7c3 -->

* `APosteriori.PaperSpec.sec8_contmark_basis` (`B:ssec:contmark`). body.tex 1205 and 1216–1224: ν =
  Λde on [0, 1], Λ = `\contLambdaVal` = 1; "We use the orthonormal cosine basis φ₀ := 1, φ_j := √2
  cos(jπe), j ≥ 1, of L²([0, 1], de). Since ⟨χ, φ₂⟩_{L²_ν} = 0, the two U-perturbations are …", χ =
  1 + (√2/2)cos(πe). The proposition: for every Λ > 0, with ν = Λ·Leb|[0,1] on ℝ and cosBasis the
  printed φ_j: every φ_j is in L²(ν); ∫φ_jφ_k dν = Λδ_{jk}; χ = φ₀ + ½φ₁ pointwise; ∫φ_jχ dν = 0 for
  every j ≥ 2. At Λ = 1 the Gram conjunct is orthonormality in L²(de); the last conjunct at j = 2 is
  ⟨χ, φ₂⟩ = 0. Representation choices: orthonormality in L²(de) stated through the Gram ΛI in L²(ν);
  completeness of the system ("basis") is not stated, and no printed computation uses it (it names
  coordinates; Findings); χ = φ₀ + ½φ₁ is the expansion behind the orthogonality, and j ≥ 2 is
  broader than φ₂; Λ general. No κ appears. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_contmark_basis ed839d34f480cba1af87957220dcc8ea by=claude-author source=B:ssec:contmark@3bc27e24d8b3ebf5d2b784c6177fbbdd64e62e73aa1518a279b38f9b4c9a3fd0 -->

* `APosteriori.PaperSpec.sec8_contmark_single_mark` (`B:ssec:contmark`). body.tex 1230: "The second
  is an off-profile mark-shape perturbation, absent in the single-mark benchmark." The proposition:
  for every measure ν with dim L²(ν) ≤ 1 and every nonzero χ ∈ L²(ν), every element of L²(ν) is a
  multiple of χ and every δ ⊥ χ is zero; and L²(c·δ_{e₀}) has dimension at most 1 for every mark e₀
  and mass c. In the single-mark benchmark (971) the only perturbation orthogonal to the profile is
  zero, so an off-profile mark-shape perturbation does not exist there: this is "absent".
  Representation choices: "off-profile" as orthogonal to the profile in L²(ν); the dimension bound
  as the mechanism; general E and mass. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_contmark_single_mark ed839d34f480cba16fd36f12ed534eee by=claude-author source=B:ssec:contmark@3bc27e24d8b3ebf5d2b784c6177fbbdd64e62e73aa1518a279b38f9b4c9a3fd0 -->

* `APosteriori.PaperSpec.sec8_nig_asymptotic` (`B:ssec:nigmark`). body.tex 1251–1255: ν₀(de) =
  (δα/π)K₁(α|e|)/|e| de, α = δ = 1; "The small-jump asymptotic K₁(z) ~ z⁻¹ as z ↓ 0 gives ∫|e|ν₀(de)
  = ∞ and ν₀(ℝ∖{0}) = ∞". The proposition: zK₁(z) → 1 as z → 0⁺, with nigK1 z = ∫_0^∞ e^{−z cosh t}
  cosh t dt (the integral representation of K₁), and, for α, δ > 0, e²·nigDensity α δ e → δ/π as e →
  0 (e ≠ 0), nigDensity being (δα/π)K₁(α|e|)/|e| off the origin. The first conjunct is K₁(z) ~ z⁻¹;
  the second is its consequence for the density (e²ν₀-density → δ/π), from which the two infinities
  follow (stated in sec8_nig_moments). Representation choices: K₁ by its integral representation; α,
  δ general. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_asymptotic ed839d34f480cba1c1550c9966b42813 by=claude-author source=B:ssec:nigmark@3c785ab5299a126fff791d6d0ce6f4e2d26f1320e5596969f489829df78ca8d5 -->

* `APosteriori.PaperSpec.sec8_nig_moments` (`B:ssec:nigmark`). body.tex 1254–1258: "∫|e|ν₀(de) = ∞
  and ν₀(ℝ∖{0}) = ∞" and "∫e²ν₀(de) = δ/α = \nigTypeEnergyVal" (= 1, figs/aposteriori_nigmark.tex 8,
  at α = δ = 1). The proposition: for α, δ > 0, nigMeasure α δ (Lebesgue with the NIG density) is
  σ-finite, has no atom at 0, infinite total mass, ∫⁻|e| = ∞ and ∫⁻e² = δ/α. With no atom at 0,
  ν₀(ℝ) = ν₀(ℝ∖{0}); at α = δ = 1, δ/α = 1 as the macro prints. "Hence ν(E) = ∞" for the four types
  is sec8_nig_types. Representation choices: ν₀ as a measure on ℝ with zero mass at 0; moments as
  lower integrals; general α, δ. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_moments ed839d34f480cba1cfcde84c8ae19b9e by=claude-author source=B:ssec:nigmark@3c785ab5299a126fff791d6d0ce6f4e2d26f1320e5596969f489829df78ca8d5 -->

* `APosteriori.PaperSpec.sec8_nig_cutoff` (`B:ssec:nigmark`). body.tex 1262–1263: "For each mark
  type, the jump integral is the L² limit of its compensated truncations as the cutoff tends to
  zero." The proposition: for α, δ > 0 and every η > 0, e is ν₀-integrable on {|e| > η} with zero
  integral (the truncated compensator vanishes by symmetry), and ∫_{|e| ≤ η} e² dν₀ → 0 as η → 0⁺.
  These are the measure-level facts behind the printed limit: the compensated truncation is a
  compensated integral of e·1_{|e|>η} and its L² distance to the full jump integral is τ∫_{|e|≤η}e²
  dν₀ → 0; the process-level L² convergence itself is a conjunct of sec8_nig_process. Representation
  choices: symmetric cutoffs {|e| > η}; the statement split between this clause and
  sec8_nig_process, which together state the sentence. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_cutoff ed839d34f480cba1975abf47224aadbf by=claude-author source=B:ssec:nigmark@3c785ab5299a126fff791d6d0ce6f4e2d26f1320e5596969f489829df78ca8d5 -->

* `APosteriori.PaperSpec.sec8_nig_exponent` (`B:ssec:nigmark`). body.tex 1272–1273, the last
  equality: exp{δτ(α − √(α² + u²))} = exp{τ∫(cos(ue) − 1)ν₀(de)}. The proposition: for α, δ > 0 and
  every u, cos(ue) − 1 is ν₀-integrable and ∫(cos(ue) − 1)dν₀ = δ(α − √(α² + u²)); multiplying by τ
  and exponentiating gives the printed equality. Representation choices: stated without the factor τ
  and without exponentials; general α, δ; no first-moment assumption (ν₀ has none). Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_exponent ed839d34f480cba13b79c53a0e4afed1 by=claude-author source=B:ssec:nigmark@3c785ab5299a126fff791d6d0ce6f4e2d26f1320e5596969f489829df78ca8d5 -->

* `APosteriori.PaperSpec.sec8_nig_mixture` (`B:ssec:nigmark`). body.tex 1264–1275: "draw an
  inverse-Gaussian variable V with 𝔼V = δτ/α, shape(V) = (δτ)². Conditional on V, draw the increment
  S from N(0, V). … Then 𝔼e^{iuS} = 𝔼e^{−u²V/2} = exp{δτ(α − √(α² + u²))}". The proposition: for α,
  δ, τ > 0, nigMixMeasure α (δτ) is a probability measure, ∫e^{−u²v/2} d(nigMixMeasure) = exp{δτ(α −
  √(α² + u²))} for all u, and the characteristic function of √V·ξ under nigMixMeasure ⊗ N(0, 1) is
  the same exponential. nigMixDensity α a v = a/√(2πv³)·exp(aα − a²/(2v) − α²v/2) for v > 0; I
  checked it is the inverse-Gaussian density with mean a/α and shape a² (expanding −a²(v −
  a/α)²/(2(a/α)²v)), so with a = δτ it is the printed law of V. Representation choice: the printed
  conditional sampler "given V, S ~ N(0, V)" is the law V ⊗ₘ (v ↦ N(0, v)); its S-marginal is the
  law of √V·ξ with ξ ~ N(0, 1) independent of V, so the proposition's third conjunct computes
  𝔼e^{iuS} for the printed S; the first equality 𝔼e^{iuS} = 𝔼e^{−u²V/2} is the conditioning step and
  the second conjunct the second equality. No κ appears. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_mixture ed839d34f480cba181a9d7e0522a1942 by=claude-author source=B:ssec:nigmark@3c785ab5299a126fff791d6d0ce6f4e2d26f1320e5596969f489829df78ca8d5 -->

* `APosteriori.PaperSpec.sec8_nig_process` (`B:ssec:nigmark`). body.tex 1262–1263 and 1275: the jump
  integral of each type "is the L² limit of its compensated truncations as the cutoff tends to
  zero", and "S has exactly the law of a typewise compensated jump increment over one cell". The
  proposition: for α, δ > 0, ν₀ = nigMeasure α δ is σ-finite, and for every Poisson random measure
  with intensity ν₀ and every interval [a, b] with 0 ≤ a < b, the compensated integral J of e over
  (a, b] is in L², has mean 0 and variance (b − a)δ/α, the compensated integrals of e·1_{|e|>η}
  converge to J in L² as η → 0⁺, and the law of J equals that of √V·ξ with V ~ nigMixMeasure α (δ(b
  − a)) and ξ ~ N(0, 1) independent. With b − a = τ this is the printed equality in law (with the
  representation of nigMixMeasure noted in sec8_nig_mixture), and the fourth conjunct is the printed
  L² limit. Representation choices: one type, a general interval; mean and variance are supporting
  facts (consistent with ∫e²dν₀ = δ/α); the sampler's law in the √V·ξ form. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_process ed839d34f480cba1588671d19cbde0cd by=claude-author source=B:ssec:nigmark@3c785ab5299a126fff791d6d0ce6f4e2d26f1320e5596969f489829df78ca8d5 -->

* `APosteriori.PaperSpec.sec8_nig_independent_types` (`B:ssec:nigmark`). body.tex 1269–1270 and
  1275: "The pairs (V, S) are independent across cells and mark types and independent of W", and S
  has the law of "a typewise compensated jump increment". The proposition: for α, δ > 0 and every J,
  ν = count_J ⊗ ν₀ is σ-finite, and for every Poisson random measure with intensity ν and every [a,
  b], the J typewise compensated increments L_j are mutually independent and each has the law of
  √V·ξ (V ~ IG with a = δ(b − a)). This is the model-side counterpart of the sampler's independence
  across types: the joint law of the typewise increments of a cell is the product of the per-type
  sampler laws, so drawing the types independently reproduces it. Representation choices:
  independence across cells and of W is the sampler's construction, matched on the model side by the
  driver's independent increments and Brownian–Poisson independence, which this clause does not
  state (protocol); general J, α, δ. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_independent_types ed839d34f480cba1c7b8e5fdf1e02641 by=claude-author source=B:ssec:nigmark@3c785ab5299a126fff791d6d0ce6f4e2d26f1320e5596969f489829df78ca8d5 -->

* `APosteriori.PaperSpec.sec8_nig_types` (`B:ssec:nigmark`). body.tex 1245–1260, 1279 and 1289–1295:
  J = `\nigTypesVal` = 4 types, ν = Σ_j δ_j ⊗ ν₀ with α = δ, "hence ν(E) = ∞", "∫_E e²ν(de) = J",
  "q_j(k, e) := 1_{j=k}e, ⟨q_j, q_k⟩ = δ_{jk}", χ_NIG(j, e) = a_je with a = (1, 0.7, 0.4, 0)/√1.65,
  and the off-profile perturbation δU⊥ = ε1_{j=4}e. The proposition: for α > 0 and every J ≥ 1, with
  ν = count_J ⊗ NIG(α, δ = α): ν(univ) = ∞, ∫e²dν = J, ∫q_jq_k dν = δ_{jk}, and ∫(a_je)²dν = Σ_j
  a_j² for every a; and at J = 4, ∫q₄·χ_NIG dν = 0 with the printed a. The fourth type's
  orthogonality to χ_NIG is what makes 1_{j=4}e an off-profile direction. Representation choices: E
  = {1, …, J} × (ℝ∖{0}) as Fin J × ℝ with ν₀ atomless at 0; type 4 as index 3; the norm formula for
  χ-type fields is a supporting conjunct; δ = α general (α = δ = 1 printed). Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_types ed839d34f480cba13c1fcce313e6bdd9 by=claude-author source=B:ssec:nigmark@3c785ab5299a126fff791d6d0ce6f4e2d26f1320e5596969f489829df78ca8d5 -->

* `APosteriori.PaperSpec.sec8_nig_profile` (`B:ssec:nigmark`). body.tex 1281: "(a₁, a₂, a₃, a₄) =
  (1, 0.7, 0.4, 0)/√1.65". The proposition: with a_j = (1, 0.7, 0.4, 0)_j/√1.65, Σa_j² = 1 and a₄ =
  0. Check: 1 + 0.49 + 0.16 = 1.65. These are properties of the printed vector: the profile has unit
  norm (so with sec8_nig_types ‖χ_NIG‖ = 1) and no fourth-type component. Representation: 0.7, 0.4,
  1.65 as Lean decimals. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_profile ed839d34f480cba1781c836086231d35 by=claude-author source=B:ssec:nigmark@3c785ab5299a126fff791d6d0ce6f4e2d26f1320e5596969f489829df78ca8d5 -->

* `APosteriori.PaperSpec.sec8_nig_fields` (`B:ssec:nigmark`). body.tex 1284–1289: "Along the exact
  reference, the coefficients of Section 6.1.4, with χ replaced by χ_NIG, give h_i(j, e) = γ_ia_je,
  U^π_i(j, e) = u_ia_je for deterministic γ_i, u_i." The proposition: in the standing setting with
  marks Fin 4 × ℝ and ν = count ⊗ ν₀ (ν₀ any σ-finite measure on ℝ), for the scalar linear benchmark
  (G = 1) with Lean β₁, β₂ ≥ 0, any ā, c̄, Ḡ, σ₀, a floor h₀ = hχ_NIG ν-a.e., A the scalar (6.2)
  recursion with A_N = 1: Y_k = A_kX_k + p_k a.s., and a.s., ν-a.e., the forward jump coefficient
  along the solution is (h/(1 + β₁A_{i+1}))a_je and U_i = (A_{i+1}h/(1 + β₁A_{i+1}))a_je. Check: h_i
  = hχ_NIG − κ_F U_i = hχ_NIG(1 − κ_FA_{i+1}/(1 + κ_FA_{i+1})), so γ_i = h/(1 + κ_FA_{i+1}) and u_i
  = A_{i+1}h/(1 + κ_FA_{i+1}), deterministic. Notation: β₁ = κ_F (feedback of h), β₂ = κ_B (in the
  recursion). Representation choices: the deterministic γ_i, u_i given explicitly (the existential
  claim made concrete through the §6.1.4 formula); "the coefficients of Section 6.1.4" read as the
  scalar benchmark with floor hχ_NIG and the affine relation; ν₀ general (the NIG measure an
  instance). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_fields ed839d34f480cba1bfe1dd840c1b194c by=claude-author source=B:ssec:nigmark@3c785ab5299a126fff791d6d0ce6f4e2d26f1320e5596969f489829df78ca8d5 -->

* `APosteriori.PaperSpec.sec8_infmark_gram` (`B:ssec:infmark`). body.tex 1307–1315: "q_j(e) :=
  eφ_j(e). Then ⟨q_j, q_k⟩_{L²_ν} = Λ∫_0^1φ_jφ_k de = Λδ_{jk}", ν = Λe⁻²de on (0, 1], Λ =
  `\infLambdaVal` = 1. The proposition: for Λ > 0 and all j, k, q_j ∈ L²(nuInf Λ) and ∫q_jq_k
  d(nuInf Λ) = Λ if j = k, else 0, with nuInf Λ = Leb|(0,1] with density Λ/e²
  (BenchmarkInfActivity.lean 52) and weightedFeature j e = e·cosBasis j e. This is the printed Gram
  (the intermediate equality is the computation e²ν = Λde). Representation: ν on ℝ carried by (0,
  1]; Λ general. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_gram ed839d34f480cba1d2c252fa3d006ef8 by=claude-author source=B:ssec:infmark@2a56a6e074aa83a6b28682abbcdc1d4cf68db6770a020218a7de2db4d805d52d -->

* `APosteriori.PaperSpec.sec8_infmark_integrand` (`B:ssec:infmark`). body.tex 1317–1324: χ_∞ = eχ,
  V_J = span{q₀, …, q_{J−1}}, J = 4, and with the §6.1.4 coefficients, "the exact jump integrand is
  U^π_i(e) = (A_{i+1}h₀/(1 + κ_FA_{i+1}))χ_∞(e)". The proposition: in the standing setting with ν =
  nuInf Λ, for the scalar linear benchmark with Lean β₁, β₂ ≥ 0, any ā, c̄, Ḡ, σ₀, floor h₀ = hχ_∞
  ν-a.e., A the scalar (6.2) recursion: Y_k = A_kX_k + p_k a.s., and a.s., ν-a.e., U_i(e) =
  (A_{i+1}h/(1 + β₁A_{i+1}))χ_∞(e) = κ_ih q₀(e) + ½κ_ih q₁(e), κ_i = A_{i+1}/(1 + β₁A_{i+1}). The
  first form is the printed display with β₁ = κ_F; the second (χ_∞ = q₀ + ½q₁) places U_i in V_J,
  which is what lets the completion sentence (1343–1344, "every integrand in V_J") apply to it.
  Representation choices: the floor field hχ_∞ for the printed h₀χ_∞; the V_J membership is stated
  as an explicit expansion, implicit in the passage; general Λ and coefficients. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_integrand ed839d34f480cba19c3fef537c158028 by=claude-author source=B:ssec:infmark@2a56a6e074aa83a6b28682abbcdc1d4cf68db6770a020218a7de2db4d805d52d -->

* `APosteriori.PaperSpec.sec8_infmark_cov` (`B:ssec:infmark`). body.tex 1333–1338: η = `\infEpsVal`
  = 10⁻³ and "Σ(η)_{jk} := ∫_0^η q_jq_k dν = Λ∫_0^η φ_jφ_k de = O(η)". The proposition: for Λ > 0, 0
  ≤ η ≤ 1 and all j, k, |∫_{(0,η]} q_jq_k d(nuInf Λ)| ≤ 2Λη. Since |φ_jφ_k| ≤ 2 and e²ν = Λde, this
  is the printed O(η) with the explicit constant 2Λ, uniform in j, k; η = 10⁻³ lies in the range.
  Representation: O(η) as an explicit linear bound on [0, 1]. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_cov ed839d34f480cba1ac0dfbf04182a931 by=claude-author source=B:ssec:infmark@2a56a6e074aa83a6b28682abbcdc1d4cf68db6770a020218a7de2db4d805d52d -->

* `APosteriori.PaperSpec.sec8_contmark_isometry` (`B:ssec:infmark`). body.tex 1334–1339: "The
  covariance of the omitted small-jump contribution on V_J is Σ(η)_{jk} := ∫_0^η q_jq_k dν", and per
  cell "a centred Gaussian increment with covariance τΣ(η)". The proposition: for σ-finite ν on ℝ, a
  Lévy driver with intensity ν, T ≥ 0, every cell i and every g ∈ L²(ν), the compensated integral of
  g over (iτ, (i+1)τ] has second moment τ∫g²dν. Applied to g = Σ_j a_j q_j 1_{(0,η]} (and polarised)
  it gives the covariance τΣ(η) of the omitted small-jump contribution of each cell, which is what
  the Gaussian replacement matches. Representation choices: the covariance through the second moment
  of each linear combination (polarisation); general ν (nuInf Λ an instance). Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_contmark_isometry ed839d34f480cba1189dcb86f1865530 by=claude-author source=B:ssec:infmark@2a56a6e074aa83a6b28682abbcdc1d4cf68db6770a020218a7de2db4d805d52d -->

* `APosteriori.PaperSpec.sec8_infmark_completion` (`B:ssec:infmark`). body.tex 1339–1345: "On each
  time cell, we replace the omitted small-jump contribution by a centred Gaussian increment with
  covariance τΣ(η). This increment is independent of the σ-field generated by ℱ_{t_i}, ΔW_i and the
  simulated jumps with e > η on that cell. Together with the explicitly simulated marks e > η, the
  completed increments preserve the conditional second moments of every integrand in V_J with
  respect to the full Lévy measure; higher moments … can differ"; and 1355: "Covariance completion
  restores the full-measure variance in the q₂ direction." The proposition: for τ, Λ > 0, 0 < η < 1,
  square-integrable large-jump feature increments L_j (j < 4) and Brownian increment W with, given a
  σ-algebra m, 𝔼[L|m] = 0, 𝔼[L_jL_k|m] = τ·(Gram on (η, ∞)), 𝔼[WL_j|m] = 0, and G ~ N(0, τΣ(η))
  independent of m ⊔ σ(L) ⊔ σ(W): for all m-measurable coefficient vectors a, b with
  square-integrable integrands Σa_jq_j, the completed sums S_j = L_j + G_j satisfy 𝔼[Σa_jS_j | m] =
  0, 𝔼[WΣa_jS_j | m] = 0 and 𝔼[(Σa_jS_j)(Σb_kS_k) | m] = τ∫(Σa_jq_j)(Σb_kq_k)dν with the full ν. The
  third conjunct is "preserve the conditional second moments of every integrand in V_J with respect
  to the full Lévy measure"; at a = b = q₂ it is the restoration of the full-measure variance in the
  q₂ direction. Representation choices: the moments of the simulated marks as hypotheses (they hold
  for the paper's compensated large-jump simulation); independence of m ⊔ σ(L) ⊔ σ(W) is implied by
  the printed independence of ℱ_{t_i}, ΔW_i and the simulated jumps (L a function of those jumps),
  so the hypothesis is weaker and the proposition broader; J = 4; the negative remark on higher
  moments is not a claim to state. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_completion ed839d34f480cba143e3bfa58cbda809 by=claude-author source=B:ssec:infmark@2a56a6e074aa83a6b28682abbcdc1d4cf68db6770a020218a7de2db4d805d52d -->

* `APosteriori.PaperSpec.sec8_infmark_completion_cumulative` (`B:ssec:infmark`). body.tex 1339–1346:
  the completed increments, cell by cell, "preserve the conditional second moments of every
  integrand in V_J", and "The reference and perturbed tuples are propagated on the same completed
  driver." The proposition: under the hypotheses of sec8_infmark_completion for each cell with
  respect to node σ-algebras m_0 ≤ … ≤ m_N (increments m_{i+1}-measurable) and 𝔼[W_i | m_i] = 0, for
  node-adapted coefficient vectors a_i, b_i with square-integrable integrands and every set s of
  cells, I_a = Σ_{i∈s}Σ_j a_{ij}S_{ij} is square integrable, 𝔼[I_aI_b] =
  τΣ_{i∈s}𝔼∫(Σa_{ij}q_j)(Σb_{ik}q_k)dν and 𝔼[I_aΣ_{i∈s}W_i] = 0. This is the cellwise preservation
  summed over cells: the cumulative completed jump contributions have the full-measure energies and
  stay orthogonal to the Brownian part, which is what the estimator's cumulative residuals use.
  Representation choices: as for sec8_infmark_completion; the cumulative form is the consequence the
  passage needs, not a separate printed sentence. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_completion_cumulative ed839d34f480cba1aeadce7815332237 by=claude-author source=B:ssec:infmark@2a56a6e074aa83a6b28682abbcdc1d4cf68db6770a020218a7de2db4d805d52d -->

* `APosteriori.PaperSpec.sec8_infmark_completed_drivers` (`B:ssec:infmark`). body.tex 1339–1346: the
  completed increments, together with ΔW_i, drive the scheme ("The reference and perturbed tuples
  are propagated on the same completed driver"), preserving the second moments of integrands in V_J.
  The proposition: under the hypotheses of sec8_infmark_completion_cumulative and 𝔼[W_i² | m_i] = τ,
  there are grid drivers D on ℝ ⊕₂ V_J (V_J = span{q₀, …, q₃} ⊂ L²(ν)) with node σ-algebras m and
  step τ whose increment at node i sends every square-integrable m_i-measurable U = (z, Σa_jq_j) to
  zW_i + Σa_j(L_{ij} + G_{ij}). So the completed drive is an admissible driver family (isometric up
  to τ, orthogonal to the past) on V_J, on which the reference and the perturbed tuples can both be
  propagated. Representation choices: "the same completed driver" as one HGridDrivers family
  carrying both tuples; integrand space restricted to V_J, where the isometries hold, as printed
  ("of every integrand in V_J"). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_completed_drivers ed839d34f480cba19344255cd2252879 by=claude-author source=B:ssec:infmark@2a56a6e074aa83a6b28682abbcdc1d4cf68db6770a020218a7de2db4d805d52d -->

* `APosteriori.PaperSpec.sec8_infmark_offprofile` (`B:ssec:infmark`). body.tex 1348–1354: "The
  off-profile direction q₂ has squared norm Λ under the full measure and Λ − Σ(η)₂₂ under the
  truncated measure. On the same truncated paths, the squared amplitude ε²(sin X^π_i + ½)² is common
  to both evaluations of the perturbation energy. Using the full norm in Dπ therefore multiplies the
  effectivity Dπ/Eπ by Λ/(Λ − Σ(η)₂₂) = 1 + O(η)." The proposition: for Λ > 0, 0 ≤ η < 1, a feature
  index j, N, τ, coefficients a_i, with σ_jj = ∫_{(0,η]}q_j²dν, S = Σ_iτ𝔼a_i², Dfull =
  Σ_iτ𝔼∫(a_iq_j)²dν, Dtrunc = Σ_iτ𝔼∫_{(η,∞)}(a_iq_j)²dν: Dfull = ΛS, Dtrunc = (Λ − σ_jj)S, Λ − σ_jj
  > 0, Dfull = Λ/(Λ − σ_jj)·Dtrunc, 1 ≤ Λ/(Λ − σ_jj), and Λ/(Λ − σ_jj) ≤ 1 + 4η for η ≤ 1/4. At j =
  2 the first two conjuncts are the two squared norms with the common amplitude S (the printed
  common factor ε²(sin X^π_i + ½)² enters through a_i); with the same Eπ in both quotients, Dfull =
  Λ/(Λ − σ₂₂)·Dtrunc is "multiplies the effectivity Dπ/Eπ by Λ/(Λ − Σ(η)₂₂)"; the last two give "= 1
  + O(η)" with constant 4 (η = `\infEpsVal` = 10⁻³ ≤ 1/4). Representation choices: general j (q₂ an
  instance); the amplitude as arbitrary coefficient processes a_i; O(η) as an explicit bound on [0,
  1/4]; the quotient by Eπ left to sec8_infmark_truncated_scoring. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_offprofile ed839d34f480cba1666379eba63c733c by=claude-author source=B:ssec:infmark@2a56a6e074aa83a6b28682abbcdc1d4cf68db6770a020218a7de2db4d805d52d -->

* `APosteriori.PaperSpec.sec8_infmark_truncated_scoring` (`B:ssec:infmark`). body.tex 1348–1354 (as
  for sec8_infmark_offprofile): the effectivity with the full norm in Dπ and the truncated-measure
  Eπ is Λ/(Λ − Σ(η)₂₂) times the effectivity with matching norms. The proposition: for Λ > 0, 0 ≤ η
  < 1, T ≥ 0, matched drivers D on ℝ ⊕₂ L²(ν) and truncated drivers Dη on ℝ ⊕₂ L²(ν|_{(η,∞)}) with
  step T/N, exact solutions of the scalar linear benchmark over ν and over ν|_{(η,∞)} with the same
  ā, c̄, Ḡ, Lean β₁, β₂, σ₀ and ξ₀, and candidates with their X, Y, M and jump integrands U_i +
  a_iv, v = Σw_kq_k: Dπ = Λ|w|²S, Ematched = (1 + β₁²)Λ|w|²S, Etrunc = (1 + β₁²)wᵀ(ΛI − Σ(η))wS, and
  for v = q_j, Dπ/Etrunc = Λ/(Λ − Σ(η)_jj)·(Dπ/Ematched). Since Dπ/Ematched = 1/(1 + κ_F²) equals
  the truncated-norm effectivity (Λ − Σ)S/((1 + κ_F²)(Λ − Σ)S), the last conjunct at j = 2 is the
  printed multiplication of the effectivity. Notation: β₁ is κ_F (it enters 1 + β₁²). Representation
  choices: the comparison effectivity written as Dπ/Ematched (equal to the truncated-norm one); "on
  the same truncated paths" as the common coefficient processes a_i on one probability space;
  general w. Verdict: faithful with representation choices.
  <!-- retired spec-review: APosteriori.PaperSpec.sec8_infmark_truncated_scoring ed839d34f480cba19b9cdb485bc867a0 by=claude-author source=B:ssec:infmark@2a56a6e074aa83a6b28682abbcdc1d4cf68db6770a020218a7de2db4d805d52d -->

* `APosteriori.PaperSpec.sec9_second_moments` (`B:ssec:infmark`). body.tex 1343–1346: the completed
  increments "preserve the conditional second moments of every integrand in V_J", and "The reference
  and perturbed tuples are propagated on the same completed driver." The proposition: for any two
  admissible grid-driver families D, D' on a Hilbert integrand space H with the same step and node
  filtration, node-adapted integrands have increment cross moments τ⟨U, V⟩ and cumulative energies
  τΣ‖U_i‖², and the cumulative increments of the same integrand have the same energy over D' as over
  D. Applied with D' the completed drive (sec8_infmark_completed_drivers) and H = ℝ ⊕₂ V_J, this is
  the statement that second moments of every V_J-integrand, hence every second-moment quantity of
  the estimator, are those of the full-measure driver. Representation choices: an abstract
  driver-comparison lemma read as the "preserve the second moments" sentence; the passage's
  restriction to V_J is the choice of H. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_second_moments ed839d34f480cba16f9975558a483f58 by=claude-author source=B:ssec:infmark@2a56a6e074aa83a6b28682abbcdc1d4cf68db6770a020218a7de2db4d805d52d -->

## Findings

Propositions not read (the proposition states a conjunct the text at `aef0a71f` no longer prints):

1. `APosteriori.PaperSpec.sec8_contmark_reference` (`B:ssec:contmark`). Its conjuncts (i) Yᵢ = AᵢXᵢ
   + pᵢ and (ii) Uᵢ(e) = A_{i+1}hχ(e)/(1 + β₁A_{i+1}) state body.tex 1212–1214 exactly (β₁ = κ_F),
   but conjunct (iii), "if ν = Λde on [0, 1], Λ > 0, h ≠ 0, then e ↦ Uᵢ(e) is not ν-a.e. constant",
   is the formalisation of "depending nontrivially on the mark e", a phrase printed at `8d96ee2b`
   and no longer in §6.1.4 (it was already gone at `3d0a2127`). The conjunct is true and follows
   from the printed formula (χ strictly decreasing, A_{i+1} > 0), but it is not a printed claim.
   Remedy: drop (iii) (or move it to a non-paper lemma), or record that a stronger statement is
   accepted; then read.
2. `APosteriori.PaperSpec.sec8_infmark_measure` (`B:ssec:infmark`). Conjuncts 1–3 (ν(E) = ∞,
   ∫e dν = ∞, ∫e² dν = Λ) state body.tex 1303–1305 exactly. Conjunct 4 (ρ²ν = Λ de on (0, 1]) and
   conjunct 5 (∫|ef|² dν = ∫|f|² d(ρ²ν), the isometry L²(ρ²ν) → L²(ν)) formalise "Multiplication by
   ρ(e) = e is an isometry L²(ρ²ν) → L²_ν, since ρ²ν = Λ de", printed at `4fe69c21` and not at
   `aef0a71f` (conjunct 4 survives only implicitly in the first equality of 1314). The triage's
   "stronger, so it may stay" is a decision for the author, not a reading. Remedy: drop
   conjuncts 4–5, or record the stronger statement as accepted; then read.

Gaps recorded in readings (no reading withheld; an auditor may want a clause):

3. `sec8_riccati_solvable`: "Both matrices inverted above" (1056) includes I + κ_Fτ P_{i+1}Gᵀ of
   (6.2); no conjunct states its invertibility. It is immediate from the first conjunct
   (P_{i+1}Gᵀ positive semidefinite, κ_Fτ ≥ 0). Triage item T4-1 (a small new clause) would
   close it; the scope note of B:sec8:riccati-ref attributes 1056–1057 to this clause alone and
   should name the τ-matrix.
4. `sec8_riccati_centred`: the printed intermediate "𝔼X^π_i = 𝔼Y^π_i = 0" (1013–1015) is not a
   conjunct; only "hence pᵢ = 0" is. The zero means follow from the conclusion and the mean of the
   forward step. The scope note quotes the whole sentence as this clause's; either add the
   conjunct or narrow the attribution.
5. `sec8_benchmark_projector` / `sec8_benchmark_state_law`: "G𝔼X = 𝔼[GX]" (974) is stated by no
   clause (linearity of the integral under G; `ContinuousLinearMap.integral_comp_comm`).
6. `sec8_contmark_basis`: completeness of the cosine system ("basis", 1216–1221) is not stated; no
   printed computation uses it.

Stale scope notes and names (no change of meaning):

7. B:sec8:linear-benchmark: the scope note leaves "whether its 'state-law specialisation' half
   still has a sentence" open; it has none. The clause name of `sec8_benchmark_state_law` still
   reads "…, so the benchmark is the state-law specialisation of §2.2"; rename it, and refresh the
   docstring, which quotes the deleted sentence.
8. B:subsec:benchmark-protocol: the scope note quotes "β₁ = β₂ ∈ {0.3, 2}" as printed text; the
   print is κ_F = κ_B. B:sec8:riccati-ref, B:sec8:Mmode likewise speak of β₁ for the feedback
   constant in places; harmless, but the κ/β split is the point of this revision.
9. B:ssec:nigmark: line references are those of 3d0a2127; the sampler should be described as
   printed ("conditional on V, S ~ N(0, V)"), with √V·ξ named as the representation.
10. B:ssec:infmark: the scope note quotes the 3d0a2127 off-profile sentence ("Without this
   completion … inflation factor") and its line numbers; at aef0a71f the paragraph is 1348–1355,
   Σ(η) is 1333–1338, the completion 1339–1346.

Stale docstrings (the terms are right): `sec8_benchmark_state_law`, `sec8_infmark_offprofile`,
`sec8_infmark_truncated_scoring` and `sec8_infmark_measure` quote sentences no longer printed;
`rem_exact_effectivity_ratio_corr` cites "Remark 6.1"; `sec8_sine_printed_data` quotes the
`4fe69c21` wording ("We take β₁ = 0 and β₂ = 0.5"); the module docstring of
`PaperSpec/AppDCertificates.lean` says the rank-case matrices are not printed (they are, 996–999);
every PaperSpec module of this part says "numbers refer to … `4fe69c21`".

Prose note for the author (not formal): 1361 "verify the required rate directly for the affine
benchmarks", but Proposition 6.1 covers only the linear benchmark and its weighted
infinite-activity variant; the full-tuple, continuous-mark and NIG benchmarks are affine too.

Notation check, overall: in every proposition read, the Lean parameters called β₁, β₂ of
`benchCoeffs`, `correctedFullTupleCoeffs` and `sineCoeffs` are the printed κ_F, κ_B; every (A4)
constant is a separate argument of `Assumption25` (`min β₁ lam`, `min β₂ lam`, `lam`, `b₁`, `b₂`,
or, for the sine benchmark, the printed coincidence β₂ = κ_B = 0.5 with β₁ = 0). Every printed value
a clause states was checked against its macro in results-macros.tex and figs/*.tex.
