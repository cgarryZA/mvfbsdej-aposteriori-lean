# Author readings at aef0a71f: T1, T2, T3 (abstract, §1–§5, Appendix B)

Each reading compares the passage of `manuscript/paper/` at `aef0a71f` with the proposition or
definition as committed at `6ca8bf1` (the files read here are unmodified in the working tree).
These are readings by the session that wrote the statements (`by=claude-author`), not independent
reviews. `sec5_time_regular_reps`, `prop_discerr` and `discErr` are being restated elsewhere and
are not read here; no definition below has `discErr` in its closure.

* `APosteriori.PaperSpec.thm_discrete` (`B:abstract`, `B:intro:equiv`, `B:eq:intro-equiv`,
  `B:intro:contributions`). Reading. Passages: Theorem 4.1 (body.tex:559–588), "Let
  `Θ̂ ∈ 𝒮_π` be arbitrary. Use the coefficient representatives fixed in Convention 3.1"; (i) "Let
  Assumption (A2) hold. For any solution `Θπ` of (3.1)–(3.2), `Eπ ≤ C_eff Dπ` on any grid. Here
  `C_eff ≲ (1+T)²(1+L)²`"; (ii) "Let (A1)–(A4) hold. There are `τ₀ > 0` and `C < ∞`, depending
  only on `L, T, ‖G‖, c_G, α, β₁, β₂`, such that, for every `0 < τ < τ₀`, `Dπ ≤ C Eπ`";
  "Consequently, for every `0 < τ < τ₀`, `c Eπ ≤ Dπ ≤ C Eπ`, `c := C_eff⁻¹`" (4.3). The abstract
  (aposteriori_master.tex:18–24): "We prove a two-sided a posteriori error estimate …", "the
  boundary and cumulative residuals of any admissible grid approximation. Under monotonicity and
  on sufficiently fine grids, `c Eπ ≤ Dπ ≤ C Eπ`". §1 (body.tex:55–58): "Theorem 4.1 shows that,
  on sufficiently fine grids, `c Eπ ≤ Dπ ≤ C Eπ`". §1.2 (body.tex:105–106): "Theorem 4.1 gives the
  two-sided discrete estimate for systems with full-tuple law dependence and an `L²(ν)`-valued
  jump integrand". Proposition: functions `C_eff(L, T)` and a constant `K` with
  `0 < C_eff(L, T) ≤ K(1+T)²(1+L)²` for `L, T ≥ 0`, and functions `τ₀, C` of the seven reals
  `(L, T, ‖GX G‖, (sMin G²)⁻¹, α, β₁, β₂)`, all before the universes' basis, the dimensions and
  the model; then for every enlarged basis (`levyL2GridDriversEnl` over `enlJoint 𝒢₀ D h𝒢₀`,
  `𝒢₀ ⊥ D`), `n, m ≥ 1`, `T > 0`, coefficients with `JointBorel`, (A1) `Assumption22`, (A2)
  `Assumption23` with `L`, (A3) `G.rank = min m n`, (A4) `Assumption25` with `G, α, β₁, β₂`:
  `τ₀ > 0` at these data, and on every grid of `N ≥ 1` steps with `Convention31 … T N G L β₁ β₂`
  and `0 < T/N < τ₀`, for every `Θπ` with `IsScheme`, `Follows C T` and `X₀ = ξ₀` a.s., and every
  `Θ : HVecCand` (an element of `𝒮_π`): `C_eff⁻¹ Eπ(Θ) ≤ Dπ(Θ, Θπ) ∧ Dπ(Θ, Θπ) ≤ C Eπ(Θ)`.
  Correspondence: "`Θ̂ ∈ 𝒮_π` arbitrary" is the last `∀ Θ`; "any solution of (3.1)–(3.2)" is
  every `Θπ` solving the scheme with its coefficients along itself and `X₀ = ξ₀` (the initial
  condition is part of (3.1)); Convention 3.1 is a hypothesis on each grid; the seven-parameter
  dependence is the functions quantified first; `c = C_eff⁻¹` with `C_eff > 0`, which the
  definition of `c` presupposes. The abstract's "any admissible grid approximation" is read as an
  element of `𝒮_π` (the admissibility of Definition 3.2 is the only one defined; line 100 says
  "arbitrary admissible grid approximations" in the same sense); "Under monotonicity" names (A4),
  the clause also carrying (A1)–(A3) and Convention 3.1, which the abstract leaves to the theorem.
  In §1 "Theorem 4.1 shows" is read under the hypotheses of the theorem; as the correction of the
  literal reading of (1.4) the clause is the statement for the candidates of `𝒮_π` that Theorem 4.1
  fixes (see `thm_discrete_printed`). The full-tuple law dependence and the `L²(ν)`-valued
  integrand of §1.2 are the setting (`Coeffs` on `TupleH` and `P2 (TupleH …)`). Representation
  choices: "`C_eff ≲ (1+T)²(1+L)²`" as `C_eff` a function of `(L, T)` bounded by
  `K(1+T)²(1+L)²` with one absolute `K` (any bounded `C_eff` can be replaced by the bound, so no
  loss); "depending only on" as functions of the seven reals quantified before the model, with
  `‖G‖` the operator norm `‖GX G‖` and `c_G = s_min(G)⁻²`; Convention 3.1 at the nodes
  `t_i, i < N` with the constants `L, β₁, β₂` of (A2) and (A4) (the representative on the null set
  of body.tex:356–373 meets the inequalities with `max{L, β₁‖G‖, β₂‖G‖}`; (A2) at `L` implies (A2)
  at any larger constant, so the clause applied at that constant covers it); the setting
  hypotheses `n, m ≥ 1`, `T > 0`, joint Borel measurability (§2.1–§2.2) explicit; universes
  `u, v, w` fixed parameters. Witness `APosteriori.Acceptance.sec4_hypotheses` (linear benchmark,
  Convention 3.1 on all fine grids, an exact solution). Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_discrete ed839d34f480cba1f01a7d2028e5ff1c by=claude-author source=B:abstract@36e2eb959028271147ae247c359eefa71e216c86f6ed433cbac511901b74e24e source=B:intro:equiv@5f5b6b9f5a99ae3b2a85bcdec53a464791f28ec5bd7d4b4cff4169f569911f7b source=B:eq:intro-equiv@5f5b6b9f5a99ae3b2a85bcdec53a464791f28ec5bd7d4b4cff4169f569911f7b source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 -->

* `APosteriori.PaperSpec.thm_eff` (`B:abstract`, `B:intro:contributions`). Reading. Passages:
  Theorem 4.1(i) (body.tex:559–568), quoted under `thm_discrete`; abstract
  (aposteriori_master.tex:24–25): "The efficiency bound holds without monotonicity or a mesh
  restriction"; §1.2 (body.tex:107): "Efficiency holds under Lipschitz continuity without a mesh
  restriction". Proposition: `C_eff(L, T)` and `K` with `C_eff(L, T) ≤ K(1+T)²(1+L)²` for
  `L, T ≥ 0` first; then on every enlarged basis, for all `n, m, d`, every `N ≥ 1` with
  `T/N > 0`, coefficients with `JointBorel` and `Assumption23` at `L`, and the interior Lipschitz
  bound `LipInteriorAt` at the nodes `t_i, i < N`: for every exact discrete solution `Θπ` with
  `X₀ = ξ₀` and every `Θ ∈ 𝒮_π`, `Eπ(Θ) ≤ C_eff(L, T) Dπ(Θ, Θπ)`. Correspondence: "on any grid" is
  every `N` with no mesh condition; no (A1), (A3), (A4) and no threshold; "Use the coefficient
  representatives fixed in Convention 3.1", with only (A2) assumed, is the Lipschitz half of the
  convention at the nodes (its monotonicity half needs (A4), which (i) does not assume), which
  makes the clause weaker in its hypotheses than the full convention. Representation choices: the
  reading of `≲` and of the constant's dependence as in `thm_discrete`; `n, m` unrestricted and
  `T > 0` implied by `T/N > 0` (broader in the dimensions). Witness `sec4_hypotheses`. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_eff ed839d34f480cba1dd8dba546b0e697b by=claude-author source=B:abstract@36e2eb959028271147ae247c359eefa71e216c86f6ed433cbac511901b74e24e source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 -->

* `APosteriori.PaperSpec.thm_cont` (`B:abstract`, `B:intro:contributions`). Reading. Passages:
  Theorem 5.6 (body.tex:892–908): "Under (A1)–(A5), there are `0 < c ≤ C < ∞` and `τ₀ > 0` such
  that, for every `0 < τ < τ₀`, `(c Eπ − C(ω(τ)² + Reg(τ)))₊ ≤ Dc ≤ C(Eπ + ω(τ)² + Reg(τ))`"
  (5.6); abstract (aposteriori_master.tex:26–27): "Analogous two-sided bounds hold for the
  continuous-time error up to a discretisation remainder that vanishes under coefficient time
  regularity"; §1.2 (body.tex:111–115): Theorem 5.6 "extends the two-sided estimate to the
  continuous-time error, including the full `L²(ν)` error of the jump integrand. The
  discretisation term vanishes under coefficient time regularity". Proposition: `τ₀` a function
  of the seven reals and the rank case `compare m n`, `c, K` functions of these and of the
  solution's moment `freezeMoment` (values in `[0, ∞]`), all before the model; then under
  `JointBorel`, (A1)–(A4) as in `thm_discrete` and (A5) `CoeffTimeRegular` (`ω(τ) → 0` as
  `τ → 0⁺`), for every continuous solution `(X, Y, Z, U)` in `𝒮` (`ContinuousSolution`):
  `0 < τ₀`, `0 < c ≤ K < ⊤`, `ω(T/N)² + Reg(T/N) → 0` as `N → ∞`, and on every grid with
  `0 < T/N < τ₀` and every `Θ ∈ 𝒮_π`, `c Eπ − K R ≤ Dc ≤ K(Eπ + R)` with `R = ω(T/N)² + Reg(T/N)`
  and `−` truncated subtraction in `[0, ∞]`. Correspondence: (A1)–(A5) are the five hypotheses;
  `(·)₊` is truncated subtraction; `Dc` is `contErr` (Definition 5.1, for `Θ̂ ∈ 𝒮_π`); the
  vanishing remainder of the abstract and §1.2 is the `Tendsto` conjunct (the theorem's text does
  not state it; it follows from (A5) and Lemma 5.3, and the clause asserts it). No Convention 3.1:
  under (A5) the node inequalities hold by continuity (body.tex:816–817), and Theorem 5.6 lists
  none. Representation choices: the constants, which the theorem only asserts to exist, are
  functions of the structural data, the rank case and the solution's moment quantified before
  the model (stronger, the printed claim is the instance at a fixed model and solution); "the"
  solution of §5 as every solution in `𝒮`; the quantities in `[0, ∞]` with `Eπ` through
  `ENNReal.ofReal`; `C` written `K`. Witness `sec6_hypotheses`. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_cont ed839d34f480cba1bc0b6f5034ece1ba by=claude-author source=B:abstract@36e2eb959028271147ae247c359eefa71e216c86f6ed433cbac511901b74e24e source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 -->

* `APosteriori.CoupledFBSDEJ.HVecCand.Dpi` (`B:eq:Dpi`). Reading. Passage (body.tex:29–48): the
  grid `t_i = iτ`, `τ = T/N`; "`Θπ` is the exact solution of the forward–backward Euler scheme,
  and `Θ̂` is a square-integrable adapted approximation on the same grid" (37–38); "The true
  discrete error of `Θ̂` is its squared distance from the exact Euler solution" (41) with (1.2):
  `max_i E|X̂_i − Xπ_i|² + max_i E|Ŷ_i − Yπ_i|² + ∑_{i<N} τ(E|Ẑ_i − Zπ_i|²_F +
  E‖Û_i − Uπ_i‖²_{L²(ν)}) + E|M̂_N − Mπ_N|²`. Definition: for two candidates `Θ, Θ'`,
  `sup'_k ∑_a E(X_{a,k} − X'_{a,k})² + sup'_k ∑_c E(Y_{c,k} − Y'_{c,k})² + ∑_i τ ∑_c
  E‖Z_{c,i} − Z'_{c,i}‖² + ∑_c E(M_{c,N} − M'_{c,N})²`, the maxima over `k ∈ Fin (N+1)`. At a Lévy
  driver the integrand of coordinate `c` is `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)`, so `∑_c E‖·‖²` is
  `E|δZ|²_F + E‖δU‖²_{L²(ν)}` (`Dpi_eq_fst_add_snd`). Term by term (1.2), the squared quantity.
  Representation choices: Euclidean norms as coordinate sums; `Z` and `U` carried as one
  `ℝᵈ ⊕₂ L²(ν)` integrand per backward coordinate; the second argument any candidate (the exact
  solution's `Θπ.cand` in every use). Domain: `HVecCand` is `𝒮_π`, whose martingale is
  admissible; (1.2) is printed for the wider class of line 38, on which the same formula is
  `APosteriori.PaperSpec.dpiWith` (not listed in this entry; see Findings). Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Dpi 6bf4d69a3da6b15ac324193278c37387 by=claude-author source=B:eq:Dpi@e1a0fbc3aa680865ee4056e65ec5c65104972b70a4b10ee9a4c726491c7da1eb -->

* `APosteriori.CoupledFBSDEJ.HVecCand.Epi` (`B:eq:intro-epi`). Reading. Passage (body.tex:49–55):
  "To estimate `Dπ` without computing the exact Euler solution `Θπ`, we use" (1.3)
  `Eπ := E|X̂₀ − ξ₀|² + E|Ŷ_N − g(X̂_N, Law(X̂_N))|² + max_{i<N} E|Cˣ_i|² + max_{i<N} E|Cʸ_i|²`,
  "where `Cˣ_i` and `Cʸ_i` are the cumulative forward and backward residuals defined in (3.10) and
  (3.11)", i.e. Definition 3.6 (body.tex:531–550) with the coefficients at `t_i`, the node tuple
  `(X̂_i, Ŷ_i, Ẑ_i, Û_i)` and its law `μ̂_i` (516–529). Definition: `∑_a E(X_{a,0} − ξ_{0,a})² +
  ∑_c E(Y_{c,N} − g_c(X_N, Law X_N))² + sup'_i ∑_a E(resX)² + sup'_i ∑_c E(resY)²`, with
  `resX_i = X_{i+1} − X₀ − ∑_{j ≤ i}(τ b(t_j, Θ_j, Law Θ_j) + I_j(σ, h)(t_j, Θ_j, Law Θ_j))` and
  `resY_i = Y_{i+1} − Y₀ + ∑_{j ≤ i}(τ f(t_j, …) − I_j(Z_j, U_j)) − M_{i+1}` (`evalB`, `evalS`,
  `evalF` at `gridPt T N j`, `nodeState`, `lawP2` of the node state; `evalG` at `X_N` and the law
  of `X_N`), `I_j(z, u) = z · ΔW_j + ∫ u ΔÑ_j` the cell increment. Term by term (1.3) with (3.10),
  (3.11). Representation choices: coordinate sums; the forward integrand of coordinate `a` the pair
  (row `a` of `σ`, coordinate `a` of `h`); the maxima as `sup'` over `Fin N`. Domain: candidates
  of `𝒮_π`, as Definition 3.6 ("The estimator is defined for any `Θ̂ ∈ 𝒮_π`", line 516); the
  line-38 class of (1.3) is `epiWith` (see Findings). Verdict: faithful with representation
  choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi a7f7ee61e5ea851a63d6b8aed4cc89c4 by=claude-author source=B:eq:intro-epi@8552b1ea106bb7332ca070a7ef55102f8fa4fd226f3a73e18be844453645339b -->

* `APosteriori.PaperSpec.thm_discrete_printed` (`B:intro:equiv`, `B:eq:intro-equiv`). Reading.
  Passage (body.tex:37–38, 55–58): "`Θ̂` is a square-integrable adapted approximation on the same
  grid"; "Theorem 4.1 shows that, on sufficiently fine grids, `c Eπ ≤ Dπ ≤ C Eπ` (1.4)", with
  `Dπ` of (1.2) and `Eπ` of (1.3). The qualifier "Under the assumptions of Section 2" of
  `3d0a2127` is gone: the sentence prints no hypothesis. Proposition: for every enlarged basis
  with `Ω, E : Type`, `n, m ≥ 1`, `T > 0`, coefficients with `JointBorel` and (A1)–(A4), there is
  `τ₀ > 0` such that on every grid with Convention 3.1 and `0 < T/N < τ₀`, for every exact
  solution `Θπ` with `X₀ = ξ₀` there are `c > 0` and `C'` with `c epiWith ≤ dpiWith ≤ C' epiWith`
  for every tuple made of the states and integrands of a candidate `Θ` and any `M̂` with
  `M̂_{k,i} ∈ L²` and `ℱ_{t_i}`-measurable. Definitions: `resYWith` is (3.11) with `M̂`;
  `epiWith` is (1.3) with `resYWith` (`Cˣ` and the coefficients read along `X, Y, Z, U`, which do
  not involve `M̂`); `dpiWith` is (1.2) with `E|M̂_N − Mπ_N|²` (all three read again at their
  committed text; unchanged). Correspondence: "a square-integrable adapted approximation" is
  `X̂, Ŷ, Ẑ, Û` square integrable and adapted (a candidate's fields carry exactly that; its own
  martingale is unused) and any square-integrable adapted `M̂`, with no admissibility and no
  `M̂₀ = 0`. Weakest form: the literal sentence has no hypotheses; the proposition assumes those
  of Theorem 4.1 ((A1)–(A4), Convention 3.1, the setting), lets `c, C'` depend on the grid and
  the exact solution, and restricts `Ω, E` to `Type`. Each of these weakens it, so its refutation
  refutes the literal reading and every stronger one (no hypotheses, uniform constants). Reading
  of "Theorem 4.1 shows": Theorem 4.1 is stated for `Θ̂ ∈ 𝒮_π`, while §1 defines `Θ̂` on the wider
  class two paragraphs earlier; read literally, (1.4) asserts the estimate there. The alternative
  ("for the approximations and under the hypotheses of Theorem 4.1") is `thm_discrete`, the
  correction. Refutation `APosteriori.Acceptance.not_thm_discrete_printed`: at the benchmark of
  `sec4_hypotheses`, the exact solution with `M̂ = Mπ + 1_{i=1}` (square integrable, adapted) has
  `dpiWith = 0` ((1.2) reads `M̂` only at `N ≥ 2`) and `epiWith ≥ 1` (`Cʸ₀ = −1` a.s.), so no
  `c > 0` works; the construction does not use the deleted qualifier and stands at `aef0a71f`.
  Verdict: faithful with representation choices (weakest form of the printed reading; refuted).
  <!-- spec-review: APosteriori.PaperSpec.thm_discrete_printed ed839d34f480cba1546a0c4e65ce1a6a by=claude-author source=B:intro:equiv@5f5b6b9f5a99ae3b2a85bcdec53a464791f28ec5bd7d4b4cff4169f569911f7b source=B:eq:intro-equiv@5f5b6b9f5a99ae3b2a85bcdec53a464791f28ec5bd7d4b4cff4169f569911f7b -->

* `APosteriori.PaperSpec.thm_rel` (`B:intro:contributions`). Reading. Passages: §1.2
  (body.tex:107–109): "reliability additionally requires integrability at the origin,
  `G`-monotonicity and a sufficiently fine grid"; Theorem 4.1(ii) (body.tex:574–580), quoted under
  `thm_discrete`. Proposition: `τ₀, C` functions of the seven reals first; under the setting,
  `JointBorel`, (A1)–(A4): `τ₀ > 0` at the data, and on every grid with Convention 3.1 and
  `0 < T/N < τ₀`, for every exact solution `Θπ` with `X₀ = ξ₀` and every `Θ ∈ 𝒮_π`,
  `Dπ(Θ, Θπ) ≤ C Eπ(Θ)`. Correspondence: "additionally" to the Lipschitz continuity of efficiency
  is (A2) plus (A1), (A4) (with the full-rank `G` of (A3)) and `τ < τ₀`; the constants depend on
  the seven printed reals only; Convention 3.1 is the theorem's standing hypothesis.
  Representation choices as in `thm_discrete`. Witness `sec4_hypotheses`. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_rel ed839d34f480cba1f48de884fc68d6c1 by=claude-author source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 -->

* `APosteriori.PaperSpec.prop_pert` (`B:intro:contributions`, `B:prop:pert`). Reading. Passages:
  §1.2 (body.tex:109–110): "We also establish discrete perturbation stability"; Proposition 3.4
  (body.tex:485–498): "Under (A1)–(A4) and Convention 3.1, let `Θπ` be the exact discrete solution
  and `Θ'` the perturbed discrete solution of (3.5)–(3.6). There are `τ_stab > 0` and
  `C_stab < ∞`, depending only on `L, T, ‖G‖, c_G, α, β₁, β₂`, such that for all `τ < τ_stab`",
  (3.9): `max_i E|δX_i|² + max_i E|δY_i|² + ∑ τ E|δZ_i|²_F + ∑ τ E‖δU_i‖² + E|δM_N|² ≤
  C_stab(E|δX₀|² + ‖s‖²_src)`, with `δA_i = Aπ_i − A'_i` (469–471), `𝒫` (3.7) and
  `‖s‖²_src = 𝒫 + E|ζ|²` (3.8); the perturbed solution `Θ' ∈ 𝒮_π` evaluated at its own laws and
  solving (3.5)–(3.6) (449–467). Proposition: `τs, Cs` functions of the seven reals first; under
  the setting, `JointBorel`, (A1)–(A4): `τs > 0` at the data, and on every grid with Convention
  3.1 and `0 < T/N < τs`, for every exact solution `Θπ` with `X₀ = ξ₀`, all data `pert : HVecPert`
  and every `Θ'` with `IsPerturbedScheme pert` and `Follows C T`: `Dπ(Θπ, Θ') ≤ Cs ·
  (∑_a E(Xπ_{a,0} − X'_{a,0})² + ∑_c E ζ_c² + ∑_i T/N (∑_a E χ²_{a,i} + ∑_a E‖γ_{a,i}‖² +
  ∑_c E φ²_{c,i}))`. Correspondence: the left side is (3.9)'s, `Dπ` of the two candidates; the
  right side is `C_stab(E|δX₀|² + 𝒫 + E|ζ|²) = C_stab(E|δX₀|² + ‖s‖²_src)` by (3.8), with
  `(γ_{a,i}, η_{a,i}) ∈ ℝᵈ ⊕₂ L²(ν)` so that `∑_a E‖γ_{a,i}‖² = E|γ_i|²_F + E‖η_i‖²`;
  `IsPerturbedScheme` is (3.5)–(3.6) (`ΔX' = (b' + χ)τ + I(σ' + γ, h' + η)`,
  `ΔY' = −(f' − φ)τ + I(Z', U') + ΔM'`, `Y'_N = g' + ζ`, the last the printed `−f'τ + … + φτ`);
  `Θ' ∈ 𝒮_π` is its being an `HVecTuple`; no initial value is imposed on `Θ'`, `E|δX₀|²` measures
  it. Representation choices: the seven-parameter dependence as in `thm_discrete` (no rank case,
  as printed); the setting hypotheses explicit; `d` arbitrary. Witness `sec4_hypotheses`
  (`Θ' = Θπ`, zero data). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_pert ed839d34f480cba19911d8cc7c18845f by=claude-author source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 source=B:prop:pert@817742f982ed030e34b593c293dce8f46c1c7cf28fa0e7aa2bbd0821d9bd81df -->

* `APosteriori.PaperSpec.thm_wp` (`B:intro:contributions`). Reading. Passages: §1.2
  (body.tex:109–110): "and well-posedness of the Euler scheme"; Theorem 3.5 (body.tex:504–509):
  "Under (A1)–(A4) and Convention 3.1, there is `τ₀ > 0` such that for every `τ < τ₀` the discrete
  Euler scheme (3.1)–(3.2) admits a unique solution `Θπ ∈ 𝒮_π`". Proposition: for every enlarged
  basis, `n, m ≥ 1`, `T > 0`, coefficients with `JointBorel` and (A1)–(A4), there is `τ₀ > 0`
  such that on every grid with Convention 3.1 and `0 < T/N < τ₀` there is `Θπ` with `IsScheme`,
  `Follows C T`, `X₀ = ξ₀` a.s., and every `Θ'` with the same three properties agrees with `Θπ`
  almost surely in `X, Y, Z, M` at every node. Correspondence: existence and uniqueness in `𝒮_π`
  (an `HVecTuple`'s fields), the initial condition being part of (3.1); `τ₀` after the model, as
  printed (no dependence stated); uniqueness as a.s. equality of all components. Representation
  choices: Convention 3.1 a hypothesis on each grid; the setting hypotheses explicit. Witness
  `sec4_hypotheses`. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_wp ed839d34f480cba124fd69790cad6514 by=claude-author source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 -->

* `APosteriori.PaperSpec.rem_cont_rate` (`B:intro:contributions`). Reading. Passages: §1.2
  (body.tex:115–116): "The squared-error discretisation term is `O(τ)` if the coefficient time
  modulus is `O(τ^{1/2})` and the path-regularity modulus is `O(τ)`"; Theorem 5.6
  (body.tex:899–907): "If, in addition, `ω(τ) = O(τ^{1/2})`, `Reg(τ) = O(τ)` as `τ ↓ 0`, then,
  after increasing `C` and decreasing `τ₀` if necessary, `(c Eπ − Cτ)₊ ≤ Dc ≤ C(Eπ + τ)`,
  `0 < τ < τ₀`" (5.7). Proposition: `τ₀, c, K` as in `thm_cont` and `Kr`, a function of the same
  data and of `K_ω, K_R`, first; for every model and solution as in `thm_cont`, the estimate of
  `thm_cont` holds with `τ₀, c, K`, and for all `K_ω, K_R ≥ 0`, `δ > 0` with
  `ω(τ) ≤ K_ω τ^{1/2}` for `0 < τ < δ` and `Reg(T/N) ≤ K_R T/N` whenever `T/N < δ`: `c ≤ Kr < ⊤`
  and on every grid with `T/N < min(τ₀, δ)` and every `Θ ∈ 𝒮_π`,
  `c Eπ − Kr T/N ≤ Dc ≤ Kr(Eπ + T/N)`. Correspondence: "`O(·)` as `τ ↓ 0`" as a bound with a
  constant below some `δ`; "increasing `C`" is `Kr ≥ c` replacing `K`, "decreasing `τ₀`" is
  `min(τ₀, δ)`, `c` kept. The §1.2 sentence ("the squared-error discretisation term is `O(τ)`")
  is read through the theorem it summarises as the rate form (5.7); the literal statement that
  `ω(τ)² + Reg(τ) = O(τ)` follows from the hypotheses at once and is implied. Representation
  choices: `Reg` read on the grid steps `T/N` only, where it is defined; `Kr` independent of `δ`
  and quantified before the model (stronger than printed); the constants of `thm_cont`.
  Witness `rem_cont_rate_hypotheses` (time-independent coefficients, `K_ω = 0`). Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_cont_rate ed839d34f480cba1b0360d557dcffc22 by=claude-author source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 -->

* `LevyStochCalc.Driver.LevyDriver` (`B:sec2:basis`). Reading. Passage (body.tex:137–143): "a
  `d`-dimensional Brownian motion `W`, `d ≥ 1`, and a Poisson random measure `N(dt, de)` on
  `[0, T] × E` independent of `W`. Its intensity measure is `dt ν(de)` over a σ-finite, countably
  generated mark space", `Ñ = N − dt ν`. Definition: `W` a `MultidimBrownianMotion P d`
  (independent coordinate Brownian motions, continuous joint paths a.s.), `N` a
  `PoissonRandomMeasure P ν` on `ℝ × E` with intensity `Leb|_{[0,∞)} ⊗ ν` (Poisson counts,
  independence on disjoint sets, past/future independence), and `σ(W) ⊥ σ(N)`; `ν` σ-finite by
  instance. Representation choices: `N` on `[0, ∞) × E`, read on `[0, T] × E`; the countable
  generation an instance hypothesis of each statement, not a field; `d` arbitrary, `d ≥ 1` imposed
  where a statement needs it (e.g. `sec2_prp`). Verdict: faithful with representation choices.
  <!-- def-review: LevyStochCalc.Driver.LevyDriver 62718398086e79200000000000000000 by=claude-author source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 -->

* `MVFBSDEJ.WellPosedness.Enlarged.initJoint` (`B:sec2:basis`). Reading. Passage
  (body.tex:144–146): "We take `(ℱ_t)` to be the usual augmentation of the filtration generated by
  `W`, `N` and an independent initial σ-algebra `ℱ₀`". Definition: `t ↦ D.filtration t ⊔ 𝒢₀`, the
  joint natural filtration of `(W, N)` joined with the constant `𝒢₀`; the independence is the
  hypothesis `hind₀` of the statements. The filtration generated by `W`, `N` and `ℱ₀`, before
  augmentation. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-author source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 -->

* `MVFBSDEJ.WellPosedness.Enlarged.enlJoint` (`B:sec2:basis`). Reading. Same passage.
  Definition: `augFiltration (initJoint 𝒢₀ D h𝒢₀).rightCont P`, the right-continuous version
  augmented at each time by the `P`-null sets and frozen before `0` (`t ↦ aug(ℱ_{max t 0})`). The
  usual augmentation (right continuity and completeness). Representation choices: indexed by `ℝ`,
  constant on `(−∞, 0]`; `ℱ₀` written `𝒢₀`, the time-`0` field being its augmentation with
  `ℱ^D_{0+}`. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.enlJoint c9ac55281f8264f87e82c4bf9bff8a94 by=claude-author source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 -->

* `MVFBSDEJ.WellPosedness.System.TupleH` (`B:sec2:basis`). Reading. Passage (body.tex:150–170):
  `X_t ∈ ℝⁿ, Y_t ∈ ℝᵐ, Z_t ∈ ℝ^{m×d}, U_t ∈ L²(ν; ℝᵐ)`, `H := ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`,
  the Euclidean, Frobenius and `L²(ν)` norms and the Hilbert product norm `‖θ‖²_H`. Definition:
  `Tuple (ℝⁿ) (ℝᵐ) (EuclideanSpace ℝ (Fin m × Fin d)) (Lp ℝᵐ 2 ν)`, the matrix channel with the
  Euclidean (= Frobenius) norm, the product carrying the maximum of the channel norms.
  Representation choice: the max norm is equivalent to the Hilbert norm (same topology and Borel
  sets, same `L²`); every place that uses `‖·‖_H` — `W₂` (`w2H`), the growth weight of (5.3) —
  uses the Hilbert norm through `toL2`, and the assumptions use the channel norms separately.
  Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleH fd49e3c7112f415532925681da98a93f by=claude-author source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 -->

* `MVFBSDEJ.WellPosedness.System.tupleAt` (`B:sec2:basis`). Reading. Passage: the notation
  `Θ_t = (X_t, Y_t, Z_t, U_t)` (body.tex:20–22), used in §2.1. Definition: the point
  `(X_s(ω), Y_s(ω), (Z_{k,s}(ω)_j)_{k,j}, [e ↦ (U_{k,s}(ω, e))_k])` of `H`, the jump channel the
  `L²(ν)` class (zero when not square integrable, `uLift`). Representation choice: processes as
  coordinate families; the zero class off `L²(ν)` (a null set of `(ω, s)` for `U ∈ H²_N`).
  Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.tupleAt 5c7223a86c8e2dcd94922741f04aaf78 by=claude-author source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 -->

* `MVFBSDEJ.WellPosedness.System.leftLimProc` (`B:sec2:basis`). Reading. Passage: the predictable
  tuple `Θ⁻_s = (X_{s−}, Y_{s−}, Z_s, U_s)` (body.tex:22–23). Definition: `s ↦ leftLim (r ↦
  X_r(ω)) s`, so `Θ⁻_s = tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s`. Representation choice:
  `Function.leftLim`'s value where no left limit exists (paths of a solution have left limits a.s.).
  Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-author source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 -->

* `MVFBSDEJ.Law.lawP2` (`B:sec2:basis`, `B:sec2:difference-notation`). Reading. Passages:
  `μ_t = Law(Θ_t)` (body.tex:20–23), "`W₂` denotes the 2-Wasserstein distance … on `P₂(H)`, and by
  the Euclidean norm on `P₂(ℝⁿ)`" (171–172), and `Law(X_T)` in `δg_T` (232–236). Definition:
  `P.map Θ` as an element of `P2 F` when `Θ ∈ L²`, the Dirac mass at `0` otherwise.
  Representation choice: the default off `L²`, never used at an `L²` argument (the diagonal
  inputs, the node tuples and `X_T` are square integrable). Verdict: faithful with representation
  choices.
  <!-- def-review: MVFBSDEJ.Law.lawP2 ed84cd1114f294f90f45b5f95750d4cf by=claude-author source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->

* `APosteriori.PaperSpec.sec2_prp_enlargement` (`B:sec2:prp-enlargement`). Reading. Passage
  (body.tex:137–147): "a σ-finite, countably generated mark space `(E, ℰ, ν)`, so that
  `L²(ν; ℝᵐ)` is separable" (140–141); "The resulting filtration retains the Brownian–Poisson
  predictable representation property [Applebaum, §5.3], [HeWangYan, Theorem 13.49]"
  (146–147), for `d ≥ 1` (138). Proposition: `sec2_separable ∧ sec2_prp`. `sec2_separable`: for
  every σ-finite `ν` on a countably generated `E` and every `j ≥ 1`, `Lp ℝʲ 2 ν` is separable.
  `sec2_prp`: on every enlarged basis with `d ≥ 1` and `T > 0`, every real martingale `M` of
  `enlJoint 𝒢₀ D h𝒢₀` with `M_t ∈ L²` has a predictable pair `(Z, U)` vanishing off `[0, T]` of
  finite energy with `M_t = M₀ + ∫₀ᵗ Z dW + ∫₀ᵗ∫ U dÑ` a.s. for every `t ∈ [0, T]`
  (`RepresentsMart`), and any two such pairs have differences of zero energy. Correspondence:
  separability at `j = m` (broader: every `j ≥ 1`); the PRP of the enlarged filtration with the
  uniqueness of the integrands, which the property includes. Representation choices: real
  martingales (a vector martingale coordinatewise); a martingale on `[0, T]` read as one indexed by
  `ℝ` (it extends constantly before `0`, where `enlJoint` is constant, and by `M_T` after `T`);
  "retains" as the property stated for the enlarged filtration itself. Witness
  `sec2_prp_enlargement_hypotheses` (`M_t = E[W₁ − W₀ | ℱ_t]`, not a.s. zero). Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_prp_enlargement ed839d34f480cba187f2154fa59d4c48 by=claude-author source=B:sec2:prp-enlargement@697b35b45effe6166c2bdc36e32005d5a7f786ab5e268163ce9b6e19496bca55 -->

* `APosteriori.SolutionS` (`B:sec2:solution-class`). Reading. Passage (body.tex:174–187):
  `S²(ℝʲ) := {V càdlàg adapted : E sup_{t≤T} |V_t|² < ∞}`, `H²_W`, `H²_N` the predictable
  integrands with `E∫₀ᵀ|Z|²_F dt < ∞`, `E∫₀ᵀ‖U‖² dt < ∞`, `𝒮` their product, "A solution is an
  element `Θ ∈ 𝒮` satisfying (1.1)" (187). Definition: `PaperWeakSolution` (`X, Y` adapted on
  `[0, T]`, every path right-continuous on `[0, T)`, almost every path with left limits on
  `(0, T]`; `Z` predictable, `U` marked predictable, both vanishing off `[0, T]` with finite
  energy; the coefficient processes along `Θ` measurable with the integrability the integrals of
  (1.1) need (`PaperAdmissible`); `γ` represents `h` at `(Θ⁻_s, μ⁻_s)` in `L²(ν)` for a.e. `s`,
  a.s.;
  both identities of (1.1) at every `t ∈ [0, T]` on one set of full measure) with
  `X_sup : E sup_{t∈[0,T]} |X_t|² < ∞` and `Y_sup` (lower integral of `esq`). Correspondence: the
  `E sup` class and the equations. Representation choices: càdlàg as right-continuous paths with
  a.s. left limits (equivalent up to indistinguishability on the complete filtration); the
  vanishing off `[0, T]`; the integrability of the coefficient processes, which the paper leaves
  implicit (automatic under (A1)–(A2)); the laws at the null set of times where
  `E|Z_t|² = ∞` taken by `lawP2`'s default, the representatives of body.tex:189–190. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.SolutionS 327523dba68d2a760000000000000000 by=claude-author source=B:sec2:solution-class@6af06ddbdb07cca76d4bc7b2aea429ea4a53ecbe8d1ffc8e3697ad1f33bb40a7 -->

* `APosteriori.SolutionSEnl` (`B:sec2:solution-class`). Reading. Definition: `SolutionS` over
  `enlJoint 𝒢₀ D h𝒢₀` with its Brownian and Poisson filtration facts, the basis of §2.1. Verdict:
  faithful.
  <!-- def-review: APosteriori.SolutionSEnl fee486406b67239e72ff65534864243f by=claude-author source=B:sec2:solution-class@6af06ddbdb07cca76d4bc7b2aea429ea4a53ecbe8d1ffc8e3697ad1f33bb40a7 -->

* `APosteriori.PaperSpec.ContinuousSolution` (`B:sec2:solution-class`). Reading. Definition:
  `∃ γ, SolutionSEnl … (fun i ω => ξ₀ ω i) X Y Z U γ`, a solution of (1.1) in `𝒮` with initial
  datum `ξ₀`, the representative of the jump coefficient existential. "A solution is an element
  `Θ ∈ 𝒮` satisfying (1.1)". Verdict: faithful.
  <!-- def-review: APosteriori.PaperSpec.ContinuousSolution 3220c6ff72b9eb824e24c66c984ccbe2 by=claude-author source=B:sec2:solution-class@6af06ddbdb07cca76d4bc7b2aea429ea4a53ecbe8d1ffc8e3697ad1f33bb40a7 -->

* `MVFBSDEJ.WellPosedness.System.Coeffs` (`B:sec2:coefficients`). Reading. Passage
  (body.tex:194–204): `b, f, σ, h : [0, T] × H × P₂(H) → ℝⁿ, ℝᵐ, ℝ^{n×d}, L²(ν; ℝⁿ)`,
  `g : ℝⁿ × P₂(ℝⁿ) → ℝᵐ`, "We write `h(t, θ, e, μ) := h(t, θ, μ)(e)`". Definition: the five maps
  with these value spaces (`σ` in `EuclideanSpace ℝ (Fin n × Fin d)`, `h` in `Lp ℝⁿ 2 ν`), time
  ranging over `ℝ`. Representation choices: values off `[0, T]` unused; `h(t, θ, e, μ)` read along a
  solution through the jointly measurable representative `γ` of the solution notion. Verdict:
  faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs fd49e3c7112f41550000000000000000 by=claude-author source=B:sec2:coefficients@1ab06ff2945eca43a540f89adc84a0826cf290a91a9ec14972854c73c98d0833 -->

* `MVFBSDEJ.WellPosedness.Spec.JointBorel` (`B:sec2:coefficients`). Reading. Passage
  (body.tex:205): "The coefficients are deterministic and jointly Borel measurable". Definition:
  `(t, θ, μ) ↦ ψ(t, θ, μ)` Borel on `[0, T] × H × P₂(H)` for `ψ ∈ {b, σ, h, f}` (`h` into
  `L²(ν; ℝⁿ)`), `g` Borel on `ℝⁿ × P₂(ℝⁿ)`, the `P₂` spaces with the `W₂` topologies. Deterministic:
  the maps take no sample argument. Representation choice: Borel measurability of `h` as an
  `L²(ν)`-valued map. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel 6f73c7a1734b55b30000000000000000 by=claude-author source=B:sec2:coefficients@1ab06ff2945eca43a540f89adc84a0826cf290a91a9ec14972854c73c98d0833 -->

* `MVFBSDEJ.WellPosedness.System.diagonalInputs` (`B:def:diag`). Reading. Passage
  (body.tex:207–221):
  `𝒟_t := {(Θ, μ) ∈ L²(Ω, ℱ_t; H) × P₂(H) : μ = Law(Θ)}`; "Interior coefficient differences are
  evaluated between pairs in `𝒟_t`" (now the last sentence of the definition). Definition:
  `{p | StronglyMeasurable[ℱ t] p.1 ∧ MemLp p.1 2 P ∧ p.2 = lawP2 P p.1}`. The moved sentence is the
  quantification `∀ p ∈ diagonalInputs, ∀ p' ∈ diagonalInputs` of `LipInteriorAt` and `Mono27At`.
  Representation choice: functions with an `ℱ_t`-strongly-measurable version in place of classes
  (every class has such a representative). Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.diagonalInputs fcf89264f7b3c575afbaf0b8c6eade06 by=claude-author source=B:def:diag@99f46c2aff06f56ee61c80798e2a031cc4290fd632b10d59c9a807b2930248b8 -->

* `MVFBSDEJ.WellPosedness.Spec.LipInteriorAt` (`B:sec2:difference-notation`). Reading. Passage
  (body.tex:223–236): for `(Θ, μ), (Θ', μ') ∈ 𝒟_t`, `δΘ` componentwise and
  `δψ = ψ(t, Θ, μ) − ψ(t, Θ', μ')`, `δh(e)`; and the interior bound of (A2) (253–259) that uses
  it. Definition: for all `p, p' ∈ 𝒟_t`, a.s. `‖δb‖ + ‖δσ‖ + ‖δh‖ + ‖δf‖ ≤ L(‖δX‖ + ‖δY‖ + ‖δZ‖ +
  ‖δU‖ + W₂(μ, μ'))`, the coefficients at `t`. The difference notation at a pair of `𝒟_t`.
  Representation choice: `δh` as the difference of `L²(ν)` classes. Verdict: faithful with
  representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInteriorAt 5ad9199da021d476f2be26fbc20e44ad by=claude-author source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->

* `MVFBSDEJ.WellPosedness.Spec.LipTerminal` (`B:sec2:difference-notation`). Reading. Passage:
  "for `X_T, X'_T ∈ L²(Ω, ℱ_T; ℝⁿ)`, `δX_T := X_T − X'_T`, `δg_T := g(X_T, Law(X_T)) −
  g(X'_T, Law(X'_T))`" (232–236), with the terminal bound of (A2). Definition: for all strongly
  `ℱ_T`-measurable square-integrable `X_T, X'_T`, a.s. `|δg_T| ≤ L(|δX_T| + W₂(Law X_T,
  Law X'_T))`. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipTerminal ba56bc4929aee90fc20042d257c95726 by=claude-author source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->

* `MVFBSDEJ.WellPosedness.Spec.pairing27` (`B:sec2:difference-notation`). Reading. Passage: the
  differences at a pair of `𝒟_t` in the interior inequality of (A4) (282–290). Definition:
  `⟨δb, Gᵀ δY⟩ + ⟨δσ, Gᵀ δZ⟩_F + ⟨−δf, G δX⟩ + ∫ ⟨δh(e), Gᵀ δU(e)⟩ ν(de)` at two points and two
  laws. `G*` is `Gᵀ` (Euclidean adjoint, 268). Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.pairing27 3951ca541ad316db35cf5a08ab3dce91 by=claude-author source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->

* `MVFBSDEJ.WellPosedness.Spec.Mono27At` (`B:sec2:difference-notation`). Reading. Definition: for
  all `p, p' ∈ 𝒟_t`, the pairing at `(p.1 ω, p'.1 ω, p.2, p'.2)` is integrable and its expectation
  is `≤ −β₁ E[|Gᵀ δY|² + |Gᵀ δZ|²_F + ‖Gᵀ δU‖²] − β₂ E|G δX|²`. The interior inequality of (A4) at
  `t` over pairs of `𝒟_t`. Representation choice: the existence of the expectation, which the
  printed inequality presupposes, explicit. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Mono27At f8eb12ff2eed71b8d19f4b54d2691948 by=claude-author source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->

* `MVFBSDEJ.WellPosedness.Spec.Assumption23` (`B:sec2:difference-notation`). Reading. Passage:
  (A2) (body.tex:253–264) with the notation of 223–236 and "Whenever an interior assumption is
  stated `dt`-a.e., the exceptional null set is understood to be independent of the pair"
  (237–238, the passage of `B:sec2:single-null-set`). Definition: `0 ≤ L`,
  `∀ᵐ t ∈ [0, T], LipInteriorAt t L` and `LipTerminal T L`. The order `∀ᵐ t, ∀ pairs` is that
  sentence. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23 5ad9199da021d4760000000000000000 by=claude-author source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->

* `MVFBSDEJ.WellPosedness.Spec.Assumption25` (`B:sec2:difference-notation`). Reading. Passage:
  (A4) (body.tex:282–301) with the same notation. Definition: the terminal inequality
  `E⟨δg_T, G δX_T⟩ ≥ α E|G δX_T|²` for all `ℱ_T`-measurable square-integrable pairs (pairing
  integrable), `∀ᵐ t ∈ [0, T], Mono27At t G β₁ β₂`, and the admissible constants (`Constants`).
  Representation choice: integrability of the pairings explicit. Verdict: faithful with
  representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25 a0fc1ba9071e126c0000000000000000 by=claude-author source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->

* `APosteriori.PaperSpec.DiscreteSolution` (`B:eq:dfwd`, `B:eq:dbwd`). Reading. Passage
  (body.tex:320–347): the grid `t_i = iτ`, `τ = T/N`; `ΔW_i`, `ΔÑ_i(de) = Ñ((t_i, t_{i+1}], de)`,
  `E_i = E[· | ℱ_{t_i}]`; "The exact Euler solution satisfies, for `i = 0, …, N−1`", (3.1)
  `ΔXπ_i = b_iτ + σ_iΔW_i + ∫ h_i ΔÑ_i`, `Xπ₀ = ξ₀`, (3.2) `ΔYπ_i = −f_iτ + Zπ_iΔW_i +
  ∫ Uπ_i ΔÑ_i + ΔMπ_i`, `Yπ_N = g(Xπ_N, Law(Xπ_N))`, `ΔA_i := A_{i+1} − A_i`, the coefficients at
  `(t_i, Θπ_i, μπ_i)`. Definition: `IsScheme ∧ Follows C T ∧ ∀ a, X_{a,0} = ξ_{0,a}` a.s. Verdict:
  faithful (the components are read below).
  <!-- def-review: APosteriori.PaperSpec.DiscreteSolution 519db5cc57109103c5cbb4ad21be4b05 by=claude-author source=B:eq:dfwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 source=B:eq:dbwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme` (`B:eq:dfwd`, `B:eq:dbwd`). Reading. Definition:
  every forward coordinate `X_{i+1} = X_i + τ b_i + I_i(s_i)` a.s. and every backward coordinate
  `Y_{i+1} = Y_i − τ f_i + I_i(Z_i) + (M_{i+1} − M_i)` a.s. with `Y_N = g` a.s., where
  `I_i(z, u) = z · ΔW_i + ∫ u ΔÑ_i` and the tuple's fields are square integrable and adapted with
  `M` admissible (`HBackwardData`: `M₀ = 0`, `E_i ΔM_i = 0`, `ΔM_i ⊥ I_i U` for every
  square-integrable `ℱ_{t_i}`-measurable `U`). (3.1)–(3.2) coordinatewise. Representation choices:
  the admissibility of `Mπ`, which (3.2) leaves to "the orthogonal martingale in the discrete
  Kunita–Watanabe decomposition" (line 39) and to `Θπ ∈ 𝒮_π` (Theorem 3.5), is built into the
  tuple: (3.1)–(3.2) alone do not force it (`Z = U = 0`, `ΔM := ΔY + fτ` solves (3.2) for any `Y`),
  so "solution" is read in `𝒮_π`; the forward integrand of coordinate `a` the pair
  (`σ_{a·}`, `h_a`). Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme 87fe96b42e7ea1640000000000000000 by=claude-author source=B:eq:dfwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 source=B:eq:dbwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.Follows` (`B:eq:dfwd`, `B:eq:dbwd`). Reading. Passage
  (body.tex:337–347): `μπ_i := Law(Xπ_i, Yπ_i, Zπ_i, Uπ_i)`, `ψ_i := ψ(t_i, Θπ_i, μπ_i)`,
  `h_i(e) := h(t_i, …, e, μπ_i)`. Definition: the drift, forward integrand and driver fields at
  node `i` equal `b, (σ, h), f` at `gridPt T N i`, the node state `(X_i, Y_i, Z_i, U_i) ∈ H` and
  its law `lawP2`, and `g` equals `g(X_N, Law X_N)`, on every coordinate. Verdict: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Follows f3cf380e467350bf0000000000000000 by=claude-author source=B:eq:dfwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 source=B:eq:dbwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 -->

* `APosteriori.gridPt` (`B:eq:dfwd`, `B:eq:dbwd`). Reading. Passage: `t_i := iτ`, `τ := T/N`
  (321–322). Definition: `gridPt T N i = i · (T/N)`. Verdict: faithful.
  <!-- def-review: APosteriori.gridPt ec0979baedac5e59e16cf05cacc9e0f7 by=claude-author source=B:eq:dfwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 source=B:eq:dbwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 -->

* `APosteriori.levyL2GridDriversEnl` (`B:eq:dfwd`, `B:eq:dbwd`). Reading. Passage (320–329): the
  node σ-algebras `ℱ_{t_i}` and the increments over `(t_i, t_{i+1}]`. Definition: grid drivers with
  `ℱ_i = enlJoint 𝒢₀ D h𝒢₀ (iτ)`, step `τ`, and at node `i` the cell step over `(iτ, (i+1)τ]` on
  `ℝᵈ × L²(ν)` integrands, `(z, u) ↦ z · ΔW_i + ∫ u ΔÑ_i` extended to `ℱ_{t_i}`-measurable `L²`
  integrands. Verdict: faithful.
  <!-- def-review: APosteriori.levyL2GridDriversEnl 2b04e66632c6e5f83ef800d8a28fdb63 by=claude-author source=B:eq:dfwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 source=B:eq:dbwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 -->

* `APosteriori.PaperSpec.lem_kw` (`B:lem:kw`). Reading. Passage (body.tex:411–437): for
  `R ∈ L²(Ω, ℱ_{t_{i+1}}; ℝᵐ)` with `E_i[R] = 0`, "There exist unique `Z ∈ L²(Ω, ℱ_{t_i};
  ℝ^{m×d})`, `U ∈ L²(Ω, ℱ_{t_i}; L²(ν; ℝᵐ))`, and an admissible increment `ΔM ∈ L²(Ω,
  ℱ_{t_{i+1}}; ℝᵐ)` such that" (3.4) `R = Z ΔW_i + ∫ U(e) ΔÑ_i(de) + ΔM`; "Moreover,
  `Z = τ⁻¹E_i[R ΔW_iᵀ]`, while `U` is uniquely characterised by `E_i[⟨R, ∫ a ΔÑ_i⟩] =
  τ ∫ ⟨U(e), a(e)⟩ ν(de)` for every square-integrable `ℱ_{t_i}`-measurable test integrand `a`".
  Proposition: on every enlarged basis, for `τ > 0`, `i : Fin N` and `R : Fin m → Ω → ℝ` with each
  `R_c ∈ L²`, `ℱ_{(i+1)τ}`-measurable and `E[R_c | ℱ_{iτ}] = 0`: there are `Z_c ∈ ℝᵈ`,
  `U_c ∈ L²(ν)`, `ΔM_c` with `IsKWDecomp` for each `c` (square integrable, `Z_c, U_c`
  `ℱ_{iτ}`-measurable, `ΔM_c` `ℱ_{(i+1)τ}`-measurable and admissible, `R_c = ∑_j Z_{c,j} ΔW^j_i +
  ∫ U_c ΔÑ_i + ΔM_c` a.s.); any other decomposition agrees a.s. in all three; `Z_{c,j} =
  τ⁻¹E_i[R_c ΔW^j_i]`; `E_i[R_c ∫ a ΔÑ_i] = τ∫ U_c a dν` for every square-integrable
  `ℱ_{iτ}`-measurable `a : Ω → L²(ν)`; and every square-integrable `ℱ_{iτ}`-measurable `U'`
  satisfying that formula for all `a` equals `U_c` a.s. Correspondence: existence (3.4), the
  uniqueness ("unique" of `Z, U`, and of `ΔM`, which (3.4) then determines), the Brownian formula,
  the weak jump formula, and "uniquely characterised" as the last conjunct. Representation
  choices: coordinatewise in `R` with scalar test integrands, equivalent to the vector form by
  linearity (`a = ∑_c a_c e_c`); row `c` of `Z` as `Z_c ∈ ℝᵈ`; any `τ > 0`, `N`, `d` (broader).
  Witness `lem_kw_hypotheses` (`R = (ΔW₀)² − τ`). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.lem_kw ed839d34f480cba10a3075c1e5e98200 by=claude-author source=B:lem:kw@783a86c105317f22f89473c254f6630537e88b0b21e123ee7dcba1cf2be9bb99 -->

* `APosteriori.PaperSpec.sec3_orthogonal_witness` (`B:sec:scheme`). Reading. Passage
  (body.tex:441–445): "For `d ≥ 1`, a nonzero admissible increment is `ΔM_i =
  ((ΔW^{(1)}_i)² − τ)e₁`, where `e₁` is the first coordinate vector of `ℝᵐ`", admissibility by
  Definition 3.2 (374–388). Proposition: on every enlarged basis, for all `τ > 0`, `i : Fin N` and
  `j : Fin d`, `(ΔW^j_i)² − τ` is an admissible increment (`IsAdmissibleIncr`: `L²`,
  `ℱ_{(i+1)τ}`-measurable, `E_i[ΔM] = 0`, `E_i[ΔM ΔW^k_i] = 0` for all `k`,
  `E_i[ΔM ∫ a ΔÑ_i] = 0` for all square-integrable `ℱ_{iτ}`-measurable `a`) and not a.s. zero.
  Correspondence: the vector `((ΔW^{(1)})² − τ)e₁` is admissible iff its first coordinate is (the
  others vanish) and nonzero iff that coordinate is; `d ≥ 1` is the existence of `j : Fin d`.
  Representation choices: the scalar coordinate in place of the vector; every step `i`, coordinate
  `j` and `τ > 0` (broader: the printed claim is `j = 0`). Witness
  `sec3_orthogonal_witness_hypotheses`. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec3_orthogonal_witness ed839d34f480cba13c2ca528ed44f170 by=claude-author source=B:sec:scheme@60898cf7121a745eb3af1e58495da9e703077d55a0f48775f7ed3b4e93aeff20 -->

* `APosteriori.CoupledFBSDEJ.HVecPert` (`B:sec3:perturbation-norm`). Reading. Passage
  (body.tex:449–483): `χ_i ∈ ℝⁿ, γ_i ∈ ℝ^{n×d}, η_i ∈ L²(ν; ℝⁿ), φ_i ∈ ℝᵐ` square-integrable
  `ℱ_{t_i}`-measurable, `ζ ∈ L²(Ω, ℱ_T; ℝᵐ)`, the source `s = (χ, γ, η, φ, ζ)`. Definition: per
  forward coordinate `a` the drift defects `χ_{a,i}` and the integrand defects
  `γ_{a,i} ∈ ℝᵈ ⊕₂ L²(ν)` (row `a` of `γ_i`, coordinate `a` of `η_i`), per backward coordinate
  `c` the defects `φ_{c,i}` and `ζ_c`, all `L²`, the interior ones `ℱ_{t_i}`-measurable and `ζ_c`
  `ℱ_{t_N} = ℱ_T`-measurable. Representation choice: coordinatewise, `(γ, η)` paired. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert 02853f9d3b6e75680000000000000000 by=claude-author source=B:sec3:perturbation-norm@164fe1a47a5d053e866a196b206c17d2bb84b72e56e9f3acdb99e2d9eaf75ed1 -->

* `APosteriori.CoupledFBSDEJ.HVecPert.normSq` (`B:sec3:perturbation-norm`). Reading. Passage:
  "the squared norm of its interior terms is" (3.7) `𝒫 := ∑_{i<N} τ E[|χ_i|² + |γ_i|²_F +
  ‖η_i‖²_{L²(ν)} + |φ_i|²]` (472–479). Definition: `∑_i τ (∑_a E χ²_{a,i} + ∑_a E‖γ_{a,i}‖² +
  ∑_c E φ²_{c,i})` (`pχ + pγ + pφ`), with `∑_a E‖γ_{a,i}‖² = E|γ_i|²_F + E‖η_i‖²`. Term by term
  (3.7). Verdict: faithful. (3.8) `‖s‖²_src = 𝒫 + E|ζ|²` has no listed carrier; see Findings.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.normSq dc32d8221309754395e6b68b800d9f68 by=claude-author source=B:sec3:perturbation-norm@164fe1a47a5d053e866a196b206c17d2bb84b72e56e9f3acdb99e2d9eaf75ed1 -->

* `APosteriori.PaperSpec.prop_pert_two` (`B:prop:pert`). Reading. Passage (body.tex:499): "The
  same estimate holds for two perturbed solutions, with `s` replaced by `s¹ − s²`", after (3.9)
  under (A1)–(A4), Convention 3.1, `τ < τ_stab`. Proposition: the quantifier order and hypotheses of
  `prop_pert` (its own `τs, Cs` of the seven reals first), and for all `pert₁, pert₂` and all
  `Θ₁, Θ₂` with `IsPerturbedScheme pertₖ` and `Follows C T`: `Dπ(Θ₁, Θ₂) ≤ Cs (∑_a E(X¹_{a,0} −
  X²_{a,0})² + ∑_c E(ζ²_c − ζ¹_c)² + ∑_i T/N (∑_a E(χ² − χ¹)² + ∑_a E‖γ² − γ¹‖² +
  ∑_c E(φ² − φ¹)²))`. Correspondence: `δ` the difference of the two solutions; the right side is
  `Cs(E|δX₀|² + ‖s² − s¹‖²_src)` by (3.7)–(3.8), and `‖s² − s¹‖ = ‖s¹ − s²‖`; both solutions in
  `𝒮_π`, evaluated at their own laws, with no initial condition. "The same estimate" read as the
  same constants: an exact solution solves (3.5)–(3.6) with zero data
  (`IsScheme.isPerturbedScheme_zero`), so this clause at `Θ₁ = Θπ`, `pert₁ = 0` is `prop_pert`
  with the same `τs, Cs`; its pair of functions serves both clauses. Representation choices as in
  `prop_pert`. Witness `sec4_hypotheses` (`Θ₁ = Θ₂ = Θπ`, zero data). Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_pert_two ed839d34f480cba17bd05c196dcf2f49 by=claude-author source=B:prop:pert@817742f982ed030e34b593c293dce8f46c1c7cf28fa0e7aa2bbd0821d9bd81df -->

* `APosteriori.PaperSpec.def_Dpi_norm` (`B:sec3:Dpi-norm`). Reading. Passage (body.tex:552–555):
  "The discrete error (1.2) is `Dπ = ‖Θ̂ − Θπ‖²_{𝒮_π}`", with (3.3) (406–409):
  `‖Θ‖²_{𝒮_π} := max_i E|X_i|² + max_i E|Y_i|² + ∑_{i<N} τ(E|Z_i|²_F + E‖U_i‖²) + E|M_N|²`.
  Proposition: on every enlarged basis and grid, for all `Θ, Θ' ∈ 𝒮_π`, `Dπ(Θ, Θ')` equals
  `max_k ∑_a E(δX_{a,k})² + max_k ∑_c E(δY_{c,k})² + ∑_i T/N (∑_c E|δZ_{c·,i}|² +
  ∑_c E‖δU_{c,i}‖²) + ∑_c E(δM_{c,N})²`, (3.3) at `Θ − Θ'` by channel. Correspondence: (1.2) and
  (3.3) term by term, the `ℝᵈ ⊕₂ L²(ν)` integrand split into `fst` and `snd`. Representation
  choice: every second argument (broader; the printed claim is `Θ' = Θπ`). Witness
  `def_Dpi_norm_hypotheses`. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.def_Dpi_norm ed839d34f480cba16e21de0dffffb288 by=claude-author source=B:sec3:Dpi-norm@dc32047e6a6782e1e864288c554f02b861e8138fb9d917343a93bb2da390c421 -->

* `APosteriori.PaperSpec.def_reg_projection` (`B:def:grid-sampling`). Reading. Passage
  (body.tex:770–781): `Z̄_i := τ⁻¹E_i[∫_{t_i}^{t_{i+1}} Z_s ds]`, `Ū_i` likewise; "Then `Z̄_i` and
  `Ū_i` are the `L²`-projections of `Z` and `U` onto the `ℱ_{t_i}`-measurable constants on
  `[t_i, t_{i+1}]`". Proposition: for every probability space, filtration `ℱ`, complete real inner
  product space `H`, process `V : Ω → ℝ → H` jointly strongly measurable with
  `E∫_a^b ‖V_t‖² dt < ∞`, and `a < b`: `cellAvg ℱ P V a b = (b − a)⁻¹E[∫_a^b V_s ds | ℱ_a]` is
  `ℱ_a`-measurable and `L²`, and for every `ℱ_a`-measurable `L²` `A`, with
  `err(A) = E∫_a^b ‖A − V_t‖² dt`: `err(A) = (b − a)E‖A − avg‖² + err(avg)`, `err(avg) ≤ err(A)`,
  and `err(A) = err(avg)` iff `A = avg` a.s. Correspondence: the projection onto the closed
  subspace of `ℱ_a`-measurable time-constant elements of `L²(Ω × [a, b]; H)`, characterised by the
  Pythagoras identity, with the minimality and uniqueness it gives. Instantiation: `H = ℝ^{m×d}`
  (Frobenius) with `V = zMat Z` and `H = L²(ν; ℝᵐ)` with `V = uFib ν U`, `a = t_i`, `b = t_{i+1}`,
  `ℱ = enlJoint`, which is `zCell`, `uCell`. Representation choices: broader (any `H`, `ℱ`, `V`;
  no adaptedness of `V`); the joint measurability and finite energy of `Z, U`, which the paper takes
  from `Θ ∈ 𝒮`, explicit; errors in `[0, ∞]`. Witness `def_reg_projection_hypotheses` (the zero
  process on `[0, 1]`; see Findings). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.def_reg_projection ed839d34f480cba1fae8d08c569680b5 by=claude-author source=B:def:grid-sampling@49dcb310bf610abacbc9d1df4fb30ea68ab6882ff999761fd89e05cff47952ef -->

* `APosteriori.reg` (`B:def:Reg`). Reading. Passage (body.tex:783–792): (5.2) `Reg(τ) :=
  max_{i<N} sup_{t∈[t_i,t_{i+1}]}(E|X_t − X̄_i|² + E|Y_t − Ȳ_i|²) + ∑_{i<N} E∫_{t_i}^{t_{i+1}}
  (|Z_s − Z̄_i|²_F + ‖U_s − Ū_i‖²) ds`, with the sampled tuple of Definition 5.2. Definition:
  `regState + regIntegrand`, `regState = ⨆_{i<N} ⨆_{t∈[t_i,t_{i+1}]} (E‖X_t − X_{t_i}‖² +
  E‖Y_t − Y_{t_i}‖²)` and `regIntegrand = ∑_{i<N} E∫_{[t_i,t_{i+1}]}(‖zMat Z − zCell‖² +
  ‖uFib U − uCell‖²) ds`, `t_i = gridPt T N i`, the cell averages over the filtration given.
  Term by term (5.2). Representation choices: values in `[0, ∞]` (lower integrals); the max over
  finitely many cells as a supremum; `uFib`'s zero class off `L²(ν)` (a null set for `U ∈ H²_N`).
  Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.reg 0a10238a60cdd9b0ced41e21a8e1bfcb by=claude-author source=B:def:Reg@5eb65ae67dbdf8eca866c34ae24e6a3ee4f2d5f48c872879fd60ea414ba1e76d -->

* `APosteriori.sampledTuple` (`B:sec7:aux-tuple`). Reading. Passage (body.tex:838–845): "For
  `0 ≤ i < N`, set `Θ̄_i := (X̄_i, Ȳ_i, Z̄_i, Ū_i)`, `μ̄_i := Law(Θ̄_i)`", with Definition 5.2.
  Definition: `(X_{t_i}, Y_{t_i}, zCell i, uCell i) ∈ H` for `i : ℕ`. Representation choice:
  defined for every `i`, used at `i < N`; the law is `lawP2` of it at the use sites. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.sampledTuple 3663911781d8edaf2c7b9d0f0f70a40b by=claude-author source=B:sec7:aux-tuple@94f804dbaf7a50f18225bcc83c9cc388b35ca63749d4d0f6ee4ec4685f72bd3e -->

* `APosteriori.sampledCand` (`B:sec7:aux-tuple`). Reading. Passage: "Hence `Θ̄ ∈ 𝒮_π`" (838) for
  `Θ̄ = (X̄, Ȳ, Z̄, Ū, 0)` of Definition 5.2. Definition: the candidate with `X_{a,i} =
  X_a(t_i)`, `Y_{c,i} = Y_c(t_i)` (`i ≤ N`), integrand `(Z̄_{c·,i}, Ū_{c,i})`, `M = 0`, its
  membership in `𝒮_π` proved from `SolutionSEnl`; its node state is `sampledTuple`
  (`nodeState_sampledCand`), so `b̄_i, σ̄_i, f̄_i, h̄_i` are the coefficients along it at its own
  laws (`evalB_sampledCand`, …). Verdict: faithful.
  <!-- def-review: APosteriori.sampledCand e1caf3e223d1a1dc3eb835069423bf0a by=claude-author source=B:sec7:aux-tuple@94f804dbaf7a50f18225bcc83c9cc388b35ca63749d4d0f6ee4ec4685f72bd3e -->

* `APosteriori.auxFwdStep` (`B:sec7:aux-tuple`). Reading. Passage (body.tex:845–862): `b̄_i,
  σ̄_i, f̄_i, h̄_i(e)` at `(t_i, Θ̄_i, μ̄_i)` and (5.4) `ΔX̃_i := b̄_iτ + σ̄_iΔW_i + ∫ h̄_i ΔÑ_i`.
  Definition: `τ · evalB(sampledCand) j a + I_j(evalS(sampledCand) j a)`. The forward increment of
  (5.4) on coordinate `a`. Verdict: faithful.
  <!-- def-review: APosteriori.auxFwdStep ca93831a246dca8d14ef52c223df83b6 by=claude-author source=B:sec7:aux-tuple@94f804dbaf7a50f18225bcc83c9cc388b35ca63749d4d0f6ee4ec4685f72bd3e -->

* `APosteriori.auxBwdStep` (`B:sec7:aux-tuple`). Reading. Passage: (5.4) `ΔỸ_i := −f̄_iτ +
  Z̄_iΔW_i + ∫ Ū_i ΔÑ_i`. Definition: `τ · evalF(sampledCand) j c − I_j((Z̄, Ū)_{c,j})`, entering
  with a minus sign: `ΔỸ = −auxBwdStep`. Verdict: faithful.
  <!-- def-review: APosteriori.auxBwdStep 8cdb2eed8b69cc96a9272a7405bc3de0 by=claude-author source=B:sec7:aux-tuple@94f804dbaf7a50f18225bcc83c9cc388b35ca63749d4d0f6ee4ec4685f72bd3e -->

* `APosteriori.auxSampled` (`B:sec7:aux-tuple`). Reading. Passage (body.tex:853–862): "Define the
  auxiliary tuple `Θ̃ := (X̃, Ỹ, Z̄, Ū, 0)` by `X̃₀ = X̄₀`, `Ỹ₀ = Ȳ₀`, and (5.4)". Definition: the
  candidate `X̃_k = X̄₀ + ∑_{j<k} auxFwdStep_j`, `Ỹ_k = Ȳ₀ − ∑_{j<k} auxBwdStep_j`, integrands those
  of `sampledCand`, `M = 0`. Representation choice: the hypothesis `EvalMemLp` (the coefficients
  along `Θ̄` square integrable), under which `Θ̃ ∈ 𝒮_π`; the paper leaves it implicit (it follows
  from (A1)–(A2)). Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.auxSampled 99d8076223e5269d0720d603e2c97f64 by=claude-author source=B:sec7:aux-tuple@94f804dbaf7a50f18225bcc83c9cc388b35ca63749d4d0f6ee4ec4685f72bd3e -->

## Findings

No proposition or definition read here fails to state the printed text; every clause marked
`reread` in T1–T3 got a reading. What a later auditor should look at:

* **(1.4) is false as printed** (body.tex:37–38, 55–58): "Theorem 4.1 shows that, on sufficiently
  fine grids, `c Eπ ≤ Dπ ≤ C Eπ`" for "a square-integrable adapted approximation". The refutation
  `not_thm_discrete_printed` stands at `aef0a71f` (now with no printed hypotheses at all). A
  manuscript fix: line 38 "an admissible approximation (an element of `𝒮_π`)", as in the
  abstract (line 23) and §1.1 (line 100).
* **Clause name stale** in `B:intro:equiv` and `B:eq:intro-equiv`: "(1.4) as printed: …, under the
  assumptions of Section 2, …" quotes a qualifier no longer printed; rename it and the `corrects`
  of the `thm_discrete` clause.
* **Scope notes quoting removed or changed text**: `B:abstract` (main quote "any square-integrable
  adapted grid approximation with an admissible orthogonal-martingale component", now "any
  admissible grid approximation"); `B:intro:equiv`, `B:eq:intro-equiv` (main quote "Under the
  assumptions of Section 2, Theorem 4.1 gives"; "under (A1)–(A4) (the assumptions of §2…)" should
  become Theorem 4.1's hypotheses as the weakest form); `B:sec2:basis` (the deleted
  fixed-compensator sentence, "[BBP] setting"); `B:sec2:solution-class` (line 187 wording);
  `B:def:diag` / `B:sec2:difference-notation` (the moved sentence on pairs in `𝒟_t` is carried by
  the quantification of `LipInteriorAt`, `Mono27At`; drop it from the second note); `B:eq:dfwd`
  (the deleted "Throughout this section…"); `B:sec:scheme` (old witness sentence as main quote);
  `B:sec3:perturbation-norm` (δ sentence cited at "lines 483–487 at 3d0a2127", now 468–472);
  `B:prop:pert` (old two-solution sentence quoted as line 499; now "with `s` replaced by
  `s¹ − s²`", right side `C_stab(E|δX₀|² + ‖s‖²_src)`); `B:sec3:Dpi-norm` ("Equivalently," gone);
  `B:def:grid-sampling` (says `sampledTuple`, `sampledCand` are reviewed in the closures of
  `lem_regvanish` and `def_reg_projection`; the closure of `def_reg_projection` holds `cellAvg`
  only and that of `lem_regvanish` `reg`, `zCell`, `uCell`, `cellAvg`; the two are defs of
  `B:sec7:aux-tuple`).
* **Carriers missing from definition entries**: (3.8) `‖s‖²_src = 𝒫 + E|ζ|²` has no listed
  definition in `B:sec3:perturbation-norm` (`HVecPert.pζ` is E|ζ|²; `prop_pert` writes the sum
  inline). (1.2) and (1.3) on the class of line 38 are `dpiWith`, `epiWith` (`resYWith`), not
  listed in `B:eq:Dpi`, `B:eq:intro-epi`, whose `HVecCand.Dpi`, `HVecCand.Epi` cover `𝒮_π` only.
* **Witness of `def_reg_projection`** is the zero process on `[0, 1]`; it shows the hypotheses
  can be met, but not by a nonzero process; a cell of a solution's `Z` would be the intended
  instance.
* **Convention 3.1 constants**: the statements tie the node constants to `L, β₁, β₂` of (A2),
  (A4); the null-set representative of body.tex:356–373 needs `max{L, β₁‖G‖, β₂‖G‖}`. Covered by
  applying the clause at the larger `L` (A2 is monotone in `L`), with the constants then depending
  on it; recorded in the reading of `thm_discrete`, worth a line in the next review.
* **Docstrings with stale numbers or quotes** (hash-neutral if docstrings are outside the hashes):
  `PaperSpec/Sec4Printed.lean` (`3d0a2127`, "under the assumptions of Section 2", `resYWith`
  "(3.9)" for (3.11)); `PaperSpec/Sec3.lean` (`3d0a2127`, "(3.4)–(3.5)" for (3.5)–(3.6), old
  two-solution quote); `PaperSpec/Sec3Projection.lean` ("Lemma 3.4" for 3.3, old witness quote);
  `PaperSpec/Sec6.lean` (`4fe69c21` numbering; `rem_cont_rate` quotes "with `C` and `τ₀` allowed
  to depend additionally on the implied constants", now "after increasing `C` and decreasing `τ₀`
  if necessary"); `HVecBare.lean` ("Definition 3.7", "Definition 3.3" for 3.6, 3.2);
  `Spec/Convention31.lean` ("Remark 3.2", now an unnumbered paragraph).
* `B:intro:contributions` (B) calls Theorem 5.6 "the jump analogue of [RSZ, Theorem 4.3]" while
  §1.1 (lines 71–73) says that theorem is for `M̂ = 0`; a statement about cited work, not a clause.
