# Auditor readings at aef0a71f: AU2

Readings of §3 (body.tex 317–556) and §4 (body.tex 557–749) at `aef0a71f`, against the Lean
terms and their definition closures in the repository at branch `repin-aef0a71`. Definitions of
the companion library (`PaperWeakSolution`, `Assumption22`–`25`, `JointBorel`, `enlJoint`) and
`Convention31` were read only as far as the meaning of the entries below needs them.

* `APosteriori.gridPt` (`B:eq:dfwd`, `B:eq:dbwd`). `gridPt T N i = i·(T/N)`: the node
  `t_i = iτ`, `τ = T/N`, of the uniform grid π (lines 320–323). It agrees with the node
  `gridNode τ i = i·τ` of the drivers at `τ = T/N`. Verdict: faithful.
  <!-- def-review: APosteriori.gridPt ec0979baedac5e59e16cf05cacc9e0f7 by=claude-auditor source=B:eq:dfwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 source=B:eq:dbwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 -->
* `APosteriori.levyL2GridDriversEnl` (`B:eq:dfwd`, `B:eq:dbwd`). The grid drivers over the
  enlarged filtration `enlJoint 𝒢₀ D h𝒢₀` (the usual augmentation of the filtration of `W`, `N`
  and an independent `𝒢₀`, §2.1): node σ-algebras `ℱ_{t_i}`, step `τ`, and at each node the
  cell step `I_i(z, u) = z·ΔW_i + ∫ u ΔÑ_i` over `(t_i, t_{i+1}]` on integrands in
  `ℝᵈ ⊕₂ L²(ν)` (the Brownian and jump legs are identified in `gridDW_ae_eq_I` and
  `gridJump_indicator_ae_eq`). This is the `ΔW_i`, `ΔÑ_i`, `E_i` of lines 324–329. Verdict:
  faithful with representation choices (the two increments enter as one linear isometric step on
  the product integrand space).
  <!-- def-review: APosteriori.levyL2GridDriversEnl 2b04e66632c6e5f83ef800d8a28fdb63 by=claude-auditor source=B:eq:dfwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 source=B:eq:dbwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 -->
* `APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme` (`B:eq:dfwd`, `B:eq:dbwd`). Every forward
  coordinate satisfies `X_{a,i+1} = X_{a,i} + τ b_{a,i} + I_i(s_{a,i})` a.s., and every backward
  coordinate `Y_{c,i+1} = Y_{c,i} − τ f_{c,i} + I_i(Z_{c,i}) + ΔM_{c,i}` a.s. and `Y_{c,N} = g_c`.
  With `s_{a,i} = (σ_{a·}, h_a)` and `Z_{c,i} = (Z_{c·}, U_c)` this is (3.1)–(3.2) coordinatewise;
  the coefficient values are free fields tied to the coefficients by `Follows`; the initial
  condition is in `DiscreteSolution`. The tuple carries `L²`, adapted states and an `M` with
  `M₀ = 0`, centred increments orthogonal to every increment `I_i U`, which is Definition 3.2
  (`isAdmissible_iff`). Verdict: faithful with representation choices (coordinatewise; free
  coefficient fields; increments through `ℱ_{t_{i+1}}`-measurable representatives).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme 87fe96b42e7ea1640000000000000000 by=claude-auditor source=B:eq:dfwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 source=B:eq:dbwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 -->
* `APosteriori.CoupledFBSDEJ.HVecTuple.Follows` (`B:eq:dfwd`, `B:eq:dbwd`, `B:eq:pfwd`,
  `B:eq:pbwd`). The fields `b, s, f, g` equal `b, (σ, h), f` at `(t_i, Θ_i, Law Θ_i)` and
  `g(X_N, Law X_N)`, with `Θ_i = (X_i, Y_i, Z_i, U_i)` the node state, as functions (not only
  a.s.). This is the evaluation at the left endpoints along the scheme (lines 336–347) and along
  the perturbed solution at its own laws (lines 454–462). Since the fields of an `HVecTuple`
  are square integrable, `Follows` also says the evaluations are; under (A2) at the nodes they
  are (`evalMemLp_of_lipschitzAt`). Verdict: faithful with representation choices (pointwise
  equality of fields; square integrability of the evaluations, implied at the nodes by (A2)).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Follows f3cf380e467350bf0000000000000000 by=claude-auditor source=B:eq:dfwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 source=B:eq:dbwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 source=B:eq:pfwd@733713084093e8135299949431d227894b277c3cf0e2da333ac8f41f6b942844 source=B:eq:pbwd@733713084093e8135299949431d227894b277c3cf0e2da333ac8f41f6b942844 -->
* `APosteriori.PaperSpec.DiscreteSolution` (`B:eq:dfwd`, `B:eq:dbwd`). `IsScheme ∧ Follows ∧
  X₀ = ξ₀ a.s.` over `levyL2GridDriversEnl` with `τ = T/N`: (3.1)–(3.2) with `X^π_0 = ξ₀`,
  `Y^π_N = g(X^π_N, Law X^π_N)`, coefficients at the left endpoints with the law of the whole
  tuple, solution in `𝒮_π`. Verdict: faithful.
  <!-- def-review: APosteriori.PaperSpec.DiscreteSolution 519db5cc57109103c5cbb4ad21be4b05 by=claude-auditor source=B:eq:dfwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 source=B:eq:dbwd@8431b6250c18fe9402bf5269e4bc243905f4b4d7cb1d8271d341c5102d7d0c13 -->
* `APosteriori.PaperSpec.conv_nodewise_not_implied` (`B:conv:nodewise`). Over every filtered
  probability space and mark space, for every `d` and `T > 0`, there are coefficients with
  `n = m = 1` satisfying joint Borel measurability, (A1) for every `ξ₀ ∈ L²(ℱ₀)`, (A2), the rank
  condition and (A4), and a grid on which `Convention31` fails for every coupling matrix and all
  constants. The printed sentence "This is needed because the corresponding assumptions hold only
  dt-a.e." (lines 352–353) in its weakest reasonable reading is that the dt-a.e. conditions do
  not give the node conditions; the clause shows a counterexample, stronger than needed (every
  basis, all constants and matrices), so it is not a straw man. Witness: no hypotheses beyond a
  basis, given. Verdict: broader.
  <!-- spec-review: APosteriori.PaperSpec.conv_nodewise_not_implied ed839d34f480cba14f44dc21dac3bbe6 by=claude-auditor source=B:conv:nodewise@86b9bc92ad30d255b9ec9420154dc59bf87cc50379e709fb6bde8e94c87f9ffd -->
* `APosteriori.SolutionS` (`B:sec3:exceptional-set`). A solution of (1.1) in `𝒮`: the companion
  `PaperWeakSolution` (states adapted on `[0, T]`, right-continuous paths, a.s. left limits;
  `Z` predictable, `U` marked predictable with finite energy; the drift, diffusion, driver
  processes along `Θ_s` and a representative `γ` of `h(s, Θ⁻_s, ·, μ⁻_s)` measurable with finite
  energy; both identities of (1.1) at every `t` on one full-measure set) with
  `E sup_{t≤T}|X_t|² < ∞` and `E sup_{t≤T}|Y_t|² < ∞`. This is the class 𝒮 of §2.1 with the
  equations (1.1), which "the continuous-time equations are unchanged" (lines 371–372) refers
  to. Verdict: faithful with representation choices (coordinate functions; every path
  right-continuous; the jump coefficient through a representative `γ`; the integrals of (1.1)
  required to exist along the solution).
  <!-- def-review: APosteriori.SolutionS 327523dba68d2a760000000000000000 by=claude-auditor -->
* `APosteriori.SolutionS.mk` (`B:sec3:exceptional-set`). The structure constructor of
  `SolutionS`, the same class. Verdict: faithful.
  <!-- def-review: APosteriori.SolutionS.mk ab0e744caaae92910000000000000000 by=claude-auditor -->
* `APosteriori.PaperSpec.rem_nodewise_redefine_exceptional` (`B:sec3:exceptional-set`). Under
  joint Borel measurability, (A1)–(A4), `n, m ≥ 1`, `T > 0`: (a) a measurable Lebesgue-null
  `S ⊆ [0, T]` exists off which the interior conditions of (A2), (A4) hold at every `t`; (b) for
  every such `S`, `redefineOn C S G β₁ β₂` (the maps `(−β₁Gᵀy, −β₁Gᵀz, −β₁Gᵀu, β₂Gx)` on `S`,
  `C` off it, `g` unchanged) satisfies `Convention31` on every grid with
  `L̂ = max(L, β₁‖G‖, β₂‖G‖)` and the same `G, β₁, β₂`. (a) is the presupposition of "the
  exceptional dt-null set" (line 356, with lines 237–238); (b) is the paragraph's printed
  conclusion "these maps satisfy (A4) with equality and (A2) with L enlarged to max{L, …}",
  whose `max` with `L` concerns the combined coefficients, read at the nodes where Convention 3.1
  asks for it (the every-`t` content for the maps themselves is `rem_nodewise_linear_Lhat`). The
  witness has a non-empty exceptional set at which (A2) and (A4) fail. Verdict: faithful with
  representation choices (the null set taken measurable inside `[0, T]`; the conclusion stated
  at the grid nodes of every grid).
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_redefine_exceptional ed839d34f480cba157a4c59d05392164 by=claude-auditor source=B:sec3:exceptional-set@d40d3ac44c0d76e9f42b83b67985027b361076b6fe0c5c255f8b2b46a67fe283 -->
* `APosteriori.PaperSpec.rem_nodewise_linear_Lhat` (`B:sec3:exceptional-set`). For `β₁, β₂ ≥ 0`,
  every `L, t`, tuples and laws: the differences of `linearGenerator G β₁ β₂` (checked:
  `b = −β₁Gᵀy`, `σ = −β₁Gᵀz`, `h = −β₁Gᵀu`, `f = β₂Gx`) are bounded by `L̂` times
  `|δx| + |δy| + |δz| + ‖δu‖`, and `pairing27` equals `−β₁(|Gᵀδy|² + |Gᵀδz|² + ‖Gᵀδu‖²) −
  β₂|Gδx|²` pointwise. That is lines 369–371 for "these maps": the Lipschitz bound without the
  `W₂` term (stronger) and the interior inequality with equality pointwise, hence in expectation.
  `β₁, β₂ ≥ 0` is granted by (A4). Verdict: broader.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_linear_Lhat ed839d34f480cba198691262a157ba77 by=claude-auditor source=B:sec3:exceptional-set@d40d3ac44c0d76e9f42b83b67985027b361076b6fe0c5c255f8b2b46a67fe283 -->
* `APosteriori.PaperSpec.rem_nodewise_choices_model` (`B:sec3:exceptional-set`). For `T > 0`,
  `C, C'` agreeing at every time off a Lebesgue-null `S` (with the same `g`), both jointly Borel,
  `C` with the origin values of (A1) and (A2): `C` and `C'` have the same solutions in `𝒮`
  (`ContinuousSolution`, `SolutionSEnl` with an existential `γ`) from every initial datum. In the
  printed context `C` satisfies (A1)–(A4) and `C' = redefineOn C S` is jointly Borel for a
  measurable `S`, so the hypotheses are met and the printed "the continuous-time equations are
  unchanged" (lines 371–372) is an instance. The docstring's quotation "This modification leaves
  the continuous model unchanged" is not the printed sentence (docstring only). Verdict: broader.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_choices_model ed839d34f480cba1f6681d54d7726364 by=claude-auditor source=B:sec3:exceptional-set@d40d3ac44c0d76e9f42b83b67985027b361076b6fe0c5c255f8b2b46a67fe283 -->
* `APosteriori.gridDW` (`B:def:incr-adm`). `ΔW^j_i = W^j_{(i+1)τ} − W^j_{iτ}`. Verdict:
  faithful.
  <!-- def-review: APosteriori.gridDW 58e686f20f263f72b85bd6affb403ff9 by=claude-auditor source=B:def:incr-adm@dba842877d64923c392e8c7868ee5da5859325c525d22387c819ca31715c8968 -->
* `APosteriori.gridJump` (`B:def:incr-adm`). For `a ∈ L²(Ω, ℱ_{t_i}; L²(ν))`, the jump component
  `I_i(0, a)` of the cell step: on `1_s u` it is `1_s ∫_{(t_i,t_{i+1}]}∫ u dÑ`
  (`gridJump_indicator_ae_eq`), and by the isometry its continuous extension, the usual
  `∫ a ΔÑ_i`. Verdict: faithful with representation choices (scalar mark profiles; the integral as
  the `L²` extension from indicator integrands).
  <!-- def-review: APosteriori.gridJump 1c23eed8ed7d2cc3b8eff7a23f2f4913 by=claude-auditor source=B:def:incr-adm@dba842877d64923c392e8c7868ee5da5859325c525d22387c819ca31715c8968 -->
* `APosteriori.IsAdmissibleIncr` (`B:def:incr-adm`). A scalar `ΔM` in `L²`, `ℱ_{t_{i+1}}`-strongly
  measurable, with `E_i[ΔM] = 0`, `E_i[ΔM ΔW^j_i] = 0` for all `j` and `E_i[ΔM ∫ a ΔÑ_i] = 0` for
  every `a ∈ L²(Ω, ℱ_{t_i}; L²(ν))`. For `ΔM ∈ ℝᵐ` the printed matrix conditions are these
  entrywise (a vector `a` of compatible dimension reduces to its scalar coordinates). Verdict:
  faithful with representation choices (coordinatewise in `ℝᵐ`; scalar test integrands).
  <!-- def-review: APosteriori.IsAdmissibleIncr 58d7444b5c5e20bf0000000000000000 by=claude-auditor source=B:def:incr-adm@dba842877d64923c392e8c7868ee5da5859325c525d22387c819ca31715c8968 -->
* `APosteriori.IsAdmissible` (`B:def:incr-adm`). `M = (M_i)_{i≤N}` in `L²`, adapted, `M₀ = 0`
  a.s., every increment admissible: lines 386–387 coordinatewise. Verdict: faithful with
  representation choices (coordinatewise).
  <!-- def-review: APosteriori.IsAdmissible e658e66fff524a440000000000000000 by=claude-auditor source=B:def:incr-adm@dba842877d64923c392e8c7868ee5da5859325c525d22387c819ca31715c8968 -->
* `APosteriori.CoupledFBSDEJ.HVecCand` (`B:sec3:Spi`). `X_{a,i}`, `Y_{c,i}` in `L²`,
  `ℱ_{t_i}`-measurable for `i ≤ N`; `Z_{c,i} ∈ ℝᵈ ⊕₂ L²(ν)` in `L²`, `ℱ_{t_i}`-measurable for
  `i < N` (the row `c` of `Z` with the coordinate `c` of `U`); `M_c` in `L²`, adapted, `M₀ = 0`,
  centred increments orthogonal to every `I_i U`, which over `levyL2GridDriversEnl` is
  Definition 3.2 (`isAdmissible_iff`). Finite `max_i E|V_i|²` and `∑ τ E|Z_i|²` are each node
  being in `L²`. This is `𝒮_π` (lines 390–404). Verdict: faithful with representation choices
  (coordinates; `(Z, U)` as one integrand per backward coordinate; admissibility as orthogonality
  to every increment, equivalent by `isAdmissible_iff`).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand 02853f9d3b6e75680000000000000000 by=claude-auditor source=B:sec3:Spi@68459396f56ebf5c87b4f6a2fdb4cfbd094da6ba8cde0930add15525643620b3 -->
* `APosteriori.CoupledFBSDEJ.HVecCand.Dpi` (`B:sec3:Spi`). `max_{k≤N} ∑_a E δX²_{a,k} +
  max_{k≤N} ∑_c E δY²_{c,k} + ∑_i τ ∑_c E‖δZ_{c,i}‖² + ∑_c E δM²_{c,N}`, where
  `∑_c ‖δZ_{c,i}‖² = |δZ_i|²_F + ‖δU_i‖²_{L²(ν;ℝᵐ)}`: the norm (3.3) of a difference, and (1.2).
  Verdict: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Dpi 6bf4d69a3da6b15ac324193278c37387 by=claude-auditor source=B:sec3:Spi@68459396f56ebf5c87b4f6a2fdb4cfbd094da6ba8cde0930add15525643620b3 -->
* `APosteriori.PaperSpec.lem_kw` (`B:lem:kw`). On every grid `iτ` (any `τ > 0`), for `R ∈ L²`,
  `ℱ_{t_{i+1}}`-measurable, `E_i R = 0`, coordinatewise: existence of `Z, U, ΔM` with
  `IsKWDecomp` (`Z, U` in `L²` and `ℱ_{t_i}`-measurable, `ΔM` admissible, `R = Z·ΔW_i + ∫ U ΔÑ_i
  + ΔM` a.s.); uniqueness of all three a.s.; `Z_{c,j} = τ⁻¹ E_i[R_c ΔW^j_i]`; the weak formula
  `E_i[R_c ∫ a ΔÑ_i] = τ ∫ U_c a dν` for every test `a`; and any `L²`, `ℱ_{t_i}`-measurable `U'`
  with the weak formula equals `U_c` a.s. ("uniquely characterised"). The vector weak formula of
  line 435 is the sum of the scalar ones over `c`, and conversely by `a = a' e_c`. Uniqueness of
  `ΔM` is more than printed and true. Witness: `R = (ΔW_0)² − τ`, nonzero. Verdict: broader
  (any step size; `ΔM` unique too), with the coordinatewise representation.
  <!-- spec-review: APosteriori.PaperSpec.lem_kw ed839d34f480cba10a3075c1e5e98200 by=claude-auditor source=B:lem:kw@783a86c105317f22f89473c254f6630537e88b0b21e123ee7dcba1cf2be9bb99 -->
* `APosteriori.PaperSpec.sec3_orthogonal_witness` (`B:sec:scheme`). For every step `i` and
  Brownian coordinate `j`, `(ΔW^j_i)² − τ` is an admissible increment and not a.s. zero. The
  printed `((ΔW^{(1)}_i)² − τ)e₁ ∈ ℝᵐ` is admissible iff its first coordinate is (the others
  vanish) and nonzero iff it is; "for d ≥ 1" is the nonemptiness of `Fin d`. Verdict: broader
  (all `i`, `j`), the vector read through its nonzero coordinate.
  <!-- spec-review: APosteriori.PaperSpec.sec3_orthogonal_witness ed839d34f480cba13c2ca528ed44f170 by=claude-auditor source=B:sec:scheme@60898cf7121a745eb3af1e58495da9e703077d55a0f48775f7ed3b4e93aeff20 -->
* `APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme` (`B:eq:pfwd`, `B:eq:pbwd`).
  `X'_{a,i+1} = X'_{a,i} + τ(b'_{a,i} + χ_{a,i}) + I_i(s'_{a,i} + γ_{a,i})`,
  `Y'_{c,i+1} = Y'_{c,i} − τ(f'_{c,i} − φ_{c,i}) + I_i(Z'_{c,i}) + ΔM'_{c,i}`,
  `Y'_{c,N} = g'_c + ζ_c`, a.s.; with `γ_{a,i} = (γ_{a·}, η_a)` and the fields given by `Follows`
  this is (3.5)–(3.6) with the signs as printed (`+φτ`, `+ζ`). Verdict: faithful with
  representation choices (coordinatewise; `γ, η` as one integrand defect).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme 27273a8711f3bddb0000000000000000 by=claude-auditor source=B:eq:pfwd@733713084093e8135299949431d227894b277c3cf0e2da333ac8f41f6b942844 source=B:eq:pbwd@733713084093e8135299949431d227894b277c3cf0e2da333ac8f41f6b942844 -->
* `APosteriori.CoupledFBSDEJ.HVecPert` (`B:sec3:perturbation-norm`). Forward defects `χ_{a,i}`,
  `γ_{a,i} ∈ ℝᵈ ⊕₂ L²(ν)` and backward defects `φ_{c,i}`, square integrable and
  `ℱ_{t_i}`-measurable, and `ζ_c` square integrable and `ℱ_{t_N} = ℱ_T`-measurable: the source
  `s = (χ, γ, η, φ, ζ)` of lines 448–454. Verdict: faithful with representation choices
  (coordinates; `(γ, η)` paired).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert 02853f9d3b6e75680000000000000000 by=claude-auditor source=B:sec3:perturbation-norm@164fe1a47a5d053e866a196b206c17d2bb84b72e56e9f3acdb99e2d9eaf75ed1 -->
* `APosteriori.CoupledFBSDEJ.HVecPert.normSq` (`B:sec3:perturbation-norm`). `∑_i τ(∑_a E χ²_{a,i}
  + ∑_a E‖γ_{a,i}‖² + ∑_c E φ²_{c,i})`, with `∑_a ‖γ_{a,i}‖² = |γ_i|²_F + ‖η_i‖²`: 𝒫 of (3.7).
  Verdict: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.normSq dc32d8221309754395e6b68b800d9f68 by=claude-auditor source=B:sec3:perturbation-norm@164fe1a47a5d053e866a196b206c17d2bb84b72e56e9f3acdb99e2d9eaf75ed1 -->
* `APosteriori.CoupledFBSDEJ.HVecPert.pζ` (`B:sec3:perturbation-norm`). `∑_c E ζ²_c = E|ζ|²`, so
  `normSq + pζ` is `‖s‖²_src` of (3.8). Verdict: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.pζ dc32d82213097543637b279d7f4e2671 by=claude-auditor source=B:sec3:perturbation-norm@164fe1a47a5d053e866a196b206c17d2bb84b72e56e9f3acdb99e2d9eaf75ed1 -->
* `APosteriori.PaperSpec.prop_pert` (`B:prop:pert`). `∃ τ_stab, C_stab : ℝ⁷ → ℝ` of
  `(L, T, ‖G‖, c_G = s_min(G)⁻², α, β₁, β₂)`, quantified before the basis, dimensions and
  coefficients; under joint Borel measurability, (A1)–(A4) on the enlarged basis, `n, m ≥ 1`,
  `T > 0`: `τ_stab > 0`, and for every `N` with `T/N < τ_stab` at which `Convention31` holds,
  every exact solution (`IsScheme`, `Follows`, `X₀ = ξ₀`), every source and every `Θ'`
  (`IsPerturbedScheme`, `Follows`, any initial value): `Dπ(Θπ, Θ') ≤ C_stab(E|δX₀|² + E|ζ|² + 𝒫)`,
  the left side the norm (3.3) of `δ`, the right side (3.9) with (3.8) written out. The
  dependence list is the printed one (no rank case, no dimension). Checked: signs of the scheme,
  `ζ` at `ℱ_T`, `τ = T/N` in 𝒫. Convention 3.1 is imposed with the constants `L, β₁, β₂` of
  (A2), (A4): the printed constants depend only on these, so the node constants must be them;
  node constants `L', β'` reduce to this reading with `max(L, L')`, `min(β, β')`, which still
  satisfy (A2), (A4), and the paragraph after the convention does exactly this with `L̂`. Witness
  `sec4_hypotheses`: the Gaussian-initial linear benchmark meets (A1)–(A4) and `Convention31`
  with the same `L` for all large `N`, with an exact solution (also a perturbed one with zero
  data). Verdict: faithful with representation choices (node constants identified with the
  assumption constants; `n, m ≥ 1`; full rank as `rank G = min(m, n)`; coordinatewise data).
  <!-- spec-review: APosteriori.PaperSpec.prop_pert ed839d34f480cba19911d8cc7c18845f by=claude-auditor source=B:prop:pert@817742f982ed030e34b593c293dce8f46c1c7cf28fa0e7aa2bbd0821d9bd81df -->
* `APosteriori.PaperSpec.prop_pert_two` (`B:prop:pert`). As `prop_pert` for two tuples `Θ₁, Θ₂`
  solving the perturbed scheme with `pert₁, pert₂`, any initial values: `Dπ(Θ₁, Θ₂) ≤
  C_stab(E|δX₀|² + E|ζ²−ζ¹|² + 𝒫(pert₂ − pert₁))`, which is line 499 ("with s replaced by
  s¹ − s²"). Its constants are a separate existential; at `Θ₁ = Θπ`, `pert₁ = 0`
  (`Θπ` solves the perturbed scheme with zero data) it gives `prop_pert` with the same
  constants, so the shared-constants reading of "the same estimate" follows from this clause
  alone. Verdict: faithful with representation choices (as `prop_pert`; separate existential
  constants, the shared ones obtained by instantiation).
  <!-- spec-review: APosteriori.PaperSpec.prop_pert_two ed839d34f480cba17bd05c196dcf2f49 by=claude-auditor source=B:prop:pert@817742f982ed030e34b593c293dce8f46c1c7cf28fa0e7aa2bbd0821d9bd81df -->
* `APosteriori.PaperSpec.thm_wp` (`B:thm:wp`). Under joint Borel measurability, (A1)–(A4),
  `n, m ≥ 1`, `T > 0`: `∃ τ₀ > 0` (dependence unrestricted, as printed) such that for every `N`
  with `T/N < τ₀` at which `Convention31` holds there is an exact solution in `𝒮_π` with
  `X₀ = ξ₀`, and every exact solution with `X₀ = ξ₀` agrees with it a.s. in `X, Y, Z, U, M`.
  Lines 504–509. Verdict: faithful with representation choices (as `prop_pert`; uniqueness
  componentwise a.s., the coefficient fields being determined by `Follows`).
  <!-- spec-review: APosteriori.PaperSpec.thm_wp ed839d34f480cba124fd69790cad6514 by=claude-auditor source=B:thm:wp@3d73bb7b14fa260bc492fc13666774d59273f26f67dafcff5ae48b6aef7b8a6a -->
* `APosteriori.CoupledFBSDEJ.HVecCand.toTuple` (`B:sec3:candidate-evaluation`). The candidate
  as a vector tuple with zero coefficient fields; only its states enter `nodeState` and the
  evaluations, so the zero fields carry no meaning. Verdict: faithful with representation choices
  (an auxiliary carrier for the evaluation along the candidate).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.toTuple 525c8cb32cec566a3653a96cb3fb17e0 by=claude-auditor source=B:sec3:candidate-evaluation@9858636ee67c207256d8adeb1026d650d8d7676f404a77b9c2b1ba0d501cce6c -->
* `APosteriori.CoupledFBSDEJ.HVecTuple.nodeState` (`B:sec3:candidate-evaluation`).
  `Θ_i = (X_i, Y_i, Z_i, U_i) ∈ ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`, `(Z_i, U_i)` assembled from the
  backward integrands by `integrandCoordEquiv`; its law is `μ̂_i` (line 518). Verdict: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.nodeState 075d5169acd54249fffff1b9062fe3a7 by=claude-auditor source=B:sec3:candidate-evaluation@9858636ee67c207256d8adeb1026d650d8d7676f404a77b9c2b1ba0d501cce6c -->
* `APosteriori.CoupledFBSDEJ.HVecTuple.evalB` (`B:sec3:candidate-evaluation`).
  `b(t_i, Θ_i, Law Θ_i)_a`, `t_i = gridPt T N i`: `b̂_i` (lines 522–525). Verdict: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalB ef6fb23f8deb1e5a04f0e0554bdba48f by=claude-auditor source=B:sec3:candidate-evaluation@9858636ee67c207256d8adeb1026d650d8d7676f404a77b9c2b1ba0d501cce6c -->
* `APosteriori.CoupledFBSDEJ.HVecTuple.evalS` (`B:sec3:candidate-evaluation`). The row `a` of
  `σ(t_i, Θ_i, μ_i)` with the coordinate `a` of `h(t_i, Θ_i, μ_i)`: `σ̂_i`, `ĥ_i` (lines
  522–528). Verdict: faithful with representation choices (`(σ, h)` paired per coordinate).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalS faf457932757e4d6d21c05aaa963ad9d by=claude-auditor source=B:sec3:candidate-evaluation@9858636ee67c207256d8adeb1026d650d8d7676f404a77b9c2b1ba0d501cce6c -->
* `APosteriori.CoupledFBSDEJ.HVecTuple.evalF` (`B:sec3:candidate-evaluation`).
  `f(t_i, Θ_i, Law Θ_i)_c`: `f̂_i`. Verdict: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalF ebc4dc6ceb82f33ab6785977b1edff47 by=claude-auditor source=B:sec3:candidate-evaluation@9858636ee67c207256d8adeb1026d650d8d7676f404a77b9c2b1ba0d501cce6c -->
* `APosteriori.CoupledFBSDEJ.HVecCand.Epi` (`B:def:Epi`, `B:sec3:candidate-evaluation`).
  `∑_a E(X_{a,0} − ξ_{0,a})² + ∑_c E(Y_{c,N} − g(X_N, Law X_N)_c)² + max_{i<N} ∑_a E(C^X_{a,i})²
  + max_{i<N} ∑_c E(C^Y_{c,i})²`, with `C^X_i = X_{i+1} − X_0 − ∑_{j≤i}(τ b̂_j + I_j(σ̂_j, ĥ_j))`
  and `C^Y_i = Y_{i+1} − Y_0 + ∑_{j≤i}(τ f̂_j − I_j(Ẑ_j, Û_j)) − M_{i+1}` (`cum _ (i+1)` is the
  sum over `j ≤ i`), defined for every candidate with no scheme hypothesis: (3.10)–(3.12) and
  line 516. Junk values: the increment is `0` when the evaluated integrand is not in `L²`, and a
  non-integrable square has Bochner integral `0`; neither occurs under (A2) at the nodes, which
  every statement using `Epi` assumes. Verdict: faithful with representation choices (the junk
  conventions above, off the printed domain; sums over coordinates).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi a7f7ee61e5ea851a63d6b8aed4cc89c4 by=claude-auditor source=B:def:Epi@6adea092c083e7c668a7443974e9ebebdfa405c739bf7378c0e026920b4b6979 source=B:sec3:candidate-evaluation@9858636ee67c207256d8adeb1026d650d8d7676f404a77b9c2b1ba0d501cce6c -->
* `APosteriori.PaperSpec.def_Dpi_norm` (`B:sec3:Dpi-norm`). For all `Θ, Θ' ∈ 𝒮_π` on every grid,
  `Dπ(Θ, Θ')` equals the norm (3.3) of `Θ − Θ'` written out (maxima over `0…N`, `τ = T/N`, the
  integrand term split into `|δZ|²_F + ‖δU‖²`, the martingale term `E|δM_N|²`). The printed
  identity (lines 552–555) is the instance `Θ' = Θπ`; it is near-definitional, as printed.
  Witness with a nonzero martingale difference. Verdict: broader.
  <!-- spec-review: APosteriori.PaperSpec.def_Dpi_norm ed839d34f480cba16e21de0dffffb288 by=claude-auditor source=B:sec3:Dpi-norm@dc32047e6a6782e1e864288c554f02b861e8138fb9d917343a93bb2da390c421 -->
* `APosteriori.PaperSpec.thm_eff` (`B:thm:discrete`). `∃ C_eff : ℝ² → ℝ, ∃ K` with
  `C_eff(L, T) ≤ K(1 + T)²(1 + L)²` for `L, T ≥ 0`, quantified before everything; for every
  basis, dimensions, `N` with `T/N > 0` (any grid), coefficients jointly Borel with (A2) and its
  interior bound at the nodes `t_i, i < N`, every exact solution with `X₀ = ξ₀` and every
  `Θ̂ ∈ 𝒮_π`: `Eπ ≤ C_eff(L, T) Dπ`. Item (i) (lines 563–572) assumes (A2) only, so of Convention
  3.1 only its Lipschitz half applies; `≲` is read as a universal constant `K`. A `C_eff` that
  is a function of `(L, T)` is more than `≲` alone gives, and true by the proof. Verdict: broader.
  <!-- spec-review: APosteriori.PaperSpec.thm_eff ed839d34f480cba1dd8dba546b0e697b by=claude-auditor source=B:thm:discrete@0c1c67d3e68e39cbf456ee66324b0d8d64e5cb91cd2778a2de12254ad9bc3555 -->
* `APosteriori.PaperSpec.thm_rel` (`B:thm:discrete`). `∃ τ₀, C : ℝ⁷ → ℝ` of the seven printed
  parameters, quantified first; under joint Borel measurability, (A1)–(A4), `n, m ≥ 1`, `T > 0`:
  `τ₀ > 0` and for every `N` with `T/N < τ₀` and `Convention31`, every exact solution with
  `X₀ = ξ₀` and every `Θ̂ ∈ 𝒮_π`: `Dπ ≤ C Eπ` (lines 574–580). Verdict: faithful with
  representation choices (as `prop_pert`).
  <!-- spec-review: APosteriori.PaperSpec.thm_rel ed839d34f480cba1f48de884fc68d6c1 by=claude-auditor source=B:thm:discrete@0c1c67d3e68e39cbf456ee66324b0d8d64e5cb91cd2778a2de12254ad9bc3555 -->
* `APosteriori.PaperSpec.thm_discrete` (`B:thm:discrete`). `∃ C_eff(L, T)` with
  `0 < C_eff ≤ K(1 + T)²(1 + L)²`, `∃ τ₀, C` of the seven parameters; under the hypotheses of
  `thm_rel`: `C_eff⁻¹ Eπ ≤ Dπ ≤ C Eπ` (4.3). Its `C_eff` is a separate existential from that of
  `thm_eff`, constrained by the same bound and valid on the regime of (4.3); positivity is
  needed for `c := C_eff⁻¹`. Verdict: faithful with representation choices (as `thm_rel`;
  separate existential `C_eff` with the printed bound).
  <!-- spec-review: APosteriori.PaperSpec.thm_discrete ed839d34f480cba1f01a7d2028e5ff1c by=claude-auditor source=B:thm:discrete@0c1c67d3e68e39cbf456ee66324b0d8d64e5cb91cd2778a2de12254ad9bc3555 -->

## Not accepted

* `APosteriori.PaperSpec.rem_nodewise_redefined_hypotheses` (`B:sec3:exceptional-set`). It states
  that `redefineOn C S G β₁ β₂` satisfies joint Borel measurability, (A1), (A2) with `L̂` and (A4).
  No sentence of lines 356–372 (or elsewhere at `aef0a71f`) says this: the paragraph claims the
  properties of the linear maps (lines 369–371) and that the continuous-time equations are
  unchanged (lines 371–372). Its docstring quotes "The discrete constants and mesh restrictions
  then use L̂ in place of L", a sentence of 4fe69c21 that is not printed. (A2) with `L̂` is also
  weaker than what holds (the redefinition changes nothing off a null set, so (A2) holds with
  `L`); the clause serves the shared-constants representation, not a printed claim. It is a true
  bridge lemma; it should leave the entry (or be tied to a printed sentence).
