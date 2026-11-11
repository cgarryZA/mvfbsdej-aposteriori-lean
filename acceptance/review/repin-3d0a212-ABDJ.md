# Readings by the author of the statements restated at `3d0a2127` (clusters A, B, D, J)

Each entry reads the manuscript passage at `3d0a2127` (`manuscript/paper/`) and the proposition or
definition side by side. These are readings by the session that wrote the statements
(`by=claude-author`), not independent reviews.

The markers of the earlier readings of `prop_pert`, `thm_rel`, `thm_discrete` and `def_Dpi_norm`
at their earlier hashes, and those of `SolutionS` and `SolutionS.mk`, are retired in place
(`retired spec-review`, `retired def-review`). The hash of the structure `SolutionS` covers its
type only, so it did not change when its fields did; its earlier readings, of the class
`sup_{t≤T} E|V_t|² < ∞`, no longer read the definition, and are retired with those of the
constructor, whose hash changed.

## Proposition 3.4, rank-free constants: `APosteriori.PaperSpec.prop_pert`

Manuscript (`body.tex:493–506`): "Under (A1)–(A4) and Convention 3.1, let `Θπ` be the exact
discrete solution and `Θ'` the perturbed discrete solution of (3.4)–(3.5). There are `τ_stab > 0`
and `C_stab < ∞`, depending only on `L, T, ‖G‖, c_G, α, β₁, β₂`, such that for all `τ < τ_stab`"
the estimate (3.7) holds; `body.tex:116–117` (§1.2, item (A)): "We also establish discrete
perturbation stability".

Proposition: there are functions `τs, Cs : ℝ⁷ → ℝ` such that, on the enlarged basis, for
`n, m ≥ 1`, `T > 0`, coefficients `C` with the joint Borel measurability of §2.2, (A1) with
`ξ₀` (`Assumption22`), (A2) with `L`, (A3) as `G.rank = min m n` and (A4) with `G, α, β₁, β₂`:
`0 < τs(L, T, ‖G‖, c_G, α, β₁, β₂)` and, on every grid of `N ≥ 1` steps with Convention 3.1 and
`0 < T/N < τs(…)`, for every exact discrete solution `Θπ` with initial value `ξ₀`, all perturbation
data and every tuple `Θ'` solving the perturbed scheme (3.4)–(3.5) with the coefficients along
itself, `Dπ(Θπ, Θ') ≤ Cs(…) (E|δX₀|² + E|ζ|² + 𝒫)`.

Correspondence:

* "depending only on `L, T, ‖G‖, c_G, α, β₁, β₂`": `τs` and `Cs` are functions of these seven reals
  alone, quantified before the basis, the dimensions and the model, with `‖G‖ = ‖GX G‖` (operator
  norm) and `c_G = (sMin G ^ 2)⁻¹`. The rank case is no argument (the phrase "and the rank case" of
  `4fe69c21` is gone). `τ_stab > 0` is asserted at the data of every model meeting the hypotheses;
  `C_stab < ∞` is its being real.
* The left-hand side of (3.7) is `HVecCand.Dpi` of the two candidates; `𝒫` is (3.6), with
  `(γᵢ, ηᵢ)` of each forward coordinate one element of `ℝᵈ ⊕₂ L²(ν)` (`(pert.fwd a).γ i`).
* "the exact discrete solution": every tuple solving (3.1)–(3.2) with initial value `ξ₀`.
  "`Θ'` the perturbed discrete solution": every `Θ' ∈ 𝒮_π` solving (3.4)–(3.5); no initial value
  is imposed on `Θ'`, and `E|δX₀|²` measures it.
* Hypotheses not printed in the proposition but in the setting: `n, m ≥ 1` (the state spaces
  `ℝⁿ`, `ℝᵐ` of §2.1), `T > 0` (the horizon), the joint Borel measurability (§2.2, "The
  coefficients are deterministic and jointly Borel measurable"). These are readings of the
  printed setting, not extra assumptions. `d` is arbitrary (`d ≥ 1` of §2.1 is an instance).
* §1.2 names the proposition only; the clause is the same.

Witness: `APosteriori.Acceptance.sec4_hypotheses` (the linear benchmark at the reported
parameters, with `Θ' = Θπ` and zero perturbation data, as recorded at the earlier readings).

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.prop_pert ed839d34f480cba19911d8cc7c18845f by=claude-author source=B:prop:pert@f99e82cc6f3d07634c1fbff46ec52a92bba38d5df26c551e9c303836052544fb source=B:intro:contributions@ecb911af479d52468d4901e8c09ef9419e248a8e56aea5745d69e51fb2dfaa04 -->

## Proposition 3.4, two perturbed solutions: `APosteriori.PaperSpec.prop_pert_two`

Manuscript (`body.tex:507–510`): "The same estimate holds for two perturbed solutions of
(3.4)–(3.5), with `δ` denoting their difference, `ζ` replaced by the difference of their terminal
perturbations, and `𝒫` by the squared norm of the difference of their interior perturbations."

Proposition: the quantifier order and hypotheses of `prop_pert` (functions `τs, Cs` of the seven
parameters first, then the basis, the model with (A1)–(A4), `τs > 0` at its data, every grid with
Convention 3.1 below `τs`), and for all perturbation data `pert₁, pert₂` and all tuples `Θ₁, Θ₂`
solving (3.4)–(3.5) with `pert₁`, `pert₂`, each with the coefficients along itself:
`Dπ(Θ₁, Θ₂) ≤ Cs (E|X¹₀ − X²₀|² + E|ζ² − ζ¹|² + 𝒫(pert₂ − pert₁))`, with
`𝒫(pert₂ − pert₁) = ∑ᵢ τ E[|χ²ᵢ − χ¹ᵢ|² + |γ²ᵢ − γ¹ᵢ|²_F + ‖η²ᵢ − η¹ᵢ‖² + |φ²ᵢ − φ¹ᵢ|²]`.

Correspondence:

* "`δ` denoting their difference": `Dπ(Θ₁, Θ₂)` and `E|X¹₀ − X²₀|²`. "`ζ` replaced by the difference
  of their terminal perturbations": `E|ζ² − ζ¹|²`. "`𝒫` by the squared norm of the difference of
  their interior perturbations": (3.6) of `pert₂ − pert₁`, written out coordinatewise.
* "The same estimate": (3.7) with constants of the same kind, functions of the seven parameters
  only. The clause asserts its own constants. They also serve the first clause: an exact solution
  solves (3.4)–(3.5) with zero data (`IsScheme.isPerturbedScheme_zero`), so `prop_pert_two` at
  `Θ₁ = Θπ`, `pert₁ = 0` is `prop_pert` with the same functions; one pair of constants serves both,
  the stronger reading of "the same".
* Neither tuple is required to start at `ξ₀`: (3.4)–(3.5) carry no initial condition, and the
  datum `ξ₀` enters only through (A1). (`TwoSourceStability`, the form in which Lemma A.1 uses the
  proposition, also asks that the first tuple start at `ξ₀`; that form is narrower and is not this
  clause.)
* The setting hypotheses are those of `prop_pert`, read the same way.

Witness: `APosteriori.Acceptance.sec4_hypotheses`, with `Θ₁ = Θ₂ = Θπ` and zero data.

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.prop_pert_two ed839d34f480cba17bd05c196dcf2f49 by=claude-author source=B:prop:pert@f99e82cc6f3d07634c1fbff46ec52a92bba38d5df26c551e9c303836052544fb -->

## Theorem 4.1(ii), rank-free constants: `APosteriori.PaperSpec.thm_rel`

Manuscript (`body.tex:570–591`): "Let `Θ̂ ∈ 𝒮_π` be arbitrary. Use the coefficient representatives
fixed in Convention 3.1. … (ii) Reliability. Let (A1)–(A4) hold. There are `τ₀ > 0` and `C < ∞`,
depending only on `L, T, ‖G‖, c_G, α, β₁, β₂`, such that, for every `0 < τ < τ₀`, `Dπ ≤ C Eπ`";
`body.tex:114–116`: "reliability additionally requires integrability at the origin,
`G`-monotonicity and a sufficiently fine grid".

Proposition: functions `τ₀, C : ℝ⁷ → ℝ` first; then, under the setting and hypotheses read as for
`prop_pert`, `τ₀ > 0` at the data, and on every grid with Convention 3.1 and `0 < T/N < τ₀`, for
every exact discrete solution `Θπ` with initial value `ξ₀` and every `Θ ∈ 𝒮_π`,
`Dπ(Θ, Θπ) ≤ C Eπ(Θ)`.

Correspondence: the seven-parameter dependence as for `prop_pert` (no rank case); "Use the
coefficient representatives fixed in Convention 3.1" is the hypothesis `Convention31` on the grid;
`Θ̂ ∈ 𝒮_π` arbitrary is `∀ Θ : HVecCand`; `Dπ` is measured against every exact solution with
initial value `ξ₀`. §1.2 lists (A1), (A4) with the coupling matrix of (A3) and the fine grid; the
clause has these and (A2), which §1.2 states for efficiency.

Witness: `APosteriori.Acceptance.sec4_hypotheses`. Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.thm_rel ed839d34f480cba1f48de884fc68d6c1 by=claude-author source=B:thm:discrete@0c1c67d3e68e39cbf456ee66324b0d8d64e5cb91cd2778a2de12254ad9bc3555 source=B:intro:contributions@ecb911af479d52468d4901e8c09ef9419e248a8e56aea5745d69e51fb2dfaa04 -->

## Theorem 4.1, (4.3), rank-free constants: `APosteriori.PaperSpec.thm_discrete`

Manuscript (`body.tex:594–598`): "Consequently, for every `0 < τ < τ₀`,
`c Eπ ≤ Dπ ≤ C Eπ`, `c := C_eff⁻¹`", with `C_eff ≲ (1 + T)²(1 + L)²` of (i). Passages that cite
it: the abstract (`aposteriori_master.tex:23–26`, "any square-integrable adapted grid
approximation with an admissible orthogonal-martingale component. Under a monotonicity condition
and on sufficiently fine grids, `c Eπ ≤ Dπ ≤ C Eπ`"); §1 (`body.tex:4–6`, "We use the boundary
and cumulative residuals of a computed approximation to bound its error from above and below");
§1.2 (`body.tex:112–113`, "Theorem 4.1 gives the two-sided discrete estimate for systems with
full-tuple law dependence and an `L²(ν)`-valued jump integrand"); and (1.4) (`body.tex:53–58`),
where the clause is the correction of the printed reading (see `thm_discrete_printed` below).

Proposition: `C_eff : ℝ² → ℝ` and `K` with `0 < C_eff(L, T) ≤ K (1 + T)²(1 + L)²` for
`L, T ≥ 0`, and `τ₀, C : ℝ⁷ → ℝ`, before the model; then under the hypotheses of `thm_rel`, for
every grid below `τ₀` with Convention 3.1, every exact solution `Θπ` with initial value `ξ₀` and
every `Θ ∈ 𝒮_π`, `C_eff(L, T)⁻¹ Eπ ≤ Dπ ∧ Dπ ≤ C Eπ`.

Correspondence: `c = C_eff⁻¹` with `C_eff > 0`, which the definition of `c` presupposes; the
reliability constants as in `thm_rel`, rank-free. The abstract's approximation "with an admissible
orthogonal-martingale component" is an element of `𝒮_π`; "a monotonicity condition" names (A4),
the clause also carrying (A1)–(A3) and Convention 3.1, which the abstract leaves to the theorem.
"A computed approximation" in §1 is read with the qualifier of the theorem. The full-tuple law
dependence and the `L²(ν)`-valued integrand are the setting (`Coeffs` with laws on the tuple space).
As the correction of (1.4), the clause is the statement for the candidates of `𝒮_π` that
Theorem 4.1 fixes, under its hypotheses.

Witness: `APosteriori.Acceptance.sec4_hypotheses`. Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.thm_discrete ed839d34f480cba1f01a7d2028e5ff1c by=claude-author source=B:thm:discrete@0c1c67d3e68e39cbf456ee66324b0d8d64e5cb91cd2778a2de12254ad9bc3555 source=B:abstract@22b5c10b94863733252da790fb16c0e551657da997b5c05a8bfcb5d338ed43a4 source=B:intro:opening@c4751874548309ef3662953aa762c52f2375f9de6ebcf16d3bcea8641afe4e14 source=B:intro:equiv@6a8c2f7b173a1a8a92f442f60df9c89c842da318a9571353bd67caf9ded766e8 source=B:intro:contributions@ecb911af479d52468d4901e8c09ef9419e248a8e56aea5745d69e51fb2dfaa04 source=B:eq:intro-equiv@6a8c2f7b173a1a8a92f442f60df9c89c842da318a9571353bd67caf9ded766e8 -->

## (1.4) as printed: `APosteriori.PaperSpec.thm_discrete_printed`

Manuscript (`body.tex:35–36`): "`Θ̂` is a square-integrable adapted approximation on the same
grid"; (`body.tex:53–58`): "Under the assumptions of Section 2, Theorem 4.1 gives
`c Eπ ≤ Dπ ≤ C Eπ` (1.4) on sufficiently fine grids", with `Dπ` of (1.2) and `Eπ` of (1.3).

Proposition (the weakest form of the printed reading): for every basis with `Ω` in `Type`,
`n, m ≥ 1`, `T > 0` and coefficients with the joint Borel measurability and (A1)–(A4), there is
`τ₀ > 0` such that on every grid of `N` steps with Convention 3.1 and `0 < T/N < τ₀`, for every
exact discrete solution `Θπ` with initial value `ξ₀` there are `c > 0` and `C'` with
`c Eπ ≤ Dπ ≤ C' Eπ` for every tuple formed by the states and integrands of a candidate `Θ` and a
square-integrable adapted process `M̂` (`epiWith`, `dpiWith`).

Correspondence:

* "a square-integrable adapted approximation": `X̂, Ŷ, Ẑ, Û` square integrable and adapted (those
  of a candidate of `𝒮_π`, which carries exactly these conditions on them) and any
  square-integrable adapted `M̂`: `M̂ᵢ ∈ L²`, `ℱ_{tᵢ}`-measurable, with no admissibility and no
  condition `M̂₀ = 0`. The sentence prints no qualifier on `M̂` (the abstract keeps "with an
  admissible orthogonal-martingale component"; §1 at `8d96ee2b` had it too; it is gone here).
* "Under the assumptions of Section 2" is (A1)–(A4). The proposition also assumes Convention 3.1
  and restricts `Ω` to `Type`; both weaken it, so its refutation refutes the reading without them.
* "on sufficiently fine grids" with constants `c, C`: the weakest reading, `c > 0` and `C'` chosen
  after the grid and the exact solution; again a refutation of it refutes every stronger reading
  (constants uniform in the grid, depending on the seven parameters).
* `epiWith` is (1.3) with `M̂` in the cumulative backward residual (3.9); `dpiWith` is (1.2) with
  `E|M̂_N − Mπ_N|²`.
* Reading: Theorem 4.1 is stated for `Θ̂ ∈ 𝒮_π`, whose martingale is admissible, while §1 defines
  `Θ̂` as any square-integrable adapted approximation; read literally, (1.4) extends Theorem 4.1 to
  that class. The other reading, "Theorem 4.1 gives" meaning "for the approximations and under the
  hypotheses of Theorem 4.1", makes (1.4) `thm_discrete` itself; it is not the printed sentence,
  which defines `Θ̂` two paragraphs earlier without the admissibility of `M̂`.

Refutation `APosteriori.Acceptance.not_thm_discrete_printed`: at the benchmark instance of
`sec4_hypotheses`, on a grid of `N ≥ N₀ + 2 + ⌈τ₀⁻¹⌉` steps, the exact solution with its martingale
moved by `1` at the node `1` only (`M̂ = Mπ + 1_{i=1}`, square integrable and adapted) has
`Dπ = 0` ((1.2) reads `M̂` at `N ≥ 2` only) and `Eπ ≥ 1` (`Cʸ₀ = −1` almost surely), so
`c Eπ ≤ Dπ` fails for every `c > 0`. I checked the construction against `resYWith_eq` and
`exists_dpiWith_eq_zero_le_epiWith`. The correction is `thm_discrete` (clause `corrects`).

Verdict: faithful (weakest form of the printed reading); refuted.

<!-- spec-review: APosteriori.PaperSpec.thm_discrete_printed ed839d34f480cba1546a0c4e65ce1a6a by=claude-author source=B:intro:equiv@6a8c2f7b173a1a8a92f442f60df9c89c842da318a9571353bd67caf9ded766e8 source=B:eq:intro-equiv@6a8c2f7b173a1a8a92f442f60df9c89c842da318a9571353bd67caf9ded766e8 -->

Definitions of the closure:

* `APosteriori.PaperSpec.resYWith Θ M̂ C T i c`: `Y_{c,i+1} − Y_{c,0} + ∑_{j ≤ i}(τ f_c(t_j, Θ_j,
  Law Θ_j) − I_j(Z_{c,j}, U_{c,j})) − M̂_{c,i+1}`, the coordinate `c` of (3.9) with `M̂`. Faithful.
* `APosteriori.PaperSpec.epiWith`: `∑_a E(X_{a,0} − ξ_{0,a})² + ∑_c E(Y_{c,N} − g_c)² +
  maxᵢ ∑_a E(Cˣ_{a,i})² + maxᵢ ∑_c E(resYWith)²`, (1.3) with `M̂`; `Cˣ` is that of the candidate,
  which does not involve `M̂`. Faithful.
* `APosteriori.PaperSpec.dpiWith`: `HVecCand.Dpi` with `M̂_N` in place of the candidate's `M_N`,
  (1.2) with `M̂`. Faithful.

<!-- def-review: APosteriori.PaperSpec.resYWith 39f004d5b51c024b8baf08b1c744b73f by=claude-author -->
<!-- def-review: APosteriori.PaperSpec.epiWith 223c52295158a7ae77745bf0001295f5 by=claude-author -->
<!-- def-review: APosteriori.PaperSpec.dpiWith e88c16931f5b42da3fd78c719e76d14b by=claude-author -->

## §3.2, `Dπ` in the norm (3.3): `APosteriori.PaperSpec.def_Dpi_norm`

Manuscript (`body.tex:420–423`, (3.3)): `‖Θ‖²_{𝒮_π} := max_i E|X_i|² + max_i E|Y_i|² +
∑_{i<N} τ (E|Z_i|²_F + E‖U_i‖²_{L²(ν)}) + E|M_N|²`; (`body.tex:563–566`): "Equivalently, the
discrete error (1.2) is `Dπ = ‖Θ̂ − Θπ‖²_{𝒮_π}`."

Proposition: for every grid and all `Θ, Θ' ∈ 𝒮_π`, `Θ.Dpi Θ'` equals `max_k ∑_a E(δX_{a,k})² +
max_k ∑_c E(δY_{c,k})² + ∑ᵢ (T/N)(∑_c E|δZ_{c·,i}|² + ∑_c E‖δU_{c,i}‖²_{L²(ν)}) +
∑_c E(δM_{c,N})²`, the right-hand side being (3.3) at `Θ − Θ'` written out by channel.

Correspondence: the martingale term of (3.3) is now `E|M_N|²` (at `4fe69c21` the maximum over the
nodes); the `Z`, `U` term splits the `ℝᵈ ⊕₂ L²(ν)` integrand into its components. The proposition
holds for every second argument; the printed claim is the instance `Θ' = Θπ`.

Witness: `APosteriori.Acceptance.def_Dpi_norm_hypotheses`. Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.def_Dpi_norm ed839d34f480cba16e21de0dffffb288 by=claude-author source=B:sec3:Dpi-norm@e84c0b3e57f96bab8cd62f5a6c5383fdd27c8d4b7cacde25927c4ddffc8efcf9 -->

## §5, the time-regular representatives on `[0, T]`: `APosteriori.PaperSpec.sec5_time_regular_reps`

Manuscript (`body.tex:828–830`): "Under (A5), we use these time-regular representatives in
Convention 3.1. Since the Lipschitz and monotonicity inequalities hold `dt`-a.e., their validity
at every `t ∈ [0, T]` follows by continuity in `t`."

Proposition: on the enlarged basis, for `n, m, d ≥ 1`, `T > 0`, coefficients with the joint Borel
measurability, (A1)–(A4) with `L, G, α, β₁, β₂` and (A5) (`CoeffTimeRegular T C`): the interior
conditions of (A2) and (A4) hold with `L, G, β₁, β₂` at every `t ∈ [0, T]`
(`LipInteriorAt`, `Mono27At`), and Convention 3.1 holds on every grid with the same constants.

Correspondence:

* "their validity at every `t ∈ [0, T]`": the interior inequalities at every time of the closed
  interval, the horizon included (the reading of `4fe69c21`, `rem_nodewise_regular`, stopped at
  `t < T`).
* "we use these time-regular representatives in Convention 3.1": the coefficients of (A5) satisfy
  Convention 3.1 on every grid, with the constants of (A2) and (A4).
* `d ≥ 1` is the standing "`d`-dimensional Brownian motion `W`, `d ≥ 1`" of §2.1, a reading of the
  printed setting. The proof uses it at `t = T`: the joint law of two `ℱ_T`-measurable inputs is
  realised by `ℱ_s`-measurable inputs at `s < T` through a uniform variable built from `W`.
* `t = 0`: an `ℱ₀`-measurable input is `ℱ_s`-measurable for every `s > 0`, so the inequalities at
  times `s ↓ 0` where they hold pass to `0` by (A5); that `𝒟₀` may hold only deterministic inputs
  when `ℱ₀` is trivial changes nothing. Both endpoints are proved.
* (A1) and (A3) are not used; they are the standing assumptions under which (A5) is imposed.

Witness: `APosteriori.Acceptance.sec5_time_regular_reps_hypotheses` (the time-independent linear
benchmark of `sec4_hypotheses`, with `d = 1`). Verdict: faithful.

<!-- retired spec-review: APosteriori.PaperSpec.sec5_time_regular_reps ed839d34f480cba136e0393c5c75c110 by=claude-author source=B:sec5:time-regular-reps@9e814ba6276e748c1b2a1ee721d7b6bc87bcbe078ae05f6b0f9a36a1079616a4 -->

## The singular values of the vector rank cases: `APosteriori.PaperSpec.macros_settings_smin`

Manuscript (`results-macros.tex:15–31`): `G = (1, 0.5)` with `s_min = 1.118`, `s_min² = 1.25`,
`c_G = 0.8`; `G = [[1, 0.3], [0.2, 1]]` with `s_min = 0.75125`, `s_min² = 0.56438`,
`c_G = 1.7719`; `G = (1, 0.5)ᵀ` with `1.118`, `1.25`, `0.8`. The table of §6.1.1
(`body.tex:1006–1016`) prints `√1.25` and `0.8` for `(n, m) = (2, 1)` and `(1, 2)`, and `0.75125`
and `1.7719` for `(2, 2)`, with `c_G = s_min(G)⁻²`.

Proposition: with `Gwide = !![1, 0.5]`, `Gsquare = !![1, 0.3; 0.2, 1]`, `Gtall = !![1; 0.5]`:
for `Gwide` and `Gtall`, `sMin² = 1.25`, `sMin = √1.25`, `|sMin − 1.118| ≤ 0.0005` and
`(sMin²)⁻¹ = 0.8`; for `Gsquare`, `sMin² = (2.13 − √1.0025)/2`, `|sMin − 0.75125| ≤ 0.000005`,
`|sMin² − 0.56438| ≤ 0.000005` and `|(sMin²)⁻¹ − 1.7719| ≤ 0.00005`.

Correspondence: the matrices are those of the macros (`mltn` is `(n, m) = (2, 1)`, `G ∈ ℝ^{1×2}`;
`mgtn` is `(1, 2)`, `G ∈ ℝ^{2×1}`); `sMin` is the smallest singular value of (A3); a value printed
with `k` decimals is read as rounded, within half a unit of its last digit of the exact value; the
values printed as exact (`1.25`, `0.8`, `√1.25`) are equalities. The exact values: `s_min² =
1.25` (the Gram matrix is `(1.25)`), and for `(2, 2)` the least eigenvalue of
`GᵀG = [[1.04, 0.5], [0.5, 1.09]]`, `(2.13 − √1.0025)/2 ≈ 0.5643754`, so `s_min = √1.0025 − 1/4 ≈
0.7512492` and `c_G ≈ 1.771870`. No hypothesis.

Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.macros_settings_smin ed839d34f480cba14f004c1863993bdf by=claude-author source=B:macros:settings@52796299b37d92ab7b389e90b3ed9accf0bde017469ddf81b17762e2bad5bf04 -->

## The solution class `𝒮` at `E sup`: `APosteriori.SolutionS` and its users

Manuscript (`body.tex:182–196`): `S²(ℝʲ) := {V càdlàg adapted : E sup_{t≤T} |V_t|² < ∞}`,
`H²_W`, `H²_N` the predictable integrands of finite energy, `𝒮 := S²(ℝⁿ) × S²(ℝᵐ) × H²_W × H²_N`,
"A solution of (1.1) is an element `Θ ∈ 𝒮` satisfying the equations." At `4fe69c21` the class was
`sup_{t≤T} E|V_t|² < ∞`.

* `APosteriori.SolutionS D ℱ hℱW hℱN T C ξ₀ X Y Z U γ`: `PaperWeakSolution` (`X, Y` adapted on
  `[0, T]`, every path right-continuous on `[0, T)`, almost every path with left limits on
  `(0, T]`; `Z, U` predictable, vanishing off `[0, T]`, of finite energy; the drift, diffusion,
  driver and jump processes along `Θ` meet the conditions for the integrals of (1.1); `γ`
  represents `h` at the predictable tuple; both identities of (1.1) at every `t ∈ [0, T]` on one set
  of full measure) with `X_sup : E sup_{t ∈ [0, T]} |X_t|² < ∞` and `Y_sup` likewise (`esq`, the
  squared Euclidean norm in `[0, ∞]`, under the lower integral). This is the printed `E sup` class;
  the finite energy of `X, Y` inside `PaperWeakSolution` follows from it. "càdlàg" is read as in the
  companion paper (right-continuous paths on `[0, T)`, almost surely left limits). It is the class
  `PaperSolution` of the companion library (`solutionS_iff_paperSolution`). Representation choices:
  those of `PaperWeakSolution`, as recorded at the earlier readings. Faithful with representation
  choices.
* `APosteriori.SolutionS.mk`: the constructor, with the fields above.
* `APosteriori.SolutionSEnl`: `SolutionS` over `enlJoint 𝒢₀ D h𝒢₀`, the usual augmentation of the
  filtration of `W`, `N` and an independent `𝒢₀` of §2.1; its value is unchanged, its meaning moves
  with `SolutionS`. Faithful.
* `APosteriori.PaperSpec.ContinuousSolution`: `∃ γ, SolutionSEnl … (fun i ω => ξ₀ ω i) X Y Z U γ`,
  a solution of (1.1) in `𝒮` with initial datum `ξ₀`, the jump representative existential. Faithful.

<!-- def-review: APosteriori.SolutionS 327523dba68d2a760000000000000000 by=claude-author source=B:sec2:solution-class@d93c92e505f4ad4c49089d3d4ac7bff9b8bd6e70866d93b76242df5c8952cec3 -->
<!-- def-review: APosteriori.SolutionS.mk ab0e744caaae92910000000000000000 by=claude-author -->
<!-- def-review: APosteriori.SolutionSEnl fee486406b67239e72ff65534864243f by=claude-author source=B:sec2:solution-class@d93c92e505f4ad4c49089d3d4ac7bff9b8bd6e70866d93b76242df5c8952cec3 -->
<!-- def-review: APosteriori.PaperSpec.ContinuousSolution 3220c6ff72b9eb824e24c66c984ccbe2 by=claude-author source=B:sec2:solution-class@d93c92e505f4ad4c49089d3d4ac7bff9b8bd6e70866d93b76242df5c8952cec3 -->

## §5 preamble in the class `𝒮` at `E sup`: `APosteriori.PaperSpec.sec6_continuous_wellposed`

Manuscript (`body.tex:762–764`): "Under (A1)–(A4), the continuous system (1.1) admits a unique
solution `Θ ∈ 𝒮` [CWPpaper, Theorems 3.3 and 3.5]."

Proposition (its value unchanged; its class `ContinuousSolution` now the printed `E sup` class):
on the enlarged basis, for `n, m, d ≥ 1`, `T > 0` and coefficients with the joint Borel
measurability and (A1)–(A4), some `(X, Y, Z, U)` is a `ContinuousSolution`, and any two have `X`,
`Y` indistinguishable on `[0, T]` and `Z`, `U` with differences of zero energy.

Correspondence: "admits a unique solution `Θ ∈ 𝒮`": existence in `𝒮` and uniqueness as elements of
`𝒮` (indistinguishable states, integrands equal `dt ⊗ dP`-a.e.). Existence is now in the printed
class, no longer in the larger one of `4fe69c21`. `d ≥ 1` is §2.1. Witness
`APosteriori.Acceptance.sec4_hypotheses`. Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec6_continuous_wellposed ed839d34f480cba13c2db498323fe325 by=claude-author source=B:sec:contres@bf1f2be6f37ca0ecdecaccfba49f7f854b24e2fcf5fda12c493af9e438a07348 -->

## §6.2.4 in `𝒮` at `E sup`: `APosteriori.PaperSpec.sec8_inventory_continuous_wellposed`

Manuscript (`body.tex:1584–1586`): "The exact continuous-time solution is affine, …", which
presupposes that the optimality system (lines 1573–1580) has exactly one solution in `𝒮`;
lines 1617–1620 defer (A1)–(A4) to Appendix D.2.

Proposition (value unchanged; class now `E sup`): for `d, n ≥ 1`, `T > 0`, `R > 0`,
`Q, Q̄, Q_T, Q̄_T > 0` and every `ξ₀ ∈ L²(Ω, 𝒢₀; ℝⁿ)`, the inventory coefficients have a
`ContinuousSolution`, and any two agree (`X`, `Y` indistinguishable, `Z`, `U` of zero energy
difference). The dimensions and `ν` are general, the printed scalar single-mark model an instance;
the signs of the cost parameters are those of the reported data (lines 1606–1616), as read
earlier. Existence is now in the printed class. Witness
`APosteriori.Acceptance.sec8_inventory_continuous_wellposed_hypotheses`. Verdict: faithful.

<!-- spec-review: APosteriori.PaperSpec.sec8_inventory_continuous_wellposed ed839d34f480cba131a8f372c6d0f174 by=claude-author source=B:ssec:lqinv@50906578c6a3ace069ef01b038a87415cc1df5675818bce2154074f14b023fca -->
