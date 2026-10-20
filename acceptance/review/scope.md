# The scope decisions of paper B, reviewed

Reviewer: `claude-auditor`, a model of the same family as the author of the recorded
decisions. Manuscript: revision `ef0fbc02` (`aposteriori_master.tex`, `body.tex`,
`appendices.tex`). The blind decisions, taken from the manuscript before the recorded scopes,
`claims.json` or any Lean file were opened, are in `acceptance/scope-review/pass1.json`, and
the comparison is in `acceptance/scope-review/pass2.json`.

## Account

The frozen inventory has 132 claims. The recorded scopes are 69 `formal` (191 clauses),
29 `proof-step`, 16 `part-of`, 15 `definition` and one each of `expository`, `literature`
and `empirical`. The blind scope matched the recorded one on 102 claims; a `part-of` matched
only when the host matched too. Of the 30 that differed:

* **recorded right: 7**. Each is a definition, convention, assumption or caption whose text
  also asserts something: the bounds after "Then" in Assumption 2.4, the benchmark sentence of
  Convention 3.1, the driver identities of Definition 3.3, the norm identity of Definition 3.10,
  the benchmark sentence of Assumption C.1, the measurability sentence of §2.4, and the
  `D_U` identity of the Figure 9 caption. The blind pass noted each assertion but did not make
  it a target. The recorded `formal` scope makes it one.
* **blind right: 0.**
* **either defensible: 23.** In 14 of them both decisions give the same coverage. The passage
  restates or instantiates claims proved elsewhere (the abstract, the introduction and the
  Discussion among them), or it is a quantifier convention or a printed proof with extra
  facts, and the record carries the relevant propositions as clauses, or as a host's clauses.
  Six are displays inside a definition, recorded `part-of` that definition rather than
  `definition`. Three are cited results of the companion paper restated over this paper's
  class and basis: B:sec2:reps, B:sec:contres and B:sec2:rsz-reduction. The policy reads a
  statement about cited work as `literature` and keeps the results of the companion paper
  in `PaperSpec/A`, so restating them in `PaperSpec/B` is the conservative choice, not a
  required one.

Every `part-of` host covers its claim. The dimension independence of Remark 4.4 is in the
quantifier order of `thm_discrete`. B:propC2:no-quadratic is covered by the two extra clauses
of B:prop:lawbridge.

Six assertions of formal claims are covered by no clause of their claim:

1. **B:ass:offdiag**: "Every benchmark coefficient is globally Lipschitz in its measure
   argument and therefore satisfies this bound." The nonlinear-mean benchmark of §8.2.2, the
   one benchmark with nonlinear measure dependence, is not among the four clauses. Its
   Assumption C.1 is a conjunct of `sec8_nonlinmean_admiss`, which is attached to other
   claims, so adding that clause closes the gap.
2. **B:ssec:infmark**: "Discarding the sub-η marks instead would mis-score mark-shape errors,
   charging them at the truncated Gram ΛI − Σ(η) only, so that scoring the full-measure Dπ
   against its Eπ inflates the off-profile ratio over matched scoring by exactly
   Λ/(Λ − Σ(η)₂₂) = 1 + O(η)." `sec8_infmark_offprofile` proves the Gram ratio of the energy
   terms and an identity in which a free real `Epi` is held fixed. In the passage, `Dπ` is
   fixed and the estimator changes. No clause states that the estimator built from truncated
   increments charges the error at the truncated Gram. That step needs the exact-effectivity
   identity for the truncated driver (`rem_exact_effectivity_driver`), which this claim does
   not carry, so the word "exactly" rests on an unstated step.
3. **B:ssec:contmark**: "so it is a pure mark-shape error and cannot arise in a single-mark
   model." No clause states it. It holds because `L²(ν)` is one-dimensional for a single mark.
4. **B:rem:direct-benchmark-mono**: "the computed floors are 0.95, 1.95, 0.25."
   `tab_certcard_scalar` states the exact floor β + (1 − √2)/10 (about 0.9586, 1.9586,
   0.2586) but not the printed two-decimal values. Remark D.3's 0.84 has a lower-bound
   conjunct; these do not.
5. **B:rem:direct-benchmark-mono**: "That condition *tightens* as c_G grows." No clause
   states it. It follows directly from the form of the inequality.
6. **B:app:wp**: "take τ < τ_wp := min{τ*_stab, 1/(‖G‖√(β₁β₂)), 1}" and "proving
   Proposition 3.7 with τ₀ = τ_wp." `prop_wp_exist` states only that some τ₀ > 0 exists,
   after the data.

Six clauses state something their passage does not claim. All six are true and harmless:

1. **B:discussion**: `sec8_reliability_ge_one`. Section 10 makes no such claim. The claim is
   in §8.1.1: "no reliability constant C in (4.3) can be smaller than 1".
2. **B:abstract**: `lem_kw`. The abstract asserts nothing about the one-step Kunita–Watanabe
   decomposition.
3. **B:lem:regvanish**: `def_reg_projection` states the assertion of Definition 6.2: "The
   latter two are the L²-optimal F_{t_i}-measurable approximations of Z and U on
   [t_i, t_{i+1}]." That is not a claim of Lemma 6.3. It belongs with B:def:Reg, whose note
   points to it.
4. **B:rem:lawplugin**: `sec8_split_condindep` states the assertion of §8.2: "Conditional on
   the trained parameters and ϱ^A, the scoring trajectories are independent." Remark C.3
   takes an independent batch as its protocol.
5. **B:ssec:fulllaw-setup**: the conjunct "the martingale vanishes" of
   `sec8_fulllaw_reference`. §8.1.2 does not state it. It is the §8.1.1 claim for affine
   references.
6. **B:ssec:nonlinear-mean**: the conjunct "no orthogonal martingale" of
   `sec8_nonlinmean_reference`. As in item 5, it is the §8.1.1 claim for affine references.

Further observations, outside the counts:

* Two clause names are the docstrings of helper definitions, not of their propositions:
  `lem_contstep` is named after `GridWP`, and `sec8_nig_asymptotic` after `nigK1`. The
  propositions themselves state the printed claims.
* The rank-regime rows of B:tab:certcard and B:rem:direct-benchmark-mono use G matrices taken
  from the benchmark code. The manuscript does not print them, so the review of
  `tab_certcard_rank_geometry` has to record where they come from.
* `thm_discrete` quantifies its own C_eff, τ₀ and C rather than reusing those of Theorems 4.1
  and 4.2. This is harmless: the witnesses of `thm_eff` and `thm_rel` serve.
* Two agreed `proof-step` passages contain assertions that the enclosing result does not
  supersede and no clause states:
  * B:app:kw, the finite-activity Radon–Nikodym form
    U(e)ν(de) = τ⁻¹ E_i[R ΔÑ_i(de)]. Only its single-mark case is stated, in
    `sec8_lsmc_single_mark`.
  * B:app:exact-eff-proof, the values A = ε²ζ²T and A = ε²ζ²ν(E)T.
* The inventory title of B:app:stab quotes "the asymmetric Young split … would prevent the
  required absorption", which does not occur in App A.1 at `ef0fbc02`.

## Decisions that differed

| Claim | Recorded | Blind | Resolution | Note |
|---|---|---|---|---|
| B:ass:G | formal | definition | recorded | The "Then" bounds are asserted; `A.ass_G` states them. |
| B:conv:nodewise | formal | definition | recorded | Its last sentence asserts admissibility of every benchmark; five clauses cover it. |
| B:def:incr-adm | formal | definition | recorded | The driver identities are asserted; `def_incr_identities` states all five. |
| B:def:Dpi | formal | definition | recorded | The identity Dπ = ‖Θ̂ − Θπ‖² is asserted; `def_Dpi_norm` states it. |
| B:ass:offdiag | formal | definition | recorded | The benchmark sentence is a claim; the nonlinear-mean benchmark is missing (uncovered 1). |
| B:sec2:progressive | formal | definition | recorded | Measurability is asserted as a consequence of joint Borel coefficients. |
| B:fig:inventory-components | formal | expository | recorded | The caption asserts the single-mark D_U identity and D_M = 0. |
| B:rem:zfeedback | formal | literature | both | Cited work plus a restatement of (6.5); the duplicated clauses cover it. |
| B:rem:finiteinf | formal | part-of B:thm:discrete | both | Sigma-finite generality of the theorem specs; same coverage. |
| B:abstract | formal | duplicate B:thm:discrete | both | A restatement; `lem_kw` is extraneous. |
| B:intro:equiv | formal | duplicate B:thm:discrete | both | Restates Thms 4.3 and 4.1. |
| B:sec2:reps | formal | literature | both | Cites [A, Lemma A.1]; restated over this paper's class. |
| B:sec2:single-null-set | formal | definition | both | Fixes the quantifier order; the spec is a true restatement. |
| B:sec2:rsz-reduction | formal | literature | both | RSZ comparison and [A, Remark 2.10]; elementary consequences formalised. |
| B:sec3:kw-unique | formal | part-of B:lem:kw | both | An instance of the uniqueness in Lemma 3.4. |
| B:sec4:eff-any-solution | formal | duplicate B:thm:eff | both | Restates Thm 4.1. |
| B:sec:contres | formal | literature | both | Cites [A, Thms 3.3, 3.5]; restated over class S on the enlarged basis. |
| B:sec8:fine-reference | formal | part-of B:prop:benchreg | both | (6.5) at the exact fine tuple; also stated directly. |
| B:discussion | formal | duplicate B:thm:eff | both | Restates Thm 4.1; `sec8_reliability_ge_one` is extraneous. |
| B:app:wp | formal | proof-step | both | The printed proof of Prop 3.7, with extra facts; τ₀ = τ_wp uncovered. |
| B:propC2:no-quadratic | part-of B:prop:lawbridge | formal | both | Follows the proof, not in the statement; the host covers it. |
| B:tab:certcard | formal | duplicate B:rem:direct-benchmark-mono | both | Tabulates Remark D.2; the rank matrices come from code. |
| B:eq:intro-equiv | formal | duplicate B:thm:discrete | both | Display (1.4) restates Thm 4.3. |
| B:eq:CX | part-of B:def:Epi | definition | both | A display inside Definition 3.9. |
| B:eq:CY | part-of B:def:Epi | definition | both | A display inside Definition 3.9. |
| B:eq:Epi | part-of B:def:Epi | definition | both | A display inside Definition 3.9. |
| B:eq:Dc | part-of B:def:Dc | definition | both | A display inside Definition 6.1. |
| B:eq:Reg | part-of B:def:Reg | definition | both | A display inside Definition 6.2. |
| B:eq:omega | part-of B:ass:reg | definition | both | A display inside Assumption 6.4. |
| B:eq:training-backward-bound | formal | part-of B:sec8:training-bound | both | The same clause as its host. |

## Changes made after the review

* Uncovered 1: `B:ass:offdiag` has the clause `sec8_nonlinmean_admiss` (the nonlinear-mean
  benchmark satisfies Assumption C.1).
* Uncovered 2: `B:ssec:infmark` has the clause `sec8_infmark_truncated_scoring` (the truncated
  increments charge a mark-shape error at the truncated Gram), and its clause
  `sec8_infmark_offprofile` is named for what its proposition states.
* Uncovered 3: `B:ssec:contmark` has the clause `sec8_contmark_single_mark` (with a single mark
  every jump integrand is a multiple of one mark profile).
* Uncovered 4 and 5: `B:rem:direct-benchmark-mono` has the clauses
  `rem_direct_benchmark_mono_floors` (the two-decimal floors, read as the paper's computed floors
  are, `0.95 ≤ λ(1) < 0.96`, `1.95 ≤ λ(2) < 1.96`, `0.25 ≤ λ(3/10) < 0.26`) and
  `rem_direct_benchmark_mono_tightens`.
* Uncovered 6: `B:app:wp` has the clause `app_wp_tau_wp` (Proposition 3.7 with `τ₀ = τ_wp`).
* Extraneous 1–4: `lem_kw` is no longer a clause of `B:abstract`, nor `sec8_reliability_ge_one`
  of `B:discussion`, nor `sec8_split_condindep` of `B:rem:lawplugin`; `def_reg_projection` moved
  from `B:lem:regvanish` to `B:def:Reg`, which is now `formal` for the optimality assertion of
  Definition 6.2 (its formula is a definition, reviewed in the closures of its statements).
  Extraneous 5 and 6 are conjuncts of propositions that state them truly; they stay.
* Clause names: `lem_contstep` and `sec8_nig_asymptotic` are named for what their propositions
  state.
* The two proof-step passages with assertions no clause states (`B:app:kw`, the finite-activity
  form of `U`; `B:app:exact-eff-proof`, the values of `A`) stay `proof-step`: each is an
  intermediate value of a printed proof whose result is stated and proved.
* The title of `B:app:stab` no longer quotes a sentence that does not occur at `9d76681b`.
* `B:prop:lawbridge` no longer has the clause `lawplugin_squared_counterexample`: the follow-up
  audit found it a statement about squared norms in an inner product space, which the passage
  (the end of the proof of Proposition C.2) does not make; the passage's claim, that the squared
  functional has no absolute-difference `O(W₂²)` bound, is `prop_lawbridge_no_quadratic`, at the
  estimator's own residuals.
* The counts now: of the 132 claims, 70 are `formal` (194 clauses), 29 `proof-step`, 16
  `part-of`, 14 `definition` and one each `expository`, `literature` and `empirical`.
* The inventory is pinned at `9d76681b`, which corrects `ef0fbc02`; every source pin moved to its
  line there, and no scope changed. Lemma B.1 now assumes Assumptions 2.2–2.3, a solution in `𝒮`
  and `ω(τ) < ∞` instead of Assumption 6.4, and `lem_freezing_error` is restated to it, asserting
  the square integrability of the sampled coefficients that makes the auxiliary tuple a candidate;
  the rank row of Table 10 prints the couplings `0.15`, and `tab_certcard_rank_geometry` is
  restated at `3/20`; `B:sec2:rsz-reduction` pins its whole paragraph (body.tex:305–308), whose
  sentence on additive jump coefficients now carries `ν ≠ 0`.
