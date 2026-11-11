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

## Regions widened to their sentences at `9d76681b`

Author: `claude-author`, the session that keeps the inventory; this records changes of region,
scope note and entry, not a review. Manuscript: revision `9d76681b`, sources in
`manuscript/paper/`. A verifier (`claude-auditor`, a model of the same family) read every pinned
region against the manuscript. It found 87 regions that held less than their claim asserts (all
44 equations and `B:intro:equiv`, pinned at a display; 21 single lines of a longer sentence or
passage; 21 heading, label or run-in heading lines), 35 claims with a sentence in their region
that no clause states and no scope note names, and 39 standing passages in no region (32 passages
of the manuscript and 7 macro files whose values the pinned text prints by name).

**Regions.** Every line pin is now a span of whole lines, from the line where its first sentence
starts to the line where its last sentence ends, extracted with MachineChecked's `tex-region-v1`
extractor (`location` the first line, the `"end_line"` of `"source_region"` the last). No region crosses a
sectioning command; a run-in `\paragraph` heading may open its first line (`B:sec2:solution-class`,
`B:subsec:benchmark-protocol`, `B:sec8:riccati-ref`, `B:sec8:fine-reference`). No region opens or
closes a statement environment, and every display in a region lies whole in it. A numbered
environment stays pinned at its environment; where such a claim rests on a passage outside it, the
passage is pinned in another entry and the claim's note names that entry. Each widened region
contains the old one, except the 20 pins on a heading, label or run-in heading line, which moved
to the passage that line heads (for `B:subsec:benchmark-protocol` the admissibility paragraph, see
below).

**Choices that differ from the verifier's proposals.**

* `B:subsec:benchmark-protocol` keeps its id at the admissibility paragraph of §8.1.1
  (`body.tex` 1187–1196, with the clauses `rem_joint_admiss`, `tab_certcard_scalar` and
  `tab_certcard_rank_geometry`), and the benchmark itself (lines 1171–1185) is the new formal
  entry `B:sec8:linear-benchmark`, which takes `sec8_benchmark_projector`, `sec8_benchmark_pinv`
  and `sec2_state_law_marginal`. The verifier proposed the reverse. The readings of the two
  certificate clauses record a passage of `B:subsec:benchmark-protocol`; moving those clauses to a
  new id would leave readings of a claim that no longer uses them, which the consistency check
  rejects and which this batch may not edit. Every clause stays with the passage that states it.
* `B:app:wp` (lines 379–625) keeps `prop_wp_exist`, `app_wp_tau_wp` and `lem_contstep`: its
  region announces the existence proof of Proposition 3.7, asserts the well-posedness of `E₁`
  (line 391) and defines `τ_wp` (lines 587–592). Only `app_wp_finite_continuation`, the count of
  steps, moves to the new entry `B:app:wp-steps` (lines 678–680), whose note names the other two
  for its conclusion "proving Proposition 3.7 with `τ₀ = τ_wp`". Their readings record
  `B:app:wp`, as above.
* `B:eq:intro-equiv` stays `formal` with `thm_discrete` rather than becoming a duplicate of
  `B:intro:equiv`. The proposal is sound (its clause is one of `B:intro:equiv`'s, and both pin
  lines 56–62), but the readings of `thm_discrete` record a passage of `B:eq:intro-equiv`, and a
  duplicate has no clauses. Its note names "while its efficiency half holds on arbitrary grids" as
  `thm_eff` of `B:intro:equiv`. The duplicate scope can be taken when those readings are redone.
* `B:sec3:Spi` starts at line 437, the first sentence, not at the heading line 436.
* Three regions take the verifier's standing-passage proposal rather than its narrower region:
  `B:eq:Dpi` (lines 23–48: the grid, `Θ^π` and the candidate it compares), `B:eq:dfwd` and
  `B:eq:dbwd` (lines 326–353: the §3 preamble, with `gridPt` and `levyL2GridDriversEnl` added to
  their definitions) and `B:ssec:rank` (lines 1784–1798: the rank regimes).
* `B:sec3:perturbation-norm` is a definition entry (the verifier's first proposal), not a
  widening of `B:eq:pfwd` and `B:eq:pbwd`.

**Accounting.** Every sentence of a region is now stated by a clause of its claim or named in its
scope note, as another claim's content, a cited result, exposition, a protocol or a numerical
output, with its lines. One sentence asserts mathematics that no clause states: in `B:ssec:rank`,
"whereas all three coefficients respond along `ran(Gᵀ)`" (lines 1796–1797); it is left for the
next batch, with no clause added here. The verifier's other accounting findings are other claims'
content: for instance the dt-a.e. sentence of Convention 3.1 is shown by the counterexample of
Remark 3.2, and the last sentence of Definition 6.1 is the predictable representation of the basis
with the solution of (1.1) in `𝒮`. The notes of the environment pins that rest on a standing
passage name the entry that pins it. A `part-of` claim names only its host, so its added lines are
recorded here:

| Claim | Host | Region | Added lines |
|---|---|---|---|
| `B:eq:pert` | `B:prop:pert` | 519–526 → 515–526 | 515–518: the hypotheses, `τ_stab`, `C_stab` |
| `B:eq:CX` | `B:def:Epi` | 577–580 → 575–585 | 575–576 residuals; 581–585 (3.8) |
| `B:eq:CY` | `B:def:Epi` | 577–580 → 575–585 | as for `B:eq:CX` |
| `B:eq:Epi` | `B:def:Epi` | 582–585 → 575–585 | 575–581: the residuals of (3.8) |
| `B:eq:eff` | `B:thm:eff` | 611–614 → 608–616 | 608–610, 615–616: hypotheses, `C_eff` |
| `B:eq:rel` | `B:thm:rel` | 622–625 → 620–626 | 620–621, 626: hypotheses, `τ₀`, `C` |
| `B:eq:discrete` | `B:thm:discrete` | 632–635 → 630–637 | 630–631, 636–637: hypotheses, constants |
| `B:eq:Dc` | `B:def:Dc` | 827–834 → 826–834 | 826: the lead-in |
| `B:eq:Reg` | `B:def:Reg` | 852–858 → 851–858 | 851: the lead-in |
| `B:eq:omega` | `B:ass:reg` | 877–882 → 875–883 | 875–876 lead-in; 883 "vanishes as `τ → 0`" |
| `B:eq:cont` | `B:thm:cont` | 932–935 → 929–938 | 929–931, 936–938: hypotheses, moduli |
| `B:eq:cont-rate` | `B:rem:cont-rate` | 948–951 → 946–952 | 946–947 hypotheses; 952 constants |
| `B:eq:freezesum` | `B:lem:freezing-error` | 788–790 → 782–795 | 782–787, 791–795 |
| `B:eq:discgap` | `B:lem:freezing-error` | 792–795 → 782–795 | 782–791 |
| `B:propC2:no-quadratic` | `B:prop:lawbridge` | 908 → 907–909 | 907, 909: its whole sentence |
| `B:rem:dimfree` | `B:thm:discrete` | its environment | none; lines 648–651 are exposition |

In every row the added lines are the host's content. The display regions now hold the sentence of
the display: its hypotheses, the constants and their dependence, the quantifiers over `τ` and the
definitions of its symbols, which the host's clause states (`prop_pert`, `thm_eff`, `thm_rel`,
`thm_discrete`, `thm_cont`, `rem_cont_rate`, `lem_freezing_error`) or its definitions encode
(`HVecCand.Epi`, `contErr`, `reg`, `CoeffTimeRegular`, `timeModulus`). Lines 938 and 952 also
begin the next sentence of their environment, the dependence of the constants of Theorem 6.7 and
the Hölder sentence of Remark 6.8, both the host's content. In `B:propC2:no-quadratic` the
sentence is the host's clause `prop_lawbridge_no_quadratic`. In `B:rem:dimfree` the dependence of
`c, C` on the structural quantities alone is the quantifier order of `thm_discrete`, and the last
sentence (the structural quantities may depend on dimension, which adds no explicit factor) is
exposition.

**New and split entries.** All have `scope_reviewed: false`, as do the four split entries
`B:sec7:proofs`, `B:app:stab`, `B:app:wp` and `B:subsec:benchmark-protocol`.

| Entry | Scope | Region | Holds |
|---|---|---|---|
| `B:sec2:basis` | definition | body 131–153 | the stochastic basis of §2.1 |
| `B:sec2:coefficients` | definition | body 169–188 | the coefficient maps of §2.3 |
| `B:sec2:solution-class` | definition | body 193–205 | the class `𝒮` |
| `B:sec2:difference-notation` | definition | body 218–243 | the comparison passage of §2.4 |
| `B:sec3:Spi` | definition | body 437–456 | `𝒮_π` and its norm |
| `B:sec3:perturbation-norm` | definition | body 505–512 | the ordered-pair `δ` and `𝒫` |
| `B:sec3:candidate-evaluation` | definition | body 569–572 | the evaluation along a candidate |
| `B:sec7:aux-tuple` | definition | body 987–1010 | the sampled and auxiliary tuples |
| `B:sec7:proof-upper` | proof-step | body 1071–1118 | the upper bound of Theorem 6.7 |
| `B:sec7:proof-lower` | proof-step | body 1123–1163 | the lower bound of Theorem 6.7 |
| `B:sec8:linear-benchmark` | formal | body 1171–1185 | the linear benchmark of §8.1.1 |
| `B:tab:setup` | definition | body 1263–1278 | Table 1 |
| `B:app:stab-closure` | proof-step | appendices 208–270 | Appendix A.1 after Lemma A.1 |
| `B:app:wp-steps` | formal | appendices 678–680 | the count of continuation steps |

`B:sec7:proofs` now pins the proof of Proposition 6.6 (lines 987–1066) and `B:app:stab` the
proof of Proposition 3.5 up to Lemma A.1 (appendices.tex lines 6–199), with titles to match. Each
definition entry names the Lean definitions that encode its passage; the author's reading of each
is in `definitions.md`, one bullet per definition with a marker at the entry's passage, so the
nine entries are author-reviewed. No other marker was added, changed or removed.

**Standing passages.** 31 of the 32 manuscript passages lie in a region now: 9 in the new
definition entries, 1 in `B:sec8:linear-benchmark`, 3 in the existing definitions `B:eq:Dpi`
(lines 23–39) and `B:eq:dfwd`, `B:eq:dbwd` (lines 326–338 and 345–353), 17 in the widened regions
of the claims the verifier named (the admissibility paragraph in `B:subsec:benchmark-protocol`),
and the rank closure of Appendix A.1 (appendices.tex lines 196–199, Case A and Case B, which
Lemma A.1 names) in the proof step `B:app:stab`, which the note of `B:lem:rankdich` names. No Lean
definition encodes the two cases (`lem_rankdich` states the coercivity branches without them), so
no definition entry was added for them. Left for the next batch: the scoring convention after
Definition 3.9 (lines 592–593, `M̂ ≡ 0` for a solver without an orthogonal martingale), which no
Lean definition encodes (`sec8_split_rollout` states `M ≡ 0` inside its proposition, and
`B:sec:deepsolver` pins its restatement at lines 1543–1545).

**Macro-printed values.** No Lean definition in the closures of the statements carries a value
printed through `results-macros.tex` or `figs/*.tex`: the definitions take them as parameters, and
propositions state them. Those stated by a proposition are left for the next batch, which can pin
their defining lines: the coupling `0.2`, `α = 1` and `β ∈ {1, 2, 0.3}` (`results-macros.tex`
lines 3 and 5–8; `tab_certcard_scalar`, `rem_direct_benchmark_mono_floors`), the floors
`0.95, 1.95, 0.25` and `0.84` (`figs/aposteriori_mono.tex` lines 1–4), the weights `λ`
(`figs/aposteriori_fulllaw.tex` line 5; `rem_fulllaw_dissipation_min_corr` and `rem_fulllaw_dissipation_spectrum`),
`Λ = 1`, `η = 10⁻³` and the rate `999` (`figs/aposteriori_infmark.tex` lines 9–11;
`sec8_infmark_rate`), and `J = 4` with the type energy `1` (`figs/aposteriori_nigmark.tex` lines 6
and 8; `sec8_nig_types`, `sec8_nig_moments`). The others are numerical settings or outputs that no
clause states: `α = 0.4` and `β₂ = 0.5` of the sine benchmark (`figs/aposteriori_sine.tex` lines
5–6), `Λ = 1` of the continuous-mark benchmark (`figs/aposteriori_contmark.tex` line 9), the
unprinted `res@apocert.smallness` (`results-macros.tex` line 4), and the bands, correlations, grids,
paths, seeds and cell counts of the remaining macros.

**Reviews reopened.** Widening a region changes its digest, so every reading recorded at the old
passage now reports "passage changed": 50 readings of propositions and definitions of 27 claims.
Against the inventory before this batch, eight formal claims move from accepted to "proved, review
pending" (`B:intro:equiv`, `B:eq:intro-equiv`, `B:sec4:eff-any-solution`,
`B:sec8:fine-reference`, `B:ssec:sine`, `B:ssec:nonlinear-mean`, `B:fig:inventory-components`,
`B:ssec:rank`) and two definitions from reviewed to pending (`B:eq:Dpi`, `B:eq:intro-epi`); the
others were already pending, their readings recording no passage.

**Left for the next batch.** The readings at the widened passages, by the author and
independently; the scope decisions of the 14 new and 4 split entries; the assertion of
`B:ssec:rank` and the macro-printed values above; the scoring convention of lines 592–593; a
definition entry for the rank cases of Appendix A.1, which needs a Lean definition; the
duplicate scope of `B:eq:intro-equiv`. Two passages that restate results lie in no region and were
not in the verifier's list: the contribution list of the introduction (`body.tex` 107–126) and the
Conclusion (`body.tex` 2237–2245). Four findings need a manuscript change rather than an inventory
one: the rank-case matrices `G` are printed nowhere; the canonical inventory parameters appear
only as minima (appendices.tex 1105–1106); Remark D.3 cites Table 6 for parameters printed in
§8.1.2; and the vanishing of `E|M^π_N|²` after Proposition 6.6 (lines 924–926) is asserted
without its reason and in no region. MachineChecked's current version can pin, with a claim,
further passages and macro definitions in other files (scheme `tex-regions-v1`, `"source_parts"`);
that would pin the macro values with the claims that state them and let one entry hold a passage
on both sides of a numbered environment. The extractor used here and `tools/acceptance.py`
predate it.

## The assertions, the restating passages and the last standing passages at `9d76681b`

Author: `claude-author`, the session that keeps the inventory; this records changes of clause,
entry and scope note, not a review. Manuscript: revision `9d76681b`. It takes up the items the
section above left for the next batch.

**Assertions no clause stated.** Two new propositions, each with a proof and a witness:

* `B:ssec:rank` has the clause `sec9_rank_range_state` for "whereas all three coefficients respond
  along `ran(G*)`" (`body.tex` 1796–1797): along a state perturbation in `ran Gᵀ` the drift, the
  driver and the terminal value of the linear benchmark, read along the candidate at its own laws,
  move by `ā E[δXᵢ]`, `β₂ G δXᵢ + c̄ G E[δXᵢ]` and `G δX_N + Ḡ G E[δX_N]`, and `G` vanishes on no
  nonzero vector of `ran Gᵀ`. The drift responds through the mean alone, so the proposition
  states the exact responses rather than "every range perturbation changes all three". The
  witness perturbs by the constant `(1, 1/2) = Gᵀ 1` at `G = (1 1/2)` with `ā = c̄ = Ḡ = 3/20`,
  where all three changes are nonzero.
* The sentence after Proposition 6.6 (`body.tex` 924–926) is the new formal entry
  `B:sec6:martingale-vanishes`, with the clause `sec6_discrete_martingale_vanishes`: under the
  hypotheses of Proposition 6.6, `E|M^π_N|² → 0` as `τ = T / N → 0`, uniformly over the exact
  discrete solutions. The proof derives it from `prop_discerr` with Assumption 6.4 and
  `lem_regvanish`; "no continuous counterpart on the standing Brownian–Poisson basis" is the
  definition of the comparator (the scope note names it: `discErr` measures `M^π_N` against `0`,
  and Definition 6.1 charges `M̂` in full). The witness is the sine-terminal benchmark, whose exact
  discrete solutions on arbitrarily fine grids have `E|M^π_N|² > 0`. The note of `B:prop:discerr`
  now names the entry.

**Passages that restate results.** Two new formal entries whose clauses are the propositions they
restate, with the host claims' propositions, proofs and witnesses:

* `B:intro:contributions` (`body.tex` 109–126, the list of contributions of §1.2; its heading,
  line 107, lies outside the region): `thm_discrete`, `thm_eff`, `thm_rel`, `prop_pert`, `thm_wp`,
  `thm_cont` and `rem_cont_rate`. Item (C) and the closing sentence on reference solutions are
  experiments and protocol; the note names the benchmarks whose claims state the features item (C)
  lists.
* `B:sec:conclusion` (`body.tex` 2238–2245; its heading, line 2237, lies outside the region):
  `thm_discrete`, `thm_cont` and `rem_cont_rate`. "The estimator follows the reference error" is
  empirical, and "its evaluation uses no reference solution" is the protocol of §8.2 (the
  plug-in estimator is a function of the candidate, the coefficients, the frozen laws and
  `ξ₀`).

No sentence of either passage restates a result that no proposition states.

**Standing passages.**

* The scoring convention after Definition 3.9 (`body.tex` 592–593, `M̂ ≡ 0` for a solver
  without an orthogonal-martingale component) is the new definition entry `B:sec3:zero-M-scoring`.
  Lean definitions encode it for the training candidates of §8.2.1: `TrainBatch` (no martingale
  field), `TrainBatch.resY` (the path (3.7) without `M̂`) and `TrainBatch.estimator`, through
  which `eq_training_backward_bound` and `sec8_training_bound` read it. For the split-sample
  solvers it is stated, not encoded: `sec8_split_rollout` and `sec8_split_rollout_c1` conclude
  `M ≡ 0` (`B:sec:deepsolver`). The author's reading of the three definitions at the entry's
  passage is in `definitions.md`, so the entry is author-reviewed. The notes of
  `B:sec:deepsolver` and `B:sec8:training-bound` name the entry.
* The rank cases of Appendix A.1 (`appendices.tex` 196–199) are used by a clause of
  `B:lem:rankdich`: `lem_rankdich` reads Lemma A.1's "`β₁` in Case A, `min(α, β₂)` in Case B" as
  the floors of its `β₁ > 0` and `β₁ = 0` branches, a reading that rests on the passage defining
  the two cases. A numbered environment stays pinned at its environment, so the passage is the new
  formal entry `B:app:rank-closure`, which holds `lem_rankdich` and `ass_G` (the injectivity of
  `G*` for `n > m` and of `G` for `m > n`); a change of the passage reopens their readings there.
  The note records, for the reviewers, that the cases are rank regimes and not the lemma's
  branches (in Case B, `m > n`, `β₁` may be positive and `min(α, β₂) > 0` comes from Assumption
  2.5). The notes of `B:lem:rankdich` and `B:app:stab` name the entry; `B:app:stab` keeps the
  passage in its region.

**Values printed through generated macros.** The pinned text prints these values by macro name;
the macro definitions lie in generated files outside the regions of the claims that print them.
The installed checker pins one passage per claim and cannot add the defining lines to those
claims. Each value is stated by the propositions named; since the batch recorded in the last
section of this file, the defining lines are pinned in separate formal entries whose clauses are
those propositions (last column), so a change of a value reopens their readings there:

| File and line | Macro | Value | Printed at | Stated by | Pinned in |
|---|---|---|---|---|---|
| `results-macros.tex` 3 | `\rv{apocert.coupling}` | `0.2` | Table 10, scalar rows (appendices 1055–1057) | `tab_certcard_scalar` (`B:tab:certcard`, `B:subsec:benchmark-protocol`, `B:rem:direct-benchmark-mono`); `rem_direct_benchmark_mono_floors` (`B:rem:direct-benchmark-mono`) | `B:macros:apocert` |
| `results-macros.tex` 5 | `\rv{apocert.G}` | `1` (`α`) | Table 10 (appendices 1055–1058) | `tab_certcard_scalar` (scalar rows); `rem_joint_admiss` (`α = 1` for every full-rank `G` meeting the determinant condition, the rank row with `tab_certcard_rank_geometry`) | `B:macros:apocert` |
| `results-macros.tex` 6 | `\rv{apocert.betaOne}` | `1` | Table 10, Remark D.2 (appendices 1132), body 1189, 1272, 1736, 1775 | `tab_certcard_scalar`, `rem_direct_benchmark_mono_floors`; the rank row's `β = 1` in `tab_certcard_rank_geometry`; the prints in §8.1.1, Table 1 and §9.1.1 are settings over which the statements quantify | `B:macros:apocert` |
| `results-macros.tex` 7 | `\rv{apocert.betaStrong}` | `2` | Table 10, Remark D.2, body 1190, 1736, 1776 | `tab_certcard_scalar`, `rem_direct_benchmark_mono_floors` | `B:macros:apocert` |
| `results-macros.tex` 8 | `\rv{apocert.betaWeak}` | `0.3` | Table 10, Remark D.2, body 1190, 1736, 1777 | `tab_certcard_scalar`, `rem_direct_benchmark_mono_floors` | `B:macros:apocert` |
| `figs/aposteriori_mono.tex` 1–3 | `\monoBaseVal`, `\monoStrongVal`, `\monoWeakVal` | `0.95`, `1.95`, `0.25` | Remark D.2 (appendices 1133) | `rem_direct_benchmark_mono_floors` (`B:rem:direct-benchmark-mono`) | `B:macros:mono` |
| `figs/aposteriori_mono.tex` 4 | `\monoFullLawVal` | `0.84` | Remark D.3 (appendices 1164), Remark D.2 (1135), the figure caption (1226), §8.1.2 (body 1313) | `rem_fulllaw_dissipation_min_corr` (`B:rem:fulllaw-dissipation`, `B:ssec:fulllaw-setup`), `rem_fulllaw_dissipation_spectrum` (`B:rem:fulllaw-dissipation`) | `B:macros:mono` |
| `figs/aposteriori_fulllaw.tex` 5 | `\flLamVal` | `(0.15, 0.10, 0.08, 0.06)` | §8.1.2 (body 1287), Remark D.3 (appendices 1161) | `rem_fulllaw_dissipation_min_corr`, `rem_fulllaw_dissipation_spectrum` | `B:macros:fulllaw` |
| `figs/aposteriori_infmark.tex` 9–11 | `\infLambdaVal`, `\infEpsVal`, `\infRateVal` | `1`, `10⁻³`, `999` | §8.1.5 (body 1392, 1420, 1422) | `sec8_infmark_rate` (`B:ssec:infmark`) | `B:macros:infmark` |
| `figs/aposteriori_nigmark.tex` 6 | `\nigTypesVal` | `4` (`J`) | §8.1.6 (body 1452), Table 2 (body 1514) | `sec8_nig_types` (`B:ssec:nigmark`), at the reported `J = 4` | `B:macros:nigmark` |
| `figs/aposteriori_nigmark.tex` 8 | `\nigTypeEnergyVal` | `1` (`δ/α`) | §8.1.6 (body 1466) | `sec8_nig_types` with `sec8_nig_moments` (`B:ssec:nigmark`) | `B:macros:nigmark` |

The other macros of these files are numerical settings or outputs that no clause states, as the
section above lists; two of them lie inside the pinned ranges and are named in the notes of
their entries (`results-macros.tex` line 4, `res@apocert.smallness`, printed nowhere, and
`figs/aposteriori_nigmark.tex` line 7, a path count).

**The rank-case matrices.** `tab_certcard_rank_geometry` states facts about three matrices that
the manuscript does not print: `G = (1, 1/2)` for `m < n`, `((1, 0.3), (0.2, 1))` for `m = n` and
`(1, 1/2)ᵀ` for `m > n`, taken from the paper's benchmark code (the function make_case in
mvfbsdej/benchmarks/vector.py, lines 21–29, of the manuscript's repository at `9d76681b`); a
manuscript issue asks for them to be printed. The statement is unchanged. Its author entry in
`B.md` and the notes of `B:tab:certcard`, `B:subsec:benchmark-protocol`,
`B:rem:direct-benchmark-mono` and `B:ssec:rank` say so plainly.

**Counts and reviews.** The inventory has 151 claims: 76 `formal` (208 clauses), 24
`definition`, 32 `proof-step`, 16 `part-of` and one each `expository`, `literature` and
`empirical`. The five new entries have `scope_reviewed: false`. New markers: the author's
spec-reviews of `sec9_rank_range_state` and `sec6_discrete_martingale_vanishes` in `B.md`, and
three def-reviews at `B:sec3:zero-M-scoring` in `definitions.md`; no existing marker was added,
changed or removed. The clauses of `B:intro:contributions`, `B:sec:conclusion` and
`B:app:rank-closure` reuse reviewed propositions, but no reading records their new passages, so
these entries are "proved, review pending" until read; no region of an existing claim changed,
and no reading was reopened.

## The final check's findings at `9d76681b`

Author: `claude-author`, the session that keeps the inventory; this records changes of clause,
entry and scope note, not a review. Manuscript: revision `9d76681b`. It takes up the findings of
the final check of the 151 claims (F1–F7, the minor findings and the items outside its counts).

**F1, the floor `μ⋆`.** The first two sentences after Lemma A.1 (`appendices.tex` 208–218) define
the coercivity floor `μ⋆` by rank case (`β₁` for `n > m`, `min{α, β₂}` for `m > n`,
`max{β₁, min{α, β₂}}` for `n = m`) and assert that Case B is invoked only with `α > 0`. They are the
new formal entry `B:app:rank-floor`, with the clauses `app_rank_floor` (new: under the sign and rank
conditions of Assumption 2.5, `μ⋆ > 0` in every rank case, and `α > 0` wherever the floor
`min{α, β₂}` is in use) and `lem_rankdich`, whose second conjunct is the square-case floor; a change
of `μ⋆` now reopens both readings there. The notes of `B:lem:rankdich` and `B:app:stab-closure` name
the entry; the proof step keeps the passage in its region.

**F2, the rank cases of Appendix A.1.** The manuscript gives Case A and Case B three meanings: the
rank regimes `n > m` and `m > n` (lines 196–199 and the `μ⋆` display, `n = m` in neither), the
branches `β₁ > 0` and `β₁ = 0` of Lemma A.1, and "`n ≥ m`, `β₁ > 0`" and "`m ≥ n`, `α, β₂ > 0`"
(lines 220 and 232, both at `n = m`). They disagree when `m > n` with `β₁ > 0`, which Assumption 2.5
allows (Case B by the rank closure, the `G*`-branch by the lemma, whose estimate needs `G*`
injective), and at `n = m`. What the manuscript asserts under every reading is stated and nothing
more: `lem_rankdich` (unchanged) states the lemma's dichotomy with its floors by branch, without
the case names, and `app_rank_floor` the floor of each rank regime of the `μ⋆` display, which is
positive under every reading; no clause states a floor per case in the lemma's sense.
`app_rank_floor` is held at `B:app:rank-closure` (the passage asserting `β₁ > 0` for `n > m` and
`α, β₂ > 0` for `m > n`) and at `B:app:rank-floor`. The notes of `B:lem:rankdich`,
`B:app:rank-closure`, `B:app:rank-floor` and `B:app:stab-closure` record the inconsistency. A draft
manuscript issue proposes defining the cases once, as lines 220 and 232 use them, and calling the
lemma's alternatives the `G*`-branch and the `G`-branch.

**F3, the linear benchmark's coefficients.** The coefficient sentence (`body.tex` 1171–1178) is the
new definition entry `B:sec8:benchmark-coefficients`, naming `benchCoeffs`, with the author's
reading at that passage in `definitions.md`; a change of the formulas reopens it. "The mean field
enters only through the state mean, so this benchmark is the state-law specialisation of §2.3"
(lines 1183–1185) was attributed to `sec2_state_law_marginal`, which states properties of the
`X`-marginal and nothing about the benchmark; the new clause `sec8_benchmark_state_law` of
`B:sec8:linear-benchmark` states it (`benchCoeffs = ofStateLaw` of state-law coefficients that read
the state law only through its barycentre), and the note names `sec2_state_law_marginal` as the
property of the marginal through which the specialisation reads the law of a tuple. "monotone"
(line 1171) is named in the note of the new entry as Assumption 2.5 for the reported settings
(`rem_joint_admiss`, `tab_certcard_scalar`, `B:subsec:benchmark-protocol`). The note of
`B:tab:setup` now says that its definition clause names the definition whose formulas are read at
`B:sec8:benchmark-coefficients`, and that the parameter values of the table enter the statements
only as instances (`rem_exact_effectivity_base`, `sec8_riccati_centred`,
`tab_certcard_rank_geometry` and the witnesses, `sec4_hypotheses` among them); the clause and its
marker are unchanged.

**F4, values printed through generated macros.** The installed checker reads its line pins in any
file of the pinned paper tree, so the defining lines are pinned in five new formal entries whose
clauses are the propositions that state their values: `B:macros:apocert` (`results-macros.tex`
3–8: `tab_certcard_scalar`, `rem_direct_benchmark_mono_floors`, `tab_certcard_rank_geometry`,
`rem_joint_admiss`), `B:macros:mono` (`figs/aposteriori_mono.tex` 1–4:
`rem_direct_benchmark_mono_floors`, `rem_fulllaw_dissipation_min_corr`,
`rem_fulllaw_dissipation_spectrum`), `B:macros:fulllaw` (`figs/aposteriori_fulllaw.tex` 5: the
last two), `B:macros:infmark` (`figs/aposteriori_infmark.tex` 9–11: `sec8_infmark_rate`) and
`B:macros:nigmark` (`figs/aposteriori_nigmark.tex` 6–8: `sec8_nig_types`, `sec8_nig_moments`). Two
lines inside these ranges carry values no clause states (`results-macros.tex` line 4, printed
nowhere, and `figs/aposteriori_nigmark.tex` line 7, a path count); the notes name them as numerical
output. The table in the section above has a column for the entry pinning each value, and the
notes of the claims that print the values name these entries. The other generated macros are
numerical settings or outputs that no clause states, as before.

**F5, notation macros.** The notation macros of `macros.tex` (lines 26–56: `\R`, `\E`, `\Prob`,
`\F`, `\Ei`, `\diff`, `\Nt`, `\inner`, `\Lnu`, `\Gstar`, `\Law`, the spaces `\Sc`, `\HWc`, `\HNc`,
`\Sspi`, `\HWpi`, `\HNpi`, `\Mpi`, the decorations `\ap`, `\ex`, `\au`, `\sm`, and `\Bc`, `\EG`,
`\Epi`, `\Dpi`, `\Dref`, `\Dc`, `\Sd`, `\Pp`, `\Reg`) are not pinned in a definition entry, because
that would mis-state what they are. Each line defines a symbol, not an object. The symbols with a
meaning particular to the paper are defined in its text through their macros (Definition 3.9 defines
`\Epi`, Definition 3.10 `\Dpi`, Definitions 6.1 and 6.2 `\Dc` and `\Reg`, §2.3 the spaces of `𝒮`, §3
those of `𝒮_π`, §2.1 `\Nt`, Assumption 2.4 `\Gstar`), in passages that are pinned with the
definitions that encode them; a redefinition of such a macro changes the printed symbol everywhere
at once, not what those passages define. The macros whose symbol carries a conventional meaning
(`\R`, `\E`, `\Ei`, `\Prob`, `\diff`, `\inner`, `\Lnu`, `\Law`) denote notions that Mathlib supplies
and that no definition of this repository encodes. A definition entry naming, say, `HVecCand.Epi` at
line 50 would record a reading of a definition against a line that does not define it, and a change
of a macro would reopen readings of definitions that did not change, not the readings of the
passages whose printed meaning did. A change of meaning without a change of a pinned line remains
possible: a redefinition of a conventional symbol (`\Lnu` as `L¹(ν)`, say) or one that makes two
symbols print alike. MachineChecked covers this case with its notation-macro readings (issue #183,
its guide to source regions, "Notation macros"): the digest a reading records for a passage includes
the definitions of the listed notation macros the passage uses, so a change of a macro reopens
exactly the readings of the passages that use it. `tools/acceptance.py` checks `tex-region-v1` pins
only and does not implement those readings; adopting them changes the digest every marker records,
so every reading would be recorded again, and that is left for a later batch. No new MachineChecked
issue was raised: none is open on macro expansion in source digests, and the feature that covers it
exists.

**F6.** "proving Proposition 3.7 with `τ₀ = τ_wp`" (`appendices.tex` 679–680) is `app_wp_tau_wp`,
now also a clause of `B:app:wp-steps`; its notes and those of `B:app:wp` say so.

**F7.** `tab_certcard_rank_geometry`, which states its three matrices at the sizes `(n, m)` printed
only at `body.tex` 1785–1786, is now a clause of `B:ssec:rank` as well.

**Minor.** The title and number of `B:app:wp` no longer name step (iv) and Lemma A.2 ("the constants
of Lemma A.2", "App A.3 (i)-(iii)"); the title of `B:ssec:fulllaw-setup` says "smallest eigenvalue
above 0.84"; the note of `B:ssec:rank` writes "Table 5" (its caption is now the entry
`B:tab:rankgeom`). The check proposed "Table 7": the table labelled `B:tab:rankgeom` is the fifth
table of the manuscript (Tables 1–4 precede it in `body.tex`), and the caption the check called
that of Table 8 is that of Table 7 (`B:tab:jumpladder`).

**Passages that restate results, outside the counts.** Each is a new entry whose clauses are the
propositions it restates, copied from their hosts with their proofs and witnesses:

| Entry | Passage | Clauses |
|---|---|---|
| `B:tab:rankgeom` | the caption of Table 5 (`body.tex` 1805–1807) | `ass_G` |
| `B:sec9:omega-zero` | `body.tex` 1851 | `rem_omega_independent`, `rem_joint_admiss` |
| `B:sec9:fine-reference-error` | `body.tex` 1866–1868 | `sec8_fine_reference` |
| `B:fig:mmart` | the caption of Figure 4 (`body.tex` 1919–1924) | `fig_mmart_conditional_energy` (new), `sec8_sine_nonzero_M` |
| `B:sec9:offprofile` | `body.tex` 1940 | `sec8_contmark_single_mark`, `sec8_contmark_basis`, `sec8_infmark_gram`, `sec8_infmark_integrand`, `sec8_nig_types` |
| `B:tab:jumpladder` | the caption of Table 7 (`body.tex` 1956–1958) | the same five |
| `B:sec9:pilot-forward` | `body.tex` 2165–2168 | `sec8_split_forward` |
| `B:sec9:heldout-loss` (definition) | `body.tex` 2203–2205 | `TrainBatch.loss`, `HVecCand.Epi` |
| `B:fig:jumpenergy` | the caption of Figure 11 (`appendices.tex` 1004–1008) | `sec8_nig_moments`, `sec8_nig_asymptotic` |
| `B:fig:admiss` | the caption of Figure 12 (`appendices.tex` 1220–1226) | `rem_fulllaw_dissipation_min_corr`, `rem_fulllaw_dissipation_spectrum`, `fulllaw_certificate_assumption25` |

Choices against the check's list: line 1851 is held with `rem_joint_admiss` (whose conclusion gives
the benchmark's zero time modulus) rather than `prop_benchreg_moduli` (path regularity, not `ω`);
line 1940 and the caption of Table 7 are held with the clauses that give an off-profile direction in
each of the four jump structures, not only the continuous-mark ones; the held-out sentence restates
definitions, so its entry is a definition entry, with the author's readings of the two definitions
in `definitions.md`; the regions at lines 2165 and 1866 run to the end of the sentences they start
(2168, 1868), and their other sentences are named as numerical output and description. The caption
of Figure 4 says that the conditional energy of the orthogonal martingale "varies periodically with
the state". Checked: the increment is `ε ℑ(Ψᵢ₊₁ e^{ikXᵢ} Rᵢ)` with `Rᵢ` independent of `Xᵢ`, so
`E[|ΔMᵢ|² | Xᵢ = x] = (ε²/2)(|Ψᵢ₊₁|² E|Rᵢ|² − ℜ(e^{2ikx} Ψᵢ₊₁² E[Rᵢ²]))`, of period `π/k` in `x` and
non-constant exactly when `ε E[Rᵢ²] ≠ 0`; it is constant for some data (a single mark with
`k h₀ = π` and `k²σ₀² = 4ν(E)`), and the manuscript does not print the plotted parameters. This is a
claim about the paper's objects, so it is stated: the new proposition `fig_mmart_conditional_energy`
gives the conditional energy, its closed form, its period and when it varies, and its witness is an
instance where it varies (`E[Rᵢ²] ≠ 0` at `σ₀ = 1/2`, `h₀ = 0`, `k = 2`). The right panel of Figure
4 and the plot descriptions of the other captions are numerical output.

**Clauses without a witness.** The check listed 14: `lem_law`, `sec2_prp_enlargement`,
`sec8_benchmark_pinv`, `sec8_benchmark_projector`, `sec8_nig_profile`, `sec9_matched_predictions`,
`app_inventory_reported_constants`, `rem_direct_benchmark_mono_floors`,
`rem_fulllaw_dissipation_min_corr` (twice), `rem_fulllaw_dissipation_spectrum` and
`tab_certcard_rank_geometry` (three times). Witnesses were added for the four with hypotheses:
`lem_law_hypotheses` (distinct nonzero square-integrable tuples and states),
`sec2_prp_enlargement_hypotheses` (a Lévy driver with `d = 1`, `𝒢₀ = ⊥` and the martingale
`E[W₁ − W₀ | ℱ_t]`, which is not almost surely zero), `sec8_benchmark_pinv_hypotheses` (the Penrose
equations at `G = (1 1/2)` with `H = (4/5, 2/5)ᵀ`) and `sec8_benchmark_projector_hypotheses` (the
states `(1, −2) ≠ 0` and `0` with the same image under `G = (1 1/2)`). The others are closed
statements about numbers and fixed matrices (`sec8_nig_profile`, `sec9_matched_predictions`,
`app_inventory_reported_constants`, `rem_direct_benchmark_mono_floors`,
`rem_fulllaw_dissipation_min_corr`, `rem_fulllaw_dissipation_spectrum`,
`tab_certcard_rank_geometry`): they have no hypothesis, so a witness would be the empty statement.
The new clause `sec8_benchmark_state_law` has none either beyond the standing instances, and the
copies of the closed statements in the new entries carry no witness for the same reason.

**Counts and reviews.** The inventory has 168 claims: 91 `formal` (248 clauses, 148 distinct
propositions), 26 `definition`, 32 `proof-step`, 16 `part-of` and one each `expository`,
`literature` and `empirical`. The 17 new entries have `scope_reviewed: false`. New markers: the
author's spec-reviews of `app_rank_floor`, `sec8_benchmark_state_law` and
`fig_mmart_conditional_energy` in `B.md`, and three def-reviews (`benchCoeffs` at
`B:sec8:benchmark-coefficients`, `TrainBatch.loss` and `HVecCand.Epi` at `B:sec9:heldout-loss`) in
`definitions.md`; no existing marker was changed or removed. No region of an existing claim
changed, so no reading was reopened; the clauses added to existing claims, and the reused clauses
of the new entries, are "review pending" there until read.

## The rank-range sentence, refuted as printed, at `9d76681b`

Author: `claude-author`, the session that keeps the inventory; this records changes of clause and
scope note, not a review. Manuscript: revision `9d76681b`.

An independent reading of `sec9_rank_range_state` found that it does not state the sentence it was
the clause of, "whereas all three coefficients respond along `ran(G*)`" (`body.tex` 1796–1797): it
gives the changes of `b`, `f` and `g` along `ran Gᵀ` but never says that any of them is nonzero,
and the sentence in its natural reading, every state perturbation along `ran(G*)` changes all
three, is false, since the drift reads the state only through `ā G⁺G E[X]`. `B:ssec:rank` now has
two more clauses:

* `sec9_rank_range_state_respond`, the sentence in that reading (at `m < n`, the couplings granted
  nondegenerate, node by node), refuted by `not_sec9_rank_range_state_respond` at `G = (1 1/2)`,
  `ā = c̄ = Ḡ = 3/20`, `β₁ = β₂ = 1`, by the range perturbation `(1, 1/2) ξ` with `ξ` the increment
  of a nonzero deterministic integrand over the first step, of mean zero and not almost surely
  zero, which leaves the drift unchanged at every node; witness
  `sec9_rank_range_state_respond_hypotheses`.
* `sec9_rank_range_state_respond_det`, the corrected statement (`corrects` the clause above): a
  deterministic perturbation along `ran Gᵀ` changes `b` and `f` at every node `i < N` where it is
  nonzero and `g` when it is nonzero at `N`, for `ā ≠ 0`, `β₂ + c̄ ≠ 0` and `1 + Ḡ ≠ 0`; proved,
  with the witness `sec9_rank_range_state_respond_det_hypotheses` at the same matrix and couplings
  and the constant perturbation `(1, 1/2) = Gᵀ 1`, where all three change.

`sec9_rank_range_state` is unchanged and stays a clause, renamed as the exact responses along
`ran Gᵀ` on which the sentence and its correction rest. The note of `B:ssec:rank` says what is
refuted and what corrects it, and a manuscript issue asks for the sentence to be corrected. The
claim's status becomes "refuted as printed; corrected statement proved". Counts: 252 clauses of
`formal` claims (two new), 150 distinct propositions. New markers: the author's spec-reviews of the
two new propositions in `B.md`; their definition closure is that of `sec9_rank_range_state`, so no
def-review is new, and no existing marker was added, changed or removed.

## Readings at the current passages, at `9d76681b`

Author: `claude-author`, the session that keeps the inventory; the readings below are by
`claude-auditor`, a model of the same family.

A review marker now records the digest of every passage it read (`source=<claim>@<sha256>`), and
counts for a claim only while that digest is the claim's current one. The markers whose passages
were unchanged since they were written were given their digests mechanically. Every other
declaration was read again, once, beside every passage of the manuscript that names it, at the
passage's current text, with what had changed since the earlier reading: 164 declarations
(120 propositions, 44 definitions), 56 of them beside more than one passage. The five propositions
new in this revision were read blind. In almost every case the text was the same and only the
pinned region had been widened to its sentence or paragraph, or a new entry pinned a passage that
restates the declaration. Where the text had changed (the coupling of the rank row of Table 10,
now 0.15; "When ν ≠ 0" in the additive-jump sentence of §2; a reworded sentence of the
Conclusion), the declaration already stated it or did not depend on it. The readings are in
`rereads.md`.

One reading found a declaration unfaithful: `sec9_rank_range_state`, as the statement of "whereas
all three coefficients respond along `ran(G*)`". The section above records how that sentence is now
refuted as printed and corrected. The three clauses of `B:ssec:rank` that follow from it,
`sec9_rank_range_state` in its new role, the refuted reading and its correction, were then read
blind: each is faithful with representation choices. The refuted reading grants the couplings
nondegenerate and leaves out the full rank of `G` and the admissibility of the regime, which the
refuting instance meets; the correction's three conditions are exactly those the coefficient
formulas require.

The clause `sec8_benchmark_state_law` of `B:sec8:linear-benchmark` has a witness,
`sec8_benchmark_state_law_hypotheses`, at the scalar linear benchmark with the reported base-case
couplings, where the drift, the driver and the terminal value all read the law.

## Re-pin to `7bff188a`

Author: `claude-author`, the session that keeps the inventory; this records changes of region,
clause, entry and scope note, not a review. Manuscript: revision `7bff188a`, sources in
`manuscript/paper/` (the `paper/` tree of the manuscript repository at that commit, as committed,
without `.latexmkrc`). The revision is the author's revision after a supervisor's reading
(`b9d86208`, `a2f7c668` and the commits between: the abstract, the introduction and the title,
which now ends "under full-tuple law dependence", the notation of §2, the uniform grid
`tᵢ = iτ`, the display of the discrete coefficients, Convention 3.1 and Remark 3.2 shortened,
Remark 4.4 deleted, Remark 6.5 shortened, the scoring convention, the inventory cost comparison)
and four corrections that close manuscript issues (`7bff188a`): the rank-range sentence of
§9.1.2, the rank cases of Appendix A.1, the reference of Remark D.3 and the reason after
Proposition 6.6.

**What moved.** MachineChecked 0.1.18's `inventory repin`, run from `9d76681b` to `7bff188a`,
classed the 128 region pins: 41 unchanged, 59 moved (the same text and digests at new lines), 9
changed (their label found, their bounds to be chosen again: `B:eq:mvfbsdej`, `B:eq:Dpi`,
`B:eq:dfwd`, `B:eq:dbwd`, `B:eq:pfwd`, `B:eq:pbwd`, `B:sec5:aux-route`, `B:app:stab`,
`B:app:stab-closure`) and 19 not found (no label; their text changed), none ambiguous and none
removed; the unchanged and moved pins took the new revision with their digests. The 42 claims
pinned at a numbered environment, which the tool does not move, were compared by the statement
hash of `tools/acceptance.py`: 32 unchanged, 9 changed (Assumption 2.4, Convention 3.1, Remarks
3.2, 6.5, C.3 and D.3, Lemmas 3.4 and A.1, Definition 6.1) and one removed (Remark 4.4); no new
numbered environment, and the numbering of the others is unchanged. Every pin names `7bff188a`.
The notes of the claims whose passage did not change were brought to the line numbers of the new
revision, each line reference mapped through the unchanged blocks of the diff; the references into
changed passages, and those of `B:fig:regimes`, whose figure moved, were set by hand.

**The changed passages.** The 28 regions were extracted again with
MachineChecked's `tex-region-v1` extractor at `7bff188a`, from the line where the first sentence of the
passage starts to the line where its last sentence ends, crossing no sectioning command and cutting
no environment, and the 9 environments hashed again; each passage was read beside its old text.

* *Clauses kept, note updated.* `B:abstract` (the opening sentence now says "under full-tuple law
  dependence", the joint law and `U` in `L²(ν)` and the σ-finite intensity are the setting, and the
  last sentences are the scoring protocol and an empirical statement), `B:intro:related`,
  `B:intro:contributions` (item (A) adds full-tuple law dependence, the `L²(ν)`-valued integrand
  and "Continuous well-posedness is established in [CWPpaper]; we prove both discrete results
  here"; the sentence on reference solutions is gone), `B:sec2:prp-enlargement`,
  `B:sec2:progressive` (the evaluations along "an admissible progressively measurable tuple" and
  `h` along the predictable tuple `Θ⁻`: `sec2_progressive` and `sec2_predictable_jump` state them
  for every such tuple), `B:sec:scheme` (the sentences on the predictable representation and the
  origin of the `M`-channel are gone), `B:sec4:eff-any-solution` (the citation of [RSZ] is gone),
  `B:ssec:sine` (`ε` is renamed `c_sin`), `B:ass:G` (the bounds displayed), `B:lem:kw`
  ("Under Definition 3.3" moved to the admissibility of `ΔM`), `B:rem:lawplugin` (the
  frozen-data convention added), `B:rem:fulllaw-dissipation` (it now cites §8.1.2, closing the
  finding recorded at `9d76681b`), and the proof steps `B:sec5:channel-orth`, `B:sec5:aux-route`,
  `B:app:stab` and `B:app:stab-closure`.
* *Definitions, Lean definitions unchanged, note updated.* `B:eq:mvfbsdej` (its sentence now starts
  at line 8; `U_t` an `L²(ν)`-valued random variable), `B:eq:Dpi` (the uniform grid `tᵢ = iτ`; the
  index ranges are gone), `B:eq:dfwd`, `B:eq:dbwd` (the coefficient display reordered),
  `B:eq:pfwd`, `B:eq:pbwd`, `B:sec2:basis` (`μ⁻_s := Law(Θ⁻_s)`), `B:sec2:coefficients`
  ("randomness enters only through the inputs" is gone), `B:sec2:difference-notation`,
  `B:sec3:perturbation-norm`, `B:sec3:candidate-evaluation` and `B:def:Dc` (the last term is "the
  squared `L²` error of the candidate's orthogonal-martingale component").
* *Convention 3.1 and Remark 3.2* (`B:conv:nodewise`, `B:rem:nodewise`). The convention keeps its
  requirement and its claim for the benchmarks ("the hypotheses hold for every `t ∈ [0, T]`"; "the
  maps are time-regular" is gone, so `app_inventory_admissible` now gives more than the sentence:
  the time regularity of the inventory model). The remark keeps Remark 3.2(i), now "at every
  coefficient evaluation time `tᵢ < T`" (`rem_nodewise_regular`), and the linear representatives
  with `L̂` (`rem_nodewise_linear`, `rem_nodewise_redefine`), and no longer prints the `y|y|`
  perturbation at `T/2`. Two printed sentences still rest on such an instance: the convention's
  "the `dt`-a.e. conditions … do not by themselves imply the corresponding conditions at those
  nodes" and the remark's "Different choices on the exceptional null set define the same
  continuous-time model but may define different discrete schemes". `rem_nodewise_counterexample`
  and `rem_nodewise_counterexample_model` stay clauses of `B:rem:nodewise` as that instance; they
  state more than the sentences, and the notes of both claims say so. No proposition for the
  existential sentence alone was added.
* *The sentence after Proposition 6.6* (`B:sec6:martingale-vanishes`) now gives its reason: "by the
  bound above, Assumption 6.4 and Lemma 6.3". `sec6_discrete_martingale_vanishes` assumes the
  hypotheses of Proposition 6.6, which contain those of Lemma 6.3 (the joint Borel measurability,
  Assumptions 2.2 and 2.3, a solution of (1.1) in `𝒮`) and Assumption 6.4 (`CoeffTimeRegular`),
  and its proof is the printed one: the bound of `prop_discerr` with `ω(τ) → 0` and
  `lem_regvanish`. The clause stays; the notes of the claim and of `B:prop:discerr` say so, closing
  the finding recorded at `9d76681b`.
* *Remark 6.5* (`B:rem:omega-verify`) no longer says that Assumption 6.4 "is not a consequence of
  Assumptions 2.2–2.5", nor that the remainder then reduces to `Reg(τ)`; it adds the norms of the
  Hölder condition (Euclidean for `b, f`, Frobenius for `σ`, `L²(ν; ℝⁿ)` for `h`), which are those
  of `rem_omega_holder`. The passage no longer asserts `rem_omega_not_implied`, and no other
  passage does, so the clause left the claim; see *Retired*.
* *Appendix A.1* (`B:app:rank-closure`, `B:lem:rankdich`, `B:app:rank-floor`, and the proof steps
  `B:app:stab`, `B:app:stab-closure`). Case A is now `n ≥ m` with `β₁ > 0` (`G*` injective) and
  Case B `m ≥ n` with `α, β₂ > 0` (`G` injective), defined once in the rank closure and used so by
  the two estimates; Lemma A.1 names its alternatives the `G*`-branch and the `G`-branch, with the
  floors `β₁` and `min(α, β₂)`; the display of `μ⋆` keeps the rank labels only. The inconsistency
  recorded at `9d76681b` (F2 above) is gone. Checked against the new definitions: `lem_rankdich`
  states the lemma's dichotomy and the floor of each branch; `app_rank_floor` states the floor of
  each rank regime of the display and "Case B is invoked only with `α > 0`", which Case B now
  contains by definition; `ass_G` gives the injectivity of each case. The rank closure asserts one
  thing no clause stated: "at `n = m` Lemma A.1 shows that at least one of them applies", with the
  cases as now defined. The new proposition `app_rank_cases` (`APosteriori/PaperSpec/
  AppARankCases.lean`) states it: for `G ∈ ℝ^{m×n}` of full rank and constants with the sign and
  rank conditions of Assumption 2.5, `G*` is injective when `n > m` and `G` when `m > n`, and Case A
  or Case B holds in every rank regime. It is proved in `APosteriori/Acceptance/
  AppARankCases.lean`, with the witness `app_rank_cases_hypotheses` (the three rank-case matrices of
  Table 10's rank row at `α = β₁ = β₂ = 1`, and `G = 1` at the inventory constants `α = 0.7`,
  `β₁ = 0`, `β₂ = 0.8`, where only Case B holds), and is a clause of `B:app:rank-closure`. The
  notes of the five claims no longer record an inconsistency.
* *The held-out loss* (`B:sec9:heldout-loss`, §9.2.6). The definition entry pinned a passage that
  restated two definitions. The passage now also asserts results: the forward residuals of the
  forward-simulated candidates vanish under the frozen pilot law, so `Eπ^plug` is the terminal
  residual plus the largest cumulative backward defect (`sec8_split_forward`); `Eπ` satisfies
  Theorem 4.3 (`thm_discrete`); and Proposition C.2 relates it to the plug-in score
  (`prop_lawbridge`). The definition entry keeps its passage and its two definitions
  (`TrainBatch.loss`, `HVecCand.Epi`), and the new formal entry `B:sec9:heldout-estimator` pins the
  same passage with those three clauses, copied with their proofs and witnesses from
  `B:sec:deepsolver`, `B:intro:contributions` and `B:prop:lawbridge`.

**`B:ssec:rank`.** The sentence refuted as printed at `9d76681b` now reads "whereas all three
coefficients respond to deterministic perturbations along `ran(G*)` (the drift sees the state only
through its mean)" (`body.tex` 1800–1802). The refuted reading, every state perturbation along
`ran(G*)` changes all three, is printed nowhere, so it is no longer a clause: the policy counts a
claim of the current manuscript, a refutation is the state of a printed clause that the manuscript
has to correct, and the release gate fails on any refuted clause; once the manuscript is
corrected, the refuted reading is not a claim of the paper. `sec9_rank_range_state_respond_det`,
checked against the new wording (deterministic perturbations along `ran(G*)`; `b` and `f` change at
every node `i < N` where the perturbation is nonzero and `g` where it is nonzero at `N`, under
`ā ≠ 0`, `β₂ + c̄ ≠ 0` and `1 + Ḡ ≠ 0`, the conditions the formulas require, which the reported
couplings meet; stated for every `m, n`, the sentence being its case `m < n`), states the printed
sentence and is now an original clause (its `corrects` field is removed). "(the drift sees the
state only through its mean)" is `sec9_rank_range_state`, which gives the change of the drift
along a state perturbation in `ran Gᵀ` as `ā E[δXᵢ]`, the clause renamed for it. The claim has five
clauses and no refutation. The refuted proposition `sec9_rank_range_state_respond`, its refutation
`not_sec9_rank_range_state_respond` and its witness `sec9_rank_range_state_respond_hypotheses` are
removed from Lean: the acceptance policy keeps the propositions of the current manuscript and what
their proofs need, and asks for no record of a reading that the manuscript no longer prints; this
file and the history of the repository keep the record. The two implementation declarations used
only by that refutation (`HGridDrivers.exists_increment`, `HVecCand.shiftX`) are removed with it.

**Entries added**, both `formal` with `scope_reviewed: false`:

* `B:intro:opening` (`body.tex` 4–6): `thm_discrete`, `thm_cont`;
* `B:sec9:heldout-estimator` (`body.tex` 2212–2218): `sec8_split_forward`, `thm_discrete`,
  `prop_lawbridge`.

`B:intro:opening` is the new first sentence of the introduction, "We establish computable two-sided
a posteriori error estimates for numerical approximations of fully coupled McKean–Vlasov
forward–backward SDEs (MV-FBSDEs) with jumps under full-tuple law dependence", which restates
Theorems 4.3 and 6.7; its clauses are copied from `B:intro:contributions`.

**Retired.** `B:rem:dimfree` (Remark 4.4, a `part-of` entry of `B:thm:discrete` without clauses):
the remark is deleted, so the entry is removed from the inventory, which lists the claims printed
at the pin; the dimension independence it described remains the quantifier order of
`thm_discrete`, whose docstring no longer cites the remark. The clause `rem_omega_not_implied` of
`B:rem:omega-verify` (above): its proposition, its proof and its witness are removed. The review
entries of the two removed propositions, `sec9_rank_range_state_respond` (`B.md`, by
`claude-author`; `rereads.md`, by `claude-auditor`, both at `ed839d34f480cba18a4c05c1eeed6a34`) and
`rem_omega_not_implied` (`B.md`, by `claude-author` and `claude-auditor`, at
`ed839d34f480cba17928bca98c35023b`), are removed with them: a marker recording a reading of a claim
that no longer uses its declaration fails the consistency check, and the declarations no longer
exist. No other marker was added, changed or removed, apart from the one new marker below.

**Passages in no region.** The new paragraph of §8.2.1 (`body.tex` 1606–1608, "For each checkpoint
we freeze the realised training and pilot data …") and the same sentences in Remark C.3 are the
convention under which the split-sample statements read the scoring; the notes of
`B:sec:deepsolver` and `B:rem:lawplugin` name it, and no Lean definition encodes it beyond the
quantification of those statements over a fixed candidate and pilot law, so no entry was added.
The rewritten cost comparison of §9.2.4 (`body.tex` 2115–2126) and the caption of Figure 10 report
numerical output; "it need not minimise this discrete cost, so the paired cost difference can have
either sign" explains the measured sign and is stated by no clause. The notation of §5 (lines
653–659), the section titles and the placement of Figures 2 and 3 assert nothing.

**Other files.** The revision is named `7bff188a` in `README.md`, `acceptance/README.md`,
`machinechecked.toml`, `formalization.yaml`, `tools/acceptance.py` and the module docstrings that
cite it; the title of the paper is the new one in `README.md`, `formalization.yaml` and
`machinechecked.toml`. Docstrings that quoted text the revision changed (the `y|y|` perturbation,
"Table 6" in Remark D.3, Remark 4.4, the time regularity of Convention 3.1, the rank-range
sentence) describe the new text.

**Counts and reviews.** The inventory has 171 claims: 95 `formal` (256 clauses, 149 distinct
propositions), 26 `definition`, 32 `proof-step`, 15 `part-of` and one each `expository`,
`literature` and `empirical`; the two new entries have `scope_reviewed: false`. Every region pin
re-reads with MachineChecked's `tex-region-v1` extractor at `7bff188a` to its recorded digests, and
`tools/acceptance.py check` verifies every pin and environment hash against `manuscript/paper/`.
New marker: the author's spec-review of `app_rank_cases` at `B:app:rank-closure` in `B.md`. The
readings recorded at the earlier text of a changed passage now report "passage changed", and the
clauses of the new entries have no reading at their passages: 21 formal claims are "proved, review
pending" (`B:abstract`, `B:intro:opening`, `B:intro:contributions`, `B:ass:G`, `B:conv:nodewise`,
`B:rem:nodewise`, `B:lem:kw`, `B:sec2:prp-enlargement`, `B:sec2:progressive`, `B:sec:scheme`,
`B:sec4:eff-any-solution`, `B:rem:omega-verify`, `B:sec6:martingale-vanishes`, `B:ssec:sine`,
`B:ssec:rank`, `B:sec9:heldout-estimator`, `B:rem:lawplugin`, `B:rem:fulllaw-dissipation`,
`B:lem:rankdich`, `B:app:rank-closure`, `B:app:rank-floor`) and 13 definitions "review pending"
(`B:eq:mvfbsdej`, `B:eq:Dpi`, `B:eq:dfwd`, `B:eq:dbwd`, `B:eq:pfwd`, `B:eq:pbwd`, `B:sec2:basis`,
`B:sec2:coefficients`, `B:sec2:difference-notation`, `B:sec3:perturbation-norm`,
`B:sec3:candidate-evaluation`, `B:def:Dc`, `B:sec9:heldout-loss`); 74 formal claims stay accepted
and 13 definitions reviewed. No claim is refuted. The readings at the new passages, by the author
and independently, and the scope decisions of the two new entries are left for the next batch.

**The scope check's findings.** An independent check of this re-pin (by `claude-auditor`)
confirmed the scope of every live entry and the three retirements and recorded findings F1–F8;
the coordinator added F9. Changes, by `claude-author`:

* *F1, F2 (Convention 3.1, Remark 3.2).* `rem_nodewise_counterexample` and
  `rem_nodewise_counterexample_model` stated the `y|y|` perturbation at `T/2`, which `7bff188a` no
  longer prints; the printed sentences follow from that instance but are not instances of it, so
  the two left `B:rem:nodewise`. Each printed sentence now has its own proposition
  (`APosteriori/PaperSpec/Sec3Nodes.lean`): `conv_nodewise_not_implied` (Convention 3.1, "do not
  by themselves imply": over every filtered probability space and horizon, coefficients with
  `n = m = 1` under the joint Borel measurability, Assumptions 2.2–2.5 and the rank condition, and
  a grid on which Convention 3.1 fails with the same constants), a new clause of
  `B:conv:nodewise`; `rem_nodewise_choices_model` (Remark 3.2, "Different choices on the exceptional
  null set define the same continuous-time model": two jointly Borel coefficient systems agreeing
  off a Lebesgue-null set of times, one under Assumptions 2.2 and 2.3, have the same solutions of
  (1.1) in `𝒮`) and `rem_nodewise_choices_scheme` ("may define different discrete schemes": two
  such choices under the standing assumptions whose evaluations of `b, σ, h, f` at a node differ
  along an input of `𝒟_{tᵢ}` with positive probability), clauses of `B:rem:nodewise`. The two
  existentials are proved from the instance (`benchYAbsY_fails_convention31`), which serves as their
  proof; the universal from `paperWeakSolution_iff_of_agreeOff`, a generalisation of the old
  instance's argument (`APosteriori/RedefineInvariant.lean`), with the instance as its
  witness (`rem_nodewise_choices_model_hypotheses`). The non-implication is a clause of
  `B:conv:nodewise` only: Remark 3.2 no longer prints it.
* *F3.* The remark prints "Lipschitz with constant at most `L̂`", weaker than the constant
  `max(β₁‖G‖, β₂‖G‖)` of `rem_nodewise_linear` and not an instance of it; the new
  `rem_nodewise_linear_Lhat` states the bound with `L̂ = max(L, β₁‖G‖, β₂‖G‖)` for every `L`, and
  the old proposition left the claim.
* *F4.* The interior conditions "at every `t ∈ [0, T]`" of `rem_nodewise_redefine` are no longer
  printed; the new `rem_nodewise_redefine_nodes` states what is: one measurable null set off which
  the representative agrees with the coefficients, and Convention 3.1 with `L̂` on every grid. Its
  model conjunct is now the instance of `rem_nodewise_choices_model`. The old proposition left the
  claim.
* *Removed.* The four propositions that left `B:rem:nodewise` are used by no other claim and by no
  proof, so they are removed from `PaperSpec`, with their proofs and the witnesses
  `rem_nodewise_linear_hypotheses` and `rem_nodewise_counterexample_hypotheses`; the proof of the
  instance stays in the implementation (`APosteriori/Spec/Rem32YAbsY.lean`). The
  consistency check then rejected exactly eight markers, removed with their review entries in
  `B.md`: `rem_nodewise_linear` at `ed839d34f480cba1c90e3fcd478135ef`, `rem_nodewise_counterexample`
  at `ed839d34f480cba1cbf184b7cd032687`, `rem_nodewise_counterexample_model` at
  `ed839d34f480cba162acf6e2c8f3deaf` and `rem_nodewise_redefine` at
  `ed839d34f480cba1aacc729a127abd21`, each by `claude-author` and by `claude-auditor`.
* *F5.* The note of `B:lem:kw` now records the statement at `7bff188a` (the reference to Definition
  3.3 qualifies `ΔM` only) and how `lem_kw` holds each assertion.
* *F6.* The author's reading of `thm_discrete` in `B.md` now rests its quantifier order on
  "depending only on" in Theorems 4.1 and 4.2 as printed at `7bff188a` (Theorem 4.3 takes its
  constants from them); its marker is unchanged.
* *F7.* The changed lines in no region (`body.tex` 692–694, a reworded sentence of the proof of
  Theorem 4.1; 1861–1869, the moved figure of the continuous-time estimate and its caption of
  fitted slopes; 1917–1920, a numerical report of §9.1) are a proof step and empirical reports; no
  entry is needed.
* *F8.* `tab_certcard_rank_geometry` reads matrices the manuscript does not print, and
  `app_rank_floor` is also held at `B:app:rank-closure`; both are disclosed in the notes; no change.
* *F9 (Convention 3.1, last sentence).* "For the benchmark coefficients in this paper the
  hypotheses hold for every `t ∈ [0, T]`" was held by the five admissibility clauses, which give
  Convention 3.1 on every grid and zero time modulus but not the conditions at `t = T`. Five new
  propositions (`APosteriori/PaperSpec/Conv31Benchmarks.lean`), one per benchmark, state it:
  Assumptions 2.3 and 2.5 with the benchmark's constants and their interior conditions at every
  `t ∈ [0, T]`, the endpoint included (`rem_joint_admiss_every_t`,
  `app_inventory_admissible_every_t`, `sec8_fulllaw_admiss_every_t`, `sec8_sine_admiss_every_t`,
  `sec8_nonlinmean_admiss_every_t`), each a clause of `B:conv:nodewise` with its benchmark's
  existing witness. They are proved from the admissibility over the constant filtration `ℱ_T` and
  the time independence of the benchmarks
  (`APosteriori/Spec/TimeIndependentNodes.lean`). The five admissibility clauses
  stay; the note says they hold the conditions at the nodes.

The scope decisions of `B:conv:nodewise`, `B:rem:nodewise` and `B:lem:kw` changed and are marked
`scope_reviewed: false`. Ten new author markers in `B.md`, by `claude-author`:
`conv_nodewise_not_implied`, `rem_nodewise_choices_model`, `rem_nodewise_choices_scheme`,
`rem_nodewise_linear_Lhat`, `rem_nodewise_redefine_nodes` and the five of F9; their independent
readings are pending. The inventory has 171 claims, 95 `formal` with 262 clauses and 155 distinct
propositions.

### Scope review of the re-pin

An independent check (`claude-auditor`) read every passage that changed or is new at `7bff188a`
blind before comparing it with the recorded scope, clauses and note: 40 entries, 39 live. Every
recorded scope stands; the seven differences from the blind decisions were resolved as recorded
right (one) or both defensible (six), none for the blind decision. Its findings were then fixed:
the `y|y|` instance of Remark 3.2, which the remark no longer prints, became the proof of
propositions that state the printed sentences (Convention 3.1's non-implication; Remark 3.2's same
continuous-time model and different discrete schemes); the constant "at most `L̂`" and the
redefinition at the nodes are stated at their printed strength; Convention 3.1's "for every
`t∈[0,T]`" is stated for each benchmark, endpoint included; and the notes of Lemma 3.4, Convention
3.1 and Remark 3.2 were completed. A second reading of the three changed entries confirmed their
scopes, and, after one phrase of the note of Convention 3.1 was corrected, found nothing open. The
five benchmark admissibility clauses stay in Convention 3.1, with the note saying what they state
beyond its last sentence and under which reading of "the hypotheses hold" they are its content.

**Remark 3.2, the representatives fixed on the exceptional set.** An independent blind reading
found `rem_nodewise_redefine_nodes` unfaithful to "The fixed representatives therefore satisfy the
nodewise conditions of Convention 3.1 with constants independent of the grid" (`body.tex:403–404`):
it asserted only that some measurable null set `S` exists for which the redefinition satisfies
Convention 3.1 with `L̂`; nothing tied `S` to the coefficients, so it held trivially (the countable
set of the nodes of all grids is such an `S`), and it did not state the "therefore". The new
`rem_nodewise_redefine_exceptional` (`APosteriori/PaperSpec/Sec3Nodes.lean`) states the
sentence for every exceptional set: for every measurable Lebesgue-null `S ⊆ [0, T]` off which the
given coefficients satisfy the interior conditions of Assumptions 2.3 and 2.5 (`LipInteriorAt` with
`L`, `Mono27At` with `G, β₁, β₂`) at every `t ∈ [0, T]`, `redefineOn C S G β₁ β₂` satisfies
`Convention31` with `L̂, G, β₁, β₂` on every grid; and such an `S` exists. Its witness,
`rem_nodewise_redefine_exceptional_hypotheses`, is the `y|y|` perturbation at `1/2` of the reported
benchmark with `S = {1/2}`, where the coefficients fail the interior conditions for all constants.
It replaces the old proposition as the clause of `B:rem:nodewise`; the old proposition and its
proof, used by no other claim or proof, are removed (its witness `rem_nodewise_regular_hypotheses`
stays, as the witness of `rem_nodewise_regular`). The consistency check then rejected exactly one
marker, removed with its review entry in `B.md`: `rem_nodewise_redefine_nodes` at
`ed839d34f480cba18d1ae1861b2c89a5` by `claude-author`. The note of the claim names the new
proposition. The scope decision is unchanged and stays reviewed; the new proposition has an author
marker in `B.md`, and its independent reading is pending.

## Re-pin to `0f005307`

Author: `claude-author`, the session that keeps the inventory; this records changes of region,
clause, entry and scope note, not a review. Manuscript: revision `0f005307`, sources in
`manuscript/paper/` (the `paper/` tree of the manuscript repository at that commit, as committed,
without `.latexmkrc`). The revision restructures the paper: Theorems 4.1 (efficiency) and 4.2
(reliability) become items (i) and (ii) of Theorem 4.1, whose last sentence is the two-sided
estimate (4.3), and the proofs of §5 move into it; §§6–7 (the continuous-time estimate and its
proofs) become §5, Remark 6.8 (the `O(τ)` remainder) the last sentence of Theorem 5.6, and Remarks
6.5 and 6.9 unnumbered paragraphs; Corollary 3.6 and Proposition 3.7 fold into Theorem 3.6 and its
proof; Definition 3.10 becomes the sentence after Definition 3.7; Lemma A.1 becomes a sentence of
the rank closure; Remarks D.1 and D.4 fold into Proposition 6.2 and Remark D.1; Figures 3, 4, 9,
11 and 12 and Tables 4 and 10 are gone or merged; the Discussion and the Conclusion are deleted.
§§8–9 are now §§6–7, and every later number moves with them. Numbers were read from the compiled
`.aux` of both revisions.

**What moved.** MachineChecked 0.1.20's `inventory repin`, run from `7bff188a` to `0f005307`,
classed the 171 entries: 42 unchanged, 58 moved (the same text and digests at new lines), 21
changed, 15 removed and 35 not found. The unchanged and moved pins took the new revision with their
digests. Their notes, numbers, titles and clause names were brought to the new numbering, each
reference mapped by label through the two `.aux` files and each line reference through the
unchanged blocks of the diff; the references the mapping could not place (a deleted item, a line
in a changed block) were set by hand, and a citation of another paper is left as it is. The 71
changed, removed and unlocated entries were read beside the new text, the 31 of §§1–5 by the author
and the 40 of §§6–7 and the appendices by two agents whose proposals the author checked against
the text before applying them.

**Retired** (23 entries; the inventory lists the claims printed at the pin):

* labels gone, content in a live entry: `B:thm:eff` and `B:thm:rel` (items (i) and (ii) of
  `B:thm:discrete`, which now carries `thm_eff`, `thm_rel` and `thm_discrete`); `B:rem:cont-rate`
  (the last sentence of `B:thm:cont`, which now carries `rem_cont_rate`); `B:prop:wp-exist` (the
  existence assertion of Theorem 3.6, `prop_wp_exist` at `B:app:wp`); `B:def:Dpi` (the sentence at
  `body.tex` 562–563, the new entry `B:sec3:Dpi-norm` with `def_Dpi_norm`); `B:rem:omega-verify`
  (lines 804–807, the new entry `B:sec5:omega-rate`); `B:rem:zfeedback` (lines 917–922, the new
  entry `B:sec5:rate-condition`); `B:lem:rankdich` (the rank closure, `B:app:rank-closure`, whose
  `app_rank_cases` states the printed dichotomy); `B:rem:benchreg-inf` (Proposition 6.2 and its
  proof); `B:rem:joint-admiss` (Remark D.1, `B:rem:direct-benchmark-mono`, now holding
  `rem_joint_admiss`); `B:tab:certcard` (§6.1.1 and Remark D.1, whose entries hold its three
  clauses); `B:fig:jumpenergy` (§6.1.6); `B:fig:admiss` (Remark D.2); `B:sec7:proof-lower` (one
  proof of Theorem 5.6, `B:sec7:proof-upper`); `B:eq:eff` and `B:eq:rel` are kept, now `part-of
  B:thm:discrete`.
* not printed as a statement: `B:cor:uniq` (its initial-datum estimate is the zero-data instance
  of Proposition 3.5, carried by `B:prop:pert`; uniqueness is one sentence of the proof of
  Theorem 3.6, the new proof step `B:sec3:wp-proof`), `B:rem:finiteinf`,
  `B:sec4:eff-any-solution`, `B:discussion`, `B:sec:conclusion`, `B:fig:mmart`,
  `B:propC2:no-quadratic`, `B:eq:pertbdcont`, `B:eq:auxstab`.

**Clauses no longer printed**, removed with their propositions, proofs and witnesses, used by no
other claim: `cor_uniq`, `sec8_reliability_ge_one` (§6.1.1 no longer says that no reliability
constant can be below one), `fig_mmart_conditional_energy` (with
`APosteriori/BenchmarkSineCondEnergy`, used only by it), `lem_rankdich`, `prop_lawbridge_no_quadratic`,
`rem_direct_benchmark_mono_tightens`, `rem_omega_holder` and `app_wp_linear_base`; with them the
implementation wrappers `initial_datum_stability_of_assumptions` and
`HVecCand.one_le_of_forall_Dpi_le_Epi_levyL2GridDriversEnl`. Clauses dropped from an entry whose
passage no longer prints them but kept elsewhere: `thm_discrete` and `prop_lawbridge` from
`B:sec9:heldout-estimator`; `sec8_contmark_basis`, `sec8_infmark_gram`, `sec8_infmark_integrand`
and `sec8_nig_types` from `B:tab:jumpladder`, whose caption now states only the necessity
("requires more than one integrand degree of freedom"; the existence is §7.1.6,
`B:sec9:offprofile`).

**Restated at the printed strength.**

* `sec5_omega_holder_rate` (`APosteriori/PaperSpec/Sec6.lean`), a clause of `B:sec5:omega-rate`:
  "Growth-weighted Hölder continuity in time with exponent `𝔞 > 0` gives `ω(τ) = O(τ^𝔞)`" (lines
  805–806): for each of `b, σ, h, f` growth-weighted Hölder with exponent `a` and a constant of its
  own, there is `K` with `ω(τ) ≤ K τ^a` for all small `τ > 0`. The removed `rem_omega_holder` also
  stated the constant `max_ψ C_ψ`, the vanishing of the modulus and the half-order rate for
  `𝔞 ≥ 1/2`, which the revision no longer prints. Proved from `timeModulus_le_of_growthHolder_max`;
  witness `sec5_omega_holder_rate_hypotheses` (the former `rem_omega_holder_hypotheses`).
* `app_wp_linear_base_stab` (`APosteriori/PaperSpec/AppALinearBase.lean`), a clause of `B:app:wp`:
  the linear base case of Appendix A.3(ii) now derives its bound from Proposition 3.5 below
  `τ*_stab` ("For `τ < τ*_stab`, applying Proposition 3.5 to this zero solution and the constructed
  tuple, with the uniform constants from step (i), gives `‖Θ‖² ≤ C(E|ξ₀|² + E|ζ|² + 𝒫)`, where `C`
  is independent of `τ, N`", lines 509–517), where `7bff188a` printed a bound with
  `C = C(T, ‖G‖, β₁, β₂)` for `τ ≤ 1` and `τ‖G‖√(β₁β₂) ≤ 1`; the two mesh ranges are not
  comparable, so the printed claim is not an instance of the old clause. The proposition reads
  `τ*_stab` and the constant as `app_wp_tau_wp` does: such functions exist, and for all functions
  with which `TwoSourceStability` holds, taken at `L' = max(L, β₁‖G‖, β₂‖G‖, ‖G‖)` and
  `min(1, α)`, the scheme of the linear generator is well posed on every grid ("Moreover `E₀` is
  well-posed with an arbitrary square-integrable adapted source", lines 455–456 and 505–508), and
  below `τ*_stab` every solution has the printed bound. Proved in
  `APosteriori/Acceptance/AppALinearBase.lean` by the printed argument; witness `sec4_hypotheses`.

**New entries**: `B:sec3:Dpi-norm` (formal, `def_Dpi_norm`),
`B:sec5:omega-rate` (formal, `sec5_omega_holder_rate`, `rem_omega_independent`),
`B:sec5:rate-condition` (formal, `rem_cont_rate`, `prop_benchreg_moduli`) and `B:sec3:wp-proof`
(proof step). They and the entries whose clauses or scope changed were marked
`scope_reviewed: false` until the scope review below confirmed them:
`B:thm:discrete`, `B:thm:cont`, `B:prop:lawbridge`, `B:rem:direct-benchmark-mono`,
`B:sec7:aux-tuple`, `B:sec7:proof-upper`, `B:sec8:Mmode`, `B:tab:jumpladder`,
`B:sec9:heldout-estimator`, `B:app:rank-closure`, `B:app:rank-floor`, `B:app:wp`, `B:eq:eff`,
`B:eq:rel` and `B:eq:cont-rate`.

**Markers.** 101 markers recorded a reading of a passage that the revision deletes, or of an entry
that no longer uses the declaration (two of them readings of `ass_G` that also covered
`B:app:rank-closure`); the consistency check rejects them. Each is kept in place,
reading text included, as an archived record (`archived at 0f005307 …: spec-review-record:`),
which neither `tools/acceptance.py` nor MachineChecked reads as a marker; the history of the
repository keeps them as they were. Every declaration whose passages changed is read again below.

**Passages in no region.** The proofs of Lemma 2.6 (`body.tex` 317–319), Lemma A.1, Lemma B.1 and
Proposition C.2 were in no region at `7bff188a` either. The efficiency half of the proof of
Theorem 4.1 after the channel energies (lines 636–649) is a proof step in no region, as its
counterpart was. The control-variate protocol (lines 1009–1014), the remark that the inventory
reference need not minimise the discrete cost (lines 1777–1779) and the comparison of the pilot-law
and own-law scores (lines 1812–1815) restate protocol or results held elsewhere, and were in no
region at `7bff188a`.

**Other files.** The revision is named `0f005307` in `README.md`, `acceptance/README.md`,
`machinechecked.toml`, `formalization.yaml`, `tools/acceptance.py` and the module docstrings; the
numbers cited in Lean docstrings were mapped to the new numbering by the same label map, and the
references to deleted items name where their content now is.

### Scope review of the re-pin

An independent check (`claude-auditor`) read the 19 entries whose scope, clauses or region changed
blind (its decisions were written before any recorded scope or note was opened), then compared
them with the recorded scope, note and clauses, and read the 23 retirements against `0f005307`.
Every recorded scope stands: twelve matched the blind decision, five differences were both
defensible (`B:sec9:heldout-estimator`, `B:app:rank-closure`, `B:app:rank-floor`, `B:app:wp`,
`B:sec5:rate-condition`) and two were recorded right (`B:tab:jumpladder`, `B:sec7:aux-tuple`).
Every retirement is confirmed, with one correction to the record above (`B:cor:uniq`'s estimate is
the zero-data instance of Proposition 3.5). Its findings were then fixed:

* `app_wp_linear_base_stab` gained the conjunct that functions with which `TwoSourceStability`
  holds exist, as `app_wp_tau_wp` has, so the clause cannot hold vacuously;
* `rem_joint_admiss` no longer concludes the joint Borel measurability of §2.2 or Assumption 2.2,
  which no passage prints for the linear benchmark, and no longer takes the initial datum;
* `app_rank_floor` concludes only `μ⋆ > 0`, which the passage presupposes ("the branch with the
  larger available coercivity floor", the factors `μ⋆⁻¹`); its former conjuncts `α > 0` read a
  sentence of `7bff188a` that is no longer printed, and follow from `μ⋆ > 0` where `min{α, β₂}`
  is the floor;
* `ass_G` is no longer a clause of `B:app:rank-closure`, whose injectivities `app_rank_cases`
  states; the two markers that recorded readings of that entry are archived;
* three clause names still carried numbers of `7bff188a` (`Lemma A.1` for the dichotomy, Remarks
  D.2 and D.4 for D.1) and are corrected; the notes of `B:app:wp`, `B:app:rank-floor`,
  `B:prop:lawbridge`, `B:sec8:Mmode`, `B:sec9:heldout-estimator` and `B:thm:discrete` were
  completed (the lines of App A.3 that named no clause, the factor `ε(2τ)^{-1/2}` of the M-mode
  increment, two line ranges, the proof regions of Theorem 4.1);
* the docstrings that still quoted `7bff188a` or described the deleted Table 10 were requoted.

### Readings at `0f005307`

Eight independent readings (`claude-auditor`) read the 107 declarations whose passages, clauses or
statements changed (100 statements and 7 definitions) beside every passage of `0f005307` that
names them; their entries are in `rereads.md` and `definitions.md` (sections "Readings at
`0f005307`" and "Definitions read at `0f005307`"). Every verdict was faithful or faithful with
representation choices except the following, each fixed and read again:

* **Appendix A.3(ii), the scalar map — refuted as printed.** "Under that condition it also leaves
  `[0, K_P]` invariant" (`appendices.tex` 444–445) is false at `β₁ = 0 < β₂`, where `K_P =
  (1 + β₂T)‖G‖` and the map is `x ↦ x + β₂τσ_k`; the justification "the map lying below the
  identity above its fixed point `√(β₂/β₁)`" presupposes `β₁ > 0`. The printed sentence is
  `app_wp_scalar_map_printed`, refuted by `not_app_wp_scalar_map_printed` (`β₂ = σ = ‖G‖ = T = 1`,
  `N = 1`: the map sends `K_P = 2` to `3`); the corrected statement `app_wp_scalar_map` (the map
  leaves `[0, K]` invariant for every `K ≥ 0` with `β₂ ≤ β₁K²`, `K_P` among them when `β₁ > 0`)
  stands beside it, and at `β₁ = 0` the bound `K_P` holds by summation (`app_wp_scalar_riccati`).
  The bound of the recursion and the existence argument are unaffected.
* **Proposition C.2 — narrower, restated.** `prop_lawbridge` assumed the Lipschitz bounds of
  Assumption 2.3 at the nodes and at the terminal time, which the proposition does not print
  ("Let Assumption C.1 hold"). It now assumes, beside Assumption C.1 and the joint Borel
  measurability of §2.2, only that the coefficients are square integrable along the candidate at
  its own laws: the finiteness of `Eπ` that the printed square roots presuppose. Proved with the
  same constant (`APosteriori/HVecPlugInBridgeMemLp.lean`); the witness derives the square
  integrability at the benchmark from its Lipschitz bounds.
* **Remark D.1 — narrower, restated.** `rem_direct_benchmark_mono` and `rem_joint_admiss` assumed
  `c̄ ≥ 0`, which the remark does not print (only the positive diagonal entries `β₁ > 0`,
  `β₂ + c̄ > 0` and the determinant condition) and the proofs do not use; it is dropped. `Ḡ ≥ 0`
  stays: `α = 1` needs it, which the remark does not state (every reported `Ḡ` is positive).
* **Remark 3.2 — restated and completed.** Read with "the representatives fixed in Convention
  3.1" as representatives with the node inequalities, `rem_nodewise_choices_scheme` now asks that
  both choices satisfy Convention 3.1 on the grid where their schemes differ (the linear benchmark
  and its redefinition by the linear representatives at `T/2`); "all discrete constants and mesh
  restrictions then use `L̂` in place of `L`", which no clause stated, is the new
  `rem_nodewise_redefined_hypotheses` (`APosteriori/RedefineHypotheses.lean`).
* **Appendix A.3(ii), the base case.** `app_wp_linear_base_stab` now states that `E₀` is well
  posed on every grid, as "Moreover `E₀` is well-posed with an arbitrary square-integrable adapted
  source" (lines 455–456) prints, and the bound below `τ*_stab`.

Passages the readings found covered by no clause are recorded in the notes: the sampled form of
the matched-scaling sentence (`B:ssec:matched`, read at the population level), the
Kunita–Watanabe decomposition the scheme defines (`B:sec3:kw-unique`), the completeness of the
cosine system and the mark dependence of the exact integrand (`B:ssec:contmark`), the covariance
of the replaced small jumps (`B:ssec:infmark`), the steps of App A.3 (lines 397–403, 449–450,
457–503), `c_G = 1` at the identity (`B:app:inv-admiss`) and the estimation by empirical means
(`B:rem:lawplugin`). Docstrings that misdescribed their terms or quoted `7bff188a` were corrected.

## Re-pin to `3abc637a`

Author: `claude-author`, the session that keeps the inventory; this records changes of region,
clause, entry and scope note, not a review. Manuscript: revision `3abc637a`, sources in
`manuscript/paper/` (the `paper/` tree of the manuscript repository at that commit, as committed,
without `.latexmkrc`). The revision tightens §§1–3: definitions and remarks are reworded, the index
ranges of every grid sum and maximum are written out (the conventions `Σᵢ`, `maxᵢ` of the §3
preamble are deleted), Definition 3.3 no longer prints the conditional increment identities, several
sentences are deleted (the Bochner reading of conditional expectations, the role of Convention 3.1
at the end of §2.1, the progressive measurability of the coefficient evaluations, the paragraph
after Assumption 2.5 comparing it with [RSZ], the Kunita–Watanabe reading of (3.2)), §§3.1 and 3.2
merge into §3.1 "Discrete stability and well-posedness", §3.3 becomes §3.2, and Definition 3.7 is
renamed "A posteriori estimator". The abstract and §1 are reworded. No statement or equation is
renumbered (the two `.aux` files agree on every number).

**What moved.** MachineChecked 0.1.20's `inventory repin`, run from `0f005307` to `3abc637a`,
classed the 152 entries: 23 unchanged, 66 moved, 38 changed and 25 not found. The unchanged and
moved pins took the new revision with their digests; the line references of their notes were
mapped through the unchanged blocks of the diff, and the four that fell in changed blocks
(`B:thm:wp`, `B:ass:integ`, `B:ass:reg`, `B:sec3:Dpi-norm`) were set by hand. The 63 changed or
unlocated entries were read beside the new text: 61 are pinned at `3abc637a` with their notes
rewritten where the passage changed, and two are retired.

**Retired.**

* `B:sec2:rsz-reduction`: the paragraph after Assumption 2.5 (the reduction to [RSZ, H.1(1)]
  without jumps, `U`-dissipative `h` on the `β₁ > 0` branch, additive jump coefficients on the
  `G`-injective branch) is deleted. `sec2_additive_branch` and `sec2_nojump_pairing` are removed
  with their proofs and witness.
* `B:sec3:kw-unique`: the sentence "In (3.2), `(Z^π_i, U^π_i, ΔM^π_i)` is the unique
  Kunita–Watanabe decomposition of `ΔY^π_i + fᵢτ`, by Lemma 3.4" is deleted. `sec3_kw_unique` is
  removed with its proof and witness; the uniqueness of the decomposition remains part of
  `lem_kw` (Lemma 3.4).

**Clauses removed.**

* `def_incr_identities` (`B:def:incr-adm`): Definition 3.3, now "Admissible orthogonal
  martingales", no longer prints the five increment identities; the proofs cite "the conditional
  centring and isometries" of the driving increments instead. The entry is a definition, with
  `gridDW`, `gridJump`, `IsAdmissibleIncr` and `IsAdmissible`; `PaperSpec/Sec3Increments` and
  `Acceptance/Sec3Increments` are deleted.
* `sec2_progressive` (`B:sec2:progressive`): the §2.3 sentence on the progressive measurability of
  the evaluations of `b, σ, f` is deleted. The predictability of `h` along `(Θ⁻_s, μ⁻_s)` is now the
  end of the §2.2 sentence that fixes the representative of `h` (lines 181–182), which the entry
  pins, with `sec2_predictable_jump` alone.
* `rem_nodewise_choices_scheme` (`B:rem:nodewise`): "Changing representatives on the exceptional
  set leaves the continuous model unchanged but may change the Euler scheme" is now "This
  modification leaves the continuous model unchanged but fixes the pointwise coefficients used by
  the Euler scheme", which asserts no possible change of the scheme.
* `rem_joint_admiss`, `app_inventory_admissible`, `sec8_fulllaw_admiss`, `sec8_sine_admiss`,
  `sec8_nonlinmean_admiss` (`B:conv:nodewise`): the last sentence of Convention 3.1 now reads "the
  conditions hold for every `t ∈ [0, T]`", the conditions being the Lipschitz and monotonicity
  inequalities, which the five clauses ending in `_every_t` state; the admissibility clauses were
  held for the reading "the hypotheses hold" and remain clauses of `B:ass:offdiag`.

**Kept, with the passage requoted.** `conv_nodewise_not_implied` reads "This is needed because the
corresponding assumptions hold only dt-a.e."; the four state-law clauses of `B:subsec:fulllaw` read
"State-law dependence is recovered by restricting the interior law argument to `Law(X_s)`, with
the corresponding Wasserstein terms taken on `P₂(ℝⁿ)`" ("every result below then holds" is no
longer printed); `prop_pert` and `thm_wp` in `B:intro:contributions` read "We also establish
discrete perturbation stability and well-posedness of the Euler scheme"; `sec8_infmark_completion`
reads "the completed increments are conditionally centred, orthogonal to `ΔWᵢ`, and satisfy the
compensated-Poisson isometry with respect to the full Lévy measure", which is what it states, and
the clause names of `B:sec9:second-moments` cite the compensated-Poisson isometry for the
isometry of Definition 3.3.

**Regions.** `B:sec2:coefficients` is lines 153–180 (the state space with its norms, the five
maps, joint Borel measurability, the representative of `h`); `B:sec2:progressive` is lines 181–182
up to "process." (column 9); `B:subsec:fulllaw` runs from "State-law" (line 182, column 10) to
line 183. `B:eq:pfwd` and `B:eq:pbwd` pin the perturbed discrete solution (lines 446–465), which
now precedes (3.3)–(3.4); `B:eq:dfwd` and `B:eq:dbwd` the shortened preamble of §3 (lines
313–335); `B:sec3:wp-proof` the two-sentence proof of Theorem 3.6 (lines 496–497). Every other
region is the old one at its new lines.

**Other files.** The revision is named `3abc637a` in `README.md`, `acceptance/README.md`,
`machinechecked.toml`, `formalization.yaml`, `tools/acceptance.py` and the module docstrings.
Docstrings that quoted a changed sentence are requoted (Convention 3.1, Remark 3.2, the state-law
case, §§6.1.5, 6.2.3 and 7.1.6, Remark 6.1), `§3.3` is `§3.2`, the estimator of Definition 3.7 is
"the a posteriori estimator", and `Def33` is retitled "Admissible orthogonal martingales".

**New entries.** `B:sec3:M-energy` (body.tex lines 410–413, "For `M ∈ M²(π; ℝᵐ)`,
`max_{0≤i≤N} E|Mᵢ|² = E|M_N|²`") is `sec3_martingale_energy`, so `B:sec3:Spi` is now lines 391–409;
`B:app:exact-eff-shifts` (appendices.tex lines 959–963, the values of `A` for a constant Brownian
shift and a constant-in-mark jump shift) is `app_exact_eff_shifts`, so `B:app:exact-eff-proof` is
now lines 934–958.

### Scope review of the re-pin

An independent check (`claude-auditor`) read blind the 27 entries whose scope, clauses or region
changed or whose wording changed what is asserted, and the 34 whose wording changed only, then
compared them with the recorded scope, note and clauses, and read the two retirements and the
removed clauses against `3abc637a` and `0f005307`. Of the differences between its blind decisions
and the record, seven were recorded right, three both defensible (`B:conv:nodewise`'s second
sentence, and the scope labels of `B:abstract` and `B:intro:contributions`) and two blind right
(the two assertions without a clause below). Every retirement and removed clause is confirmed. Its
findings were fixed:

* the last sentence of the discrete solution space and the values of `A` for the two shifts of
  Appendix D.1 had no clause; they are the new entries above;
* at `3abc637a` the abstract and §1 no longer say that the candidate's orthogonal martingale is
  admissible, and read so the equivalence is false; the notes of `B:eq:Dpi`, `B:abstract`,
  `B:intro:equiv` and `B:eq:intro-equiv` record it, the missing qualifier is reported to the
  manuscript's author, and after the readings the printed claim is refuted (below);
* the notes of `B:app:wp` carried two line ranges of `0f005307`, and those of `B:conv:nodewise` and
  `B:eq:Dpi` say what the clauses read for the necessity of Convention 3.1 and for "the
  orthogonal-martingale term of the discrete Kunita–Watanabe decomposition" (lines 31–32).

### Readings at `3abc637a`

Eleven independent readings (`claude-auditor`) read the 113 declarations whose passages, clauses or
statements changed (71 statements and 42 definitions) beside every passage of `3abc637a` that names
them; their entries are in `rereads.md` and `definitions.md` (sections "Readings at `3abc637a`" and
"Definitions read at `3abc637a`"). The first round's findings changed the following, each read
again in a second round and found faithful:

* **The abstract and §1 — refuted as printed.** The abstract states the equivalence of `Eπ` and
  `Dπ` "for a square-integrable adapted grid approximation", and §1 states (1.4) and its efficiency
  half for "a square-integrable adapted candidate". Read so, both fail: the tuple with the states
  and integrands of the exact discrete solution and its martingale moved by one at the first
  interior node is square integrable and adapted, has `Dπ = 0` ((1.2) reads the martingale at the
  last node only) and `Eπ ≥ 1`. `thm_discrete_printed` (the equivalence on fine grids) and
  `thm_eff_printed` (the efficiency half on every grid at which Convention 3.1 holds, under the
  hypotheses of Theorem 4.1, §1 lifting only the mesh restriction) state the claims in their
  weakest form, with constants that may depend on the model, the grid and the exact solution, over
  the tuples with the states and integrands of a candidate and a square-integrable adapted process
  in place of its martingale (`resYWith`, `epiWith`, `dpiWith`); they are refuted at the benchmark
  of Theorem 4.1 (`not_thm_discrete_printed`, `not_thm_eff_printed`). `thm_discrete` and
  `thm_eff`, for the candidates of `𝒮_π` that §3.2 fixes, are their corrections in `B:abstract`,
  `B:intro:equiv` and `B:eq:intro-equiv`. The abstract's continuous-time sentence is read for the
  candidates of `𝒮_π` (`thm_cont`, `rem_cont_rate`); over the printed class it fails with the
  discrete estimate, since the continuous-time error (5.1) also reads the martingale at the last
  node only, which the note of `B:abstract` records and no clause states.
* **Lemma A.1 — narrower, restated.** `lem_contstep` took its threshold and constant as
  existential, while the lemma takes `K⋆_stab` from Proposition 3.5 at the constants `L'`, `α_*` of
  step (i), and stated the continuation for all initial data at once. It is now stated for every
  threshold and constant with which Proposition 3.5 holds in its two-source form
  (`TwoSourceStability`): below `τ*_stab`, every level `E_λ` satisfies the estimate of Proposition
  3.5 with `K⋆_stab² = C_stab(L', …, α_*, …)`, initial-value term included, and well-posedness at a
  datum (`GridWPAt`) passes from `E_λ` to `E_{λ+c}` for every `c ≤ 1 − λ` with
  `2K⋆_stab L_hom c ≤ 1`. It now also covers lines 386–387 and 401–405 of Appendix A.3.
* **Lemma 3.4 — stronger, restated.** `lem_kw` also stated that the weak formula determines `U`,
  which `3abc637a` no longer prints ("Here `Z` is explicit and `U` characterised weakly" is
  deleted); the conjunct is dropped, with the lemma that proved it.
* **Definition 3.3 — broader, restated.** `IsAdmissible` and `IsAdmissibleIncr` held of processes
  and increments outside the domain of the definition (not adapted, or not square integrable); the
  process is now asked to be square integrable and adapted, and an increment square integrable and
  `ℱ_{t_{i+1}}`-measurable.
* **Smaller changes.** `sec2_predictable_jump` also states that `Θ⁻` is predictable, the other
  premise of "evaluation along `(Θ⁻_s, μ⁻_s)` yields a predictable process";
  `conv_nodewise_not_implied` now fails Convention 3.1 for every coupling matrix and all constants;
  `rem_joint_admiss_every_t` drops `c̄ ≥ 0`, which nothing prints; `B:sec3:M-energy` has its own
  witness, a candidate whose martingale has positive terminal energy; clause names of
  `B:subsec:fulllaw` and `B:sec2:progressive`, the notes of `B:ssec:infmark` (the completion is
  independent of the simulated marks above the cutoff as well), `B:prop:pert`,
  `B:sec2:coefficients` and `B:intro:contributions`, line references the translation of the notes
  had missed, and the docstrings the readings flagged are corrected. `Convention31` is read again
  against the convention as `3abc637a` prints it.

Precision points of the manuscript found by the readings (the norm of `ℋ` is no longer printed;
Proposition 3.5 does not cite Convention 3.1; the completion's independence from the simulated
marks; the undefined `ε`, `ζ` of the exact shifts) are reported to the manuscript's author; the
notes record how the clauses read them.

## Re-pin to `8d96ee2b` and the adversarial audit

Author: `claude-author`, the session that keeps the inventory; this records changes of region,
clause, entry and scope note, not a review. Manuscript: revision `8d96ee2b`, sources in
`manuscript/paper/`. The revision prints the qualifier "with an admissible orthogonal-martingale
component" in the abstract and §1, prints the Hilbert norm of `ℋ` (§2.2) and Convention 3.1 in the
statement of Proposition 3.5, restricts the invariance of `[0, K_P]` of the scalar Riccati map to
`β₁ > 0`, rewrites the proof of Theorem 5.6 around (5.7) and (5.8), quantifies the threshold of
Proposition 5.5, displays the four benchmark regimes of §6.1.1, prints the shifts of Appendix D.1
with a real constant `ε` and the independence of the Gaussian completion from the simulated marks.

**What moved.** MachineChecked 0.1.21's `inventory repin`, run from `3abc637a` to `8d96ee2b`,
classed the 152 entries: 45 unchanged, 78 moved, 16 changed, 12 not found and one removed. The
unchanged and moved pins took the new revision with their digests and the line references of their
notes were mapped through the unchanged blocks of the diff; the 28 changed or unlocated entries were
read beside the new text: 26 are pinned at `8d96ee2b` with their notes rewritten where the passage
changed, and two are retired.

**Retired.** `B:sec3:solver-laws` (the sentence on the laws of solver candidates is no longer
printed in §3; its content is in §6.2, `B:sec:deepsolver` and `B:sec3:zero-M-scoring`) and
`B:eq:contupper` (the label is gone; the two bounds are the ends of the chains at lines 865–874,
in the proof-step `B:sec7:proof-upper`). New: `B:eq:projDpi`, the triangle inequalities (5.8)
(proof-step).

**Clauses removed.** `thm_discrete_printed` and `thm_eff_printed` with their refutations: the
abstract (lines 22–23) and §1 (lines 37–38) now print the qualifier, so `thm_discrete` and `thm_eff`
state the printed claim and are originals. `app_wp_scalar_map_printed` with its refutation:
appendices.tex 444–450 now restrict the invariance to `β₁ > 0` and treat `β₁ = 0` apart. The
`corrects` fields of the remaining clauses of these entries are removed. `app_exact_eff_shifts` is
restated at the printed `ε`.

**The adversarial audit.** Eight `claude-auditor` sessions read every statement with the
instruction to find a defect in each. No statement was found unfaithful; the narrower statements,
statements of the wrong object and coverage gaps they found are restated or added:
`rem_cont_rate` (on an explicit range of grids, the constant fixed by the rate bounds),
`sec8_riccati_centred` (on every grid), `rem_lawplugin` (for every constant of Proposition C.2 and
of Theorem 4.1), `rem_direct_benchmark_mono` (the printed entry `−|ā|√c_G/2`),
`app_inventory_admissible` (Assumption 2.4), `app_inventory_beta1_forced` (either noise channel),
`tab_certcard_rank_geometry` (`β₂ > 0`, `Ḡ > 0`), `sec3_orthogonal_witness` (an unprinted
conjunct dropped), `sec8_contmark_reference` (the integrand depends on the mark),
`sec8_contmark_single_mark` (every mark measure with `L²(ν)` of dimension at most one),
`sec9_matched_scaling` (the identity for the Monte Carlo estimates on shared paths under the
control-variate law input, with the definitions `PathCand`), `sec9_nig_second_moments`
(conditionally on the node σ-algebra); new clauses `sec8_nig_fields`, `sec9_inftrap_factor` (new
entries `B:sec9:inftrap` and `B:macros:inftrap`) and the new entry `B:sec9:candlaw-gap`;
`sec8_riccati_affine` attached to `B:ssec:nigmark`, `rem_exact_effectivity_ratio_corr` to
`B:ssec:matched`; the definition entry `B:sec3:zero-M-scoring` re-pinned to the plug-in estimator
(`HVecCand.EpiPlug`, `HVecCand.resYAt`). The scope notes record what the clauses take beyond or
short of the printed text: the hypotheses the abstract and §1 leave to the theorems; the range
`d ≥ 1` of the predictable representation property and of the continuous well-posedness; the tuples
of Lemma A.1 against the solution class (an issue of this repository); the noise condition of the
sine benchmark; the presupposed exact discrete solution; the rank-case matrices kept in the
reproduction guide.

### Scope review

Two independent checks (`claude-auditor`) read blind the 53 entries whose scope, clauses, region or
note changed in substance and checked the line references of the 84 whose notes changed only in
their line numbers, then compared them with the record and read the retirements and removed clauses
against `8d96ee2b` and `3abc637a`. No recorded scope needed changing; every retirement and removed
clause is confirmed. Their findings were fixed:

* the effectivity-ratio inflation of §7.1.6 is `sec8_infmark_truncated_scoring`, attached to
  `B:sec9:inftrap`; the sub-η covariance of §6.1.5 is `sec8_contmark_isometry` at the profile
  restricted to `(0, η]`, attached to `B:ssec:infmark`;
* `sec9_matched_M_only` measured the initial residual against the exact solution's `X₀`; it now
  measures it against `ξ₀`, as Definition 3.7 does;
* Remark 6.1's "For covariance-completed increments it applies within the feature span on which the
  increment isometries hold" had no clause; it is `rem_exact_effectivity_completed`, for drivers
  whose isometries hold on a subspace `V` of `L²(ν)`, with the definitions
  `HVecTuple.FollowsScalarBench` and `HVecCand.scalarBenchEpi`;
* "increasing on `[0, ∞)` precisely when `β₁β₂τ²σ_k² ≤ 1`" (appendices.tex 444–446) is false with
  "increasing" read strictly, as the paper's use of "nondecreasing" for the weak notion suggests:
  `app_wp_scalar_map_strict_printed` is refuted, `app_wp_scalar_map` (monotone) is its correction,
  and the fixed point of the map is `app_wp_scalar_fixed`;
* `prop_pert` is attached to `B:abstract` ("reliability follows from a discrete stability
  estimate"), `thm_eff` to `B:eq:intro-equiv`; the notes of the abstract and §1 name the hypotheses
  the summaries leave to the theorems and the presupposed exact solution; `B:sec5:rate-condition`
  and `B:sec7:proof-upper` are retitled, `B:sec8:nonlinear-mean-numerics` starts after the formal
  first sentence of line 1350, and the line references and quotations the reviews flagged are
  corrected.

### Readings at `8d96ee2b`

Eleven independent readings (`claude-auditor`) in five rounds read the declarations whose
passages, clauses or statements changed, beside every passage of `8d96ee2b` that names them; their
entries are in `rereads.md` and `definitions.md` (sections "Readings at `8d96ee2b`" and
"Definitions read at `8d96ee2b`"). Their findings changed the following, each read again:

* **§6.1.5 and §7.1.6 — refuted as printed.** The Gaussian completion is printed "independent across
  cells, of `ΔW` and of the simulated marks `e > η`"; its conditional centring and its conditional
  isometry need independence from the node σ-algebra, which carries the initial σ-algebra. Read with
  the printed independences at the printed `Λ = 1`, `T = 1` and `N ∈ {20, 40, 80}`, with `d = 1` of
  the scalar benchmark, for every `η`, over the paper's driver of intensity `ν_∞`, its compensated
  large-jump feature increments, its Brownian increment and the node σ-algebra of the enlarged
  filtration, with the Gaussian increments independent of the whole driver (more than printed), the
  sentence of §6.1.5 is `sec8_infmark_completion_printed`, refuted by
  `not_sec8_infmark_completion_printed` at `N = 20` and `η = 10⁻³` with the initial σ-algebra
  generated by the first cell's Gaussian increment: the completed increment of `q₀` has the
  conditional mean `(G₀)₀`. The "required second moments" of §7.1.6 are
  `sec9_infmark_second_moments_printed`, the conditional isometry alone, refuted by
  `not_sec9_infmark_second_moments_printed` at the same instance: the conditional second moment of
  that increment is `τ(Λ − Σ(η)₀₀) + (G₀)₀²`, which is not constant. `sec8_infmark_completion`, with
  the joint independence that fresh draws have, is the correction in `B:ssec:infmark` and
  `B:sec9:second-moments`. Two earlier refutations were replaced: one over arbitrary increments
  refuted a statement stronger than the sentence, and one over every `Λ`, `d` and grid did not
  record the failure at the printed values in its type.
* **Appendix A.3 — refuted as printed** (above).
* **§2.1 and §5 — open.** `sec2_prp_enlargement` and `sec6_continuous_wellposed` assume `d ≥ 1`, the
  range of the results they cite, while §2.1 prints no range for `d` and §3 writes "For `d ≥ 1`";
  `sec2_prp_every_d` and `sec6_continuous_wellposed_every_d` state the two sentences for every `d`,
  the pure-jump case included, and are open until the range is settled.
* **Smaller changes.** `tab_certcard_scalar` states "Every reported setting has `β₂ > 0` and
  `Ḡ > 0`" for the scalar sweeps; the pilot statistics of §6.2 determine the plug-in coefficients
  (`sec8_split_statistics`); markers that named a claim whose passage was not read beside the
  statement were withdrawn and read again; docstrings and notes the readings flagged are corrected.

Precision points of the manuscript found by the audit and the readings (Assumption 5.4, the
countably generated mark space and Assumption 2.2 in the summaries; the range of `d`; the
independence of the Gaussian completion; the noise of the sine benchmark; "increasing" and the
affine benchmarks of Proposition 6.2) are reported to the manuscript's author; the notes record how
the clauses read them.

## Re-pin to `4fe69c21`

Author: `claude-author`, the session that keeps the inventory; this records changes of region,
clause, entry and scope note, not a review. Manuscript: revision `4fe69c21`, sources in
`manuscript/paper/`. The revision prints the range `d ≥ 1` in §2.1, the independence of each cell's
Gaussian completion from `ℱ_{tᵢ}` jointly with that cell's `ΔWᵢ` and simulated marks (§6.1.5),
"nondecreasing" for the scalar map of Appendix A.3, that the weak identity of Lemma 3.4 determines
`U`, Sylvester's criterion and the constant `L_μ` in Remark D.1, the Schur complement in Remark
D.2 and the data of the sine benchmark (§6.1.3). The subsection "Nonzero orthogonal martingale" of
`8d96ee2b` (§7.1.5) is merged into §7.1.1, so §7.1.6 and §7.1.7 of `8d96ee2b` are §7.1.5 and
§7.1.6.

**What moved.** MachineChecked 0.1.21's `inventory repin`, run from `8d96ee2b` to `4fe69c21`,
classed the 154 entries: 46 unchanged, 67 moved, 18 changed and 23 not found. The unchanged and
moved pins took the new revision with the line references of their notes; references into another
file were mapped through the unchanged blocks of that file's diff, and the few that fell in changed
blocks were placed by hand. The numbers of the renumbered subsections were changed in the moved
entries. The 41 changed or unlocated entries were read beside the new text and decided (regions,
scopes, notes, clauses); `B:sec:contres`, moved, was decided with them because its open clause
rested on the range of `d`.

**Clauses removed.**

* `sec2_prp_every_d` (`B:sec2:prp-enlargement`) and `sec6_continuous_wellposed_every_d`
  (`B:sec:contres`), open: §2.1 prints "a d-dimensional Brownian motion W, d ≥ 1" (body.tex 128),
  so the clauses with `d ≥ 1` state the sentences at the printed strength.
* `sec8_infmark_completion_printed` and its refutation (`B:ssec:infmark`): §6.1.5 prints the joint
  independence (body.tex 1157–1163), and `sec8_infmark_completion` is the original clause.
* `B:sec9:second-moments`: §7.1.5 prints only that the agreement of the two studies "is consistent
  with both constructions preserving the conditional second moments that the estimator uses on the
  scored feature span" (body.tex 1606–1608), so the entry is empirical and its four clauses leave
  it; `sec9_second_moments` moves to `B:ssec:infmark`; the refuted
  `sec9_infmark_second_moments_printed` and `sec9_nig_second_moments`, asserted nowhere at this
  revision, are deleted with their modules.
* `app_wp_scalar_map_strict_printed` and its refutation (`B:app:wp`): Appendix A.3 prints
  "nondecreasing" (appendices.tex 439), and `app_wp_scalar_map` is the original clause.
* `sec8_fine_reference` leaves `B:sec9:fine-reference-error`, which no longer prints the order
  (expository), and stays in `B:sec8:fine-reference`.
* `sec8_split_forward`, `prop_lawbridge` and `thm_discrete` leave `B:sec9:pilot-forward` and
  `B:sec9:candlaw-gap`: their sentences are deleted, the facts are printed in §6.2 (body.tex
  1262–1270, `B:sec:deepsolver`), and the new text in their regions reports measurements.
* `rem_cont_rate` leaves `B:sec5:rate-condition`, none of whose sentences it states; it is a
  clause of `B:thm:cont`.

**Restated at the new text.** `lem_kw` (the weak identity determines `U`),
`rem_direct_benchmark_mono` (Sylvester's criterion with no diagonal hypothesis), `rem_joint_admiss`
(Assumption C.1 with the printed `L_μ`), `rem_fulllaw_dissipation_schur` (the displayed Schur
complement, `β₂ > 0` inside the criterion).

**New.** The clause `sec8_sine_printed_data` (`B:ssec:sine`, `B:macros:sine`,
`B:sec9:sine-effectivity`); the entries `B:macros:sine` (figs/aposteriori_sine.tex 5–10) and
`B:sec9:sine-effectivity` (§7.1.1, body.tex 1479–1482). The clauses the reviews below added.

### Scope review

Two independent checks (`claude-auditor`) read blind the entries whose scope, clauses, region or
note changed in substance, checked the line references of those whose notes changed only in their
line numbers, then compared them with the record and read the removed clauses against `4fe69c21`
and `8d96ee2b`. A third read again, blind, the twenty entries that the first two led to change,
and two more read the seven entries changed after it (one with the third round of readings).
Every removed clause is confirmed, and every scope decision of the inventory is reviewed at its
current note. Their findings, with those of the readings below, were fixed:

* sentences that no clause stated now have clauses:
  - "so the direct jump contributions to the estimator retain their second moments" (§6.1.5) is
    `sec8_infmark_completion_cumulative`, the cellwise completion summed over any set of cells,
    and `sec8_infmark_completed_drivers`, the completed increments with the Brownian ones as a
    driver family on `ℝ ⊕₂ V_J`, which with `rem_exact_effectivity_completed` also gives Remark
    6.1's identity for the completed drive; both are witnessed on `N = 20` cells, the coarsest
    of the study's grids, with a fresh Gaussian draw per cell;
  - "For λ = 1, the mean falls from 0.75 to approximately 0.174, and the added driver term remains
    above 0.3" (§6.2.2) is `sec8_nonlinmean_numerics` on the grid `N = 40`, "approximately" read
    as agreement to the three printed decimals; `B:sec8:nonlinear-mean-numerics` is formal;
  - (A.10) is `app_wp_hom_source_lip`; `B:eq:hom-source-lip` is formal;
  - Assumption 2.3, Assumption C.1 and `ω ≡ 0` for the linear benchmark, which Remark D.1 prints
    with no monotonicity hypothesis, are `rem_joint_admiss_lipschitz` (`β₁, β₂ ≥ 0`, the range in
    which the printed `L` is a Lipschitz constant); it also covers the linear benchmarks in the
    last sentence of Assumption C.1;
  - "E|M^π_N|² = 1.7×10⁻⁴ at N = 80" (§7.1.1) is `sec8_sine_M_mass` at the printed data of
    §6.1.3, "1.7×10⁻⁴" read as agreement to its two printed significant digits (the exact value
    is 1.7355×10⁻⁴); the macro value is pinned in the new entry `B:macros:sine-mass`;
* `rem_cont_rate` leaves `B:sec5:rate-condition` (above);
* clause names and notes that said more than their statements were narrowed
  (`rem_lawplugin_sample_split`, the singular-value steps of Appendix A.3, `sec8_contmark_isometry`
  in `B:ssec:infmark`, the range of `sec8_fine_reference`, the eigenvalue formula of the inverted
  block of Appendix A.3, a step), and the line references and quotations the checks flagged were
  corrected; the reproduction-guide references name `4fe69c21`, at which
  the guide's table is at lines 140–146.

Differences judged both defensible and left as recorded: the steps of Remark D.1, Remark C.3 and
Appendix A.3 that no clause states; `B:sec5:rate-condition` formal through `prop_benchreg_moduli`;
`B:sec9:sine-effectivity` formal.

### Readings at `4fe69c21`

Eight independent readings (`claude-auditor`) in three rounds read the declarations whose
passages, clauses or statements changed, and the new ones, beside every passage of `4fe69c21` that
names them; their entries are in `rereads.md` and `definitions.md` (sections "Readings at
`4fe69c21`" and "Definitions read at `4fe69c21`"). Every reading is faithful. Besides the clauses
above, their findings changed docstrings that did not match their terms or cited a table by its
number at `8d96ee2b` (the parameters of §6.1.2 cited as "Table 5"; the inventory admissibility,
pairing, reported-constants and no-adjoint statements; the module docstrings of the sine,
matched-error and second-moment statements; the grid of the completion witnesses), and five
markers of earlier revisions that named a passage no longer using their statement are retired.

Reading choices kept and recorded in the notes: the eigenvalue floors of Remark D.1 ("the
eigenvalue floors λ_min(M) are 0.95, 1.95, 0.25") are read as two-decimal lower bounds, as Remark
D.2 prints for its floor; read as equalities they would be false (λ_min(M) = β + (1 − √2)/10).
"whose empirical means estimate Eπ^plug(ϱ^A)" (Remark C.3) is protocol. "own-law scoring may
additionally introduce a forward-residual contribution" (body.tex 1798–1799) is a possibility that
no clause states. The rank-case matrices of §7.1.2 come from the paper's code and reproduction
guide.

The qualifier "in these experiments" lost at §7.2.5 and the wording of the floors of Remark D.1
are reported to the manuscript's author.

## Re-pin to `3d0a2127`

Author: `claude-author`, the session that keeps the inventory; this records changes of region,
clause, entry and scope note, not a review. Manuscript: revision `3d0a2127`, sources in
`manuscript/paper/` (the `paper/` tree at that revision without .latexmkrc, as before). The
revision gives the assumptions their own counter, printed (A1)–(A6) (Assumptions 2.2–2.5, 5.4
and C.1 of `4fe69c21`), so every later statement of §2 and §3 is renumbered; it moves the state
space into §2.1, changes the solution class 𝒮 from sup_t E|V_t|² to E sup_t |V_t|², deletes
Remarks 3.2 and 6.1 (their content is now prose after Convention 3.1, after (A5) and in Appendix
D.1), adds the two-perturbed-solutions clause of Proposition 3.4, drops "and the rank case" from
the constants of Proposition 3.4 and Theorem 4.1(ii), rewrites §6, adds the particle control
comparison with Proposition 6.2 and Remark 6.3 (§6.2.4), the state-nonlinear benchmark (§6.2.5),
Corollary C.2 and Appendix D.3, and freezes pilot statistics instead of a pilot law in §6.2.
`tools/extract_paper_claims.py` now reads the \newtheorem counters and \renewcommand{\the…},
and reproduces the printed numbers at both revisions (checked against the compiled .aux files).

**What moved.** MachineChecked 0.1.22's inventory repin, run from `4fe69c21` to `3d0a2127`
with --rewrite-notes, classed the 157 entries: 26 unchanged, 11 moved, 58 changed, 5 removed
and 57 not found. The unchanged and moved pins took the new revision with the moved line
references of their notes; the notes whose references fell in changed blocks (15) were corrected
by hand, and the two moved passages with column bounds were given the digests of their whole
lines. The other 115 entries were placed by reading the new text beside the old and pinned with
inventory rebound --repin (94 regions, 21 environments); all of them have new notes, and their
scope decisions are not reviewed. Printed numbers in notes, titles and clause names were mapped
from `4fe69c21` to `3d0a2127`, except where a note names an earlier revision.

**Retired** (5): `B:rem:nodewise` (Remark 3.2), `B:rem:exact-effectivity` (Remark 6.1), `B:tab:setup`
(Table 1 of `4fe69c21`), `B:eq:training-backward-bound` (the label of (6.1) is gone; the display is
unnumbered in `B:sec8:training-bound`) and `B:sec3:M-energy` (the sentence is not printed; the
norm (3.3) uses E|M_N|²). inventory retire --markers retired 23 readings and 73 markers of
passages that no longer use their declaration; the three dismissals of retired entries are removed.

**Clauses that leave the inventory** (their sentences are not printed): `sec2_reps_invariant`,
`sec3_martingale_energy`, `sec5_omega_holder_rate`, `sec8_fine_reference`,
`rem_lawplugin_no_dimension_free_rate`, `rem_nodewise_regular` (narrower than the new sentence
after (A5)), `app_inventory_admissible_every_t`, `sec8_fulllaw_admiss_every_t`,
`sec8_sine_admiss_every_t`, `sec8_nonlinmean_admiss_every_t`. Their Lean declarations are still
built; deleting them is left to the Lean phase.

**Clauses that move or leave one entry**: `rem_joint_admiss_every_t` to Remark D.1 ("Time
independence gives Convention 3.1 at every node"); the four surviving clauses of Remark 3.2 to the
new `B:sec3:exceptional-set`; `rem_exact_effectivity`, rem_exact_effectivity_ratio_corr and rem_exact_effectivity_driver to
`B:app:exact-eff-proof` (now formal), rem_exact_effectivity_completed and `sec8_infmark_completed_drivers` to
`B:app:exact-eff-shifts`, rem_exact_effectivity_base to `B:ssec:matched`; `prop_benchreg_continuous` and
`rem_omega_independent` to the new `B:sec6:benchreg-rate`; `prop_pert` and `rem_cont_rate` leave
`B:abstract`, `thm_eff` leaves `B:intro:equiv` and `B:eq:intro-equiv`, `sec8_contmark_isometry`
leaves `B:ssec:contmark`, `sec8_contmark_single_mark` leaves `B:sec9:offprofile`,
`prop_benchreg_moduli` leaves `B:sec5:rate-condition` (now literature). `B:sec5:omega-rate` is
part-of `B:ass:reg`, `B:sec8:fine-reference` expository, `B:intro:related` literature.

**New** (23): `B:prop:regret`, `B:rem:regret-order`, `B:cor:statbridge` (numbered environments);
`B:sec3:exceptional-set`, `B:sec5:time-regular-reps`, `B:sec6:benchreg-rate`,
`B:ssec:lqinv-particles`, `B:sec8:regret-consequences`, `B:ssec:snl`, `B:sec8:snl-reference`,
`B:sec9:regret-hypotheses`, `B:app:statbridge-benchmarks`, `B:macros:ictl`, `B:macros:settings`
(formal, with clauses whose propositions are not yet written, except the clauses they reuse);
`B:sec8:perturbation-protocol`, `B:sec8:regret-protocol` (expository); `B:app:regret`,
`B:app:statbridge-proof` (proof steps); and the displays (3.3), (3.6), (6.1), (6.2), (A.10)
(part-of their passages).

**Candidate refutations recorded in notes, not yet stated**: (1.4) for the square-integrable
adapted approximation of §1, which no longer carries the admissibility qualifier (`B:intro:equiv`,
`B:eq:intro-equiv`; the refutation of `3abc637a` applies); the sentence of Appendix D.3 that the S-
and P-maps preserve [0, Q_T + TQ] (`B:app:regret`, a proof step). Clauses whose propositions
are not yet written have spec null in claims.json, and the notes name the propositions to
restate.


## The scope decisions of the abstract, §1 and §2 at `aef0a71f`, reviewed

Reviewer: `claude-auditor`, a model of the same family as the author of the decisions. Manuscript:
revision `aef0a71f`, sources in `manuscript/paper/`. Each note was read sentence by sentence against
the vendored text; a decision marked not accepted stays recorded as unreviewed.

* `B:def:diag` (definition): **accepted**. Lines 207-221, the last sentence at 219-220 and the
  basis at 137-172 are right; the definition maps to `diagonalInputs`, and the "pairs in 𝒟_t"
  sentence is carried by the quantifiers of `LipInteriorAt`/`Mono27At`. No hidden claim.
* `B:ass:lip` (definition): **accepted**. Lines 253-264 and 171-172 right; both printed bounds
  (interior a.e. t, all pairs, P-a.s.; terminal) are `Assumption23`; nothing asserted.
* `B:ass:G` (formal): **accepted**. Lines 266-280 right; the "Then ..." bounds and the injective
  case are the clause `ass_G`; the standing "fixed G of full rank" is the hypothesis
  `G.rank = min m n` of the statements.
* `B:abstract` (formal): **accepted**. Every quoted sentence and line (18-32) checked; clauses
  `thm_discrete`, `thm_cont`, `thm_eff` cover the theorem sentences, the descriptions of the
  setting and the experiments are rightly not clauses. The inventory-regret sentence (31-32) is a
  clause with `spec: null` (Proposition 6.2(ii)), noted and open. The entry's `title` is stale
  (it still mentions σ-finite intensity and solver candidates scored with estimated laws); the
  scope note is current.
* `B:intro:opening` (formal): **accepted**. Lines 4-6, 7-9 right. Reading "a computed
  approximation" with the qualifier of Theorems 4.1/5.6 (𝒮_π) is defensible here, unlike line 38,
  because the opening defines no class; a computed approximation with `M̂ = 0` is in 𝒮_π.
* `B:intro:equiv` (formal): **accepted** as a scope decision. Lines 55-59, 38, 46 and (3.11)
  right; the two clauses (printed sentence refuted, Theorem 4.1 as correction) cover the
  sentence, and the literal reading is the right original clause. The defect is in the
  proposition of the refuted clause (no `0 < d`), recorded in AU1.md, not in the decision.
* `B:intro:related` (literature): **accepted**. Lines 63-100 and the quoted 94-96, 97-98, 98-100
  right. The remark that for [RSZ, Cor. 4.5] trajectories the estimator reduces to the terminal
  loss (77-79) is about cited work; no claim of this paper is hidden.
* `B:intro:contributions` (formal): **accepted**. Lines 104-124 and each sub-range checked;
  clauses `thm_discrete`, `thm_eff`, `thm_rel`, `prop_pert`, `thm_wp`, `thm_cont`, `rem_cont_rate`
  cover (A) and (B); the RSZ analogy is literature and (C) empirical except 122-123, a
  `spec: null` clause (Proposition 6.2(ii)), noted and open. The roadmap paragraph 126-132
  (incl. "Section 4 proves reliability by ...") lies in no entry; it is exposition, no claim.
* `B:sec2:basis` (definition): **accepted**. Lines 137-148, 150-172 and 20-22 right; the listed
  definitions carry the basis, H and W₂; the separability and PRP claims are split off to
  `B:sec2:prp-enlargement`, so nothing asserted is left unstated.
* `B:sec2:prp-enlargement` (formal): **accepted**. Lines 138, 141, 146-147 right; the clause
  covers both asserted sentences. The note repeats its history twice ("At this revision ...",
  "At aef0a71f (lines 137-147) ..."); both describe the current text correctly.
* `B:sec2:reps` (literature): **accepted**. Lines 189-190 right; the sentence fixes
  representatives and cites their existence; no statement of the paper relies on the lemma's
  representatives (the coefficients are read along `lawP2 ∘ tupleAt`, predictability is a field).
* `B:sec2:coefficients` (definition): **accepted**. Lines 194-205, 155-172, 204 right; the
  current layout (alignedat, f beside b, h beside σ) checked; `Coeffs` and `JointBorel` cover it.
* `B:sec2:solution-class` (definition): **accepted**. Lines 174-187, 177, 182-186, 187 right;
  the three defs carry `𝒮` and the solution notion.
* `B:sec2:difference-notation` (definition): **accepted**. Lines 223-236 and 237-238 right; the
  terminal difference at the laws of the terminal states is `LipTerminal`/`Assumption25`. The
  entry's `title` still names the θ/Θ convention, which the note correctly says is not printed.
* `B:sec2:progressive` (part-of): **accepted**. Lines 20-22; the sentence is pinned in
  `B:eq:mvfbsdej`, whose note explains why the predictability of Θ⁻ is not a clause (cited
  Lemma A.1, Step 1; no statement uses it). The note is only the target id, which suffices.
* `B:sec2:single-null-set` (formal): **accepted**. Lines 237-238 right and quoted exactly; the
  clause states the order "a.e. t, all pairs" for (A2) and (A4), the only a.e. interior
  conditions. (The clause name says "admissible pair"; the text says "pair in 𝒟_t".)
* `B:eq:mvfbsdej` (definition): **accepted**. Lines 9-11, 20-22 right; the display maps to
  `ContinuousSolution`/`SolutionSEnl`, the notation to `tupleAt`, `leftLimProc`, `lawP2`.
* `B:eq:Dpi` (definition): **accepted**. Lines 29-30, 37-39, 41-48 right; (3.2) and Lemma 3.3
  are the printed numbers; `HVecCand.Dpi` and `dpiWith` cover 𝒮_π and the line-38 class.
* `B:eq:intro-epi` (definition): **accepted**. Lines 49-55 and the references (3.10), (3.11)
  right; `HVecCand.Epi`, `epiWith`, `resYWith` cover it.
* `B:eq:intro-equiv` (formal): **accepted**. Same sentence and clauses as `B:intro:equiv`; its
  note repeats that note's reading correctly. (It could equally be scoped `duplicate` of
  `B:intro:equiv`; keeping both formal is consistent.)
* `B:intro:prior-wp` (literature): **accepted**. Lines 24-27 right; statements about [LiMin] and
  [CWPpaper] plus a statement of purpose; the well-posedness used later is cited in §5.


## The scope decisions of §3 and §4 at `aef0a71f`, reviewed

Reviewer: `claude-auditor`, a model of the same family as the author of the decisions. Manuscript:
revision `aef0a71f`, sources in `manuscript/paper/`. Each note was read sentence by sentence against
the vendored text; a decision marked not accepted stays recorded as unreviewed.

* `B:conv:nodewise` — **accepted**. Lines 349–354, 350–352, 352–353, 356–372 and 320–347 match
  the text; the one clause is the sentence "This is needed because …", read non-trivially. The
  convention itself is a definition (`Convention31`) used by the discrete statements. Remark D.1
  does print time independence giving Convention 3.1 at every node (appendices.tex:1384); the
  benchmark sentence of 4fe69c21 is not in body.tex. The other benchmarks' clauses were not read.
* `B:def:incr-adm` — **accepted**. Lines 374–388, 375–384, 386–387 and the increments at 324–329
  are right; defs `gridDW`, `gridJump`, `IsAdmissibleIncr`, `IsAdmissible` cover the definition.
* `B:lem:kw` — **accepted**. Lines 411–438, 412–428, 429–437, 439 (Appendix A.1 is `B:app:kw` at
  this revision) and display (3.4) are right; `lem_kw` holds every printed assertion.
* `B:prop:pert` — **accepted**. Lines 485–500, 486–487, 488–498, 499 and the numbers (3.5)–(3.9),
  Appendix A.2 are right; two clauses cover the estimate and the two-solution sentence. Minor: the
  instance giving the first clause is `Θ₁ = Θπ` with zero source in the clause's own order (the
  note says `Θ₂`); `Dπ` is symmetric, so nothing changes.
* `B:def:Epi` — **accepted**. Lines 531–550 and (3.10)–(3.12) are right; `HVecCand.Epi` is the
  estimator.
* `B:thm:discrete` — **accepted**. Lines 559–588, 560–561, 563–572, 574–580, 583–587 and
  (4.1)–(4.3) are right; three clauses cover (i), (ii) and (4.3). Imprecise but harmless: "the
  proof (lines 589–748) consists of proof steps (B:sec5:channel-orth, B:sec5:aux-route)" — lines
  589–602 and 623–656 lie in neither (B:eq:Ceff covers 594–602); no claim is hidden there.
* `B:sec3:Spi` — **accepted**. Lines 390–409, 391–399, 400–404, 405–409 are right; the norm (3.3)
  has `E|M_N|²` and no sentence equating `max E|M_i|²` with it is printed.
* `B:sec:scheme` — **accepted**. Lines 441–445 are right; `formal` with one clause is right for
  the claim that the increment is nonzero and admissible.
* `B:sec3:perturbation-norm` — **accepted**. Lines 468–472, 472–479, 480–483 are right; `normSq`
  and `normSq + pζ` are (3.7) and (3.8).
* `B:sec3:candidate-evaluation` — **accepted**. Lines 516–529 are right; the defs cover the
  evaluation along the candidate at its own law.
* `B:sec3:exceptional-set` — **not accepted**. (1) Clause `rem_nodewise_redefined_hypotheses`
  states no printed claim: lines 356–372 say nothing of (A1)–(A4) for the redefined coefficients,
  and the sentence its docstring quotes ("The discrete constants and mesh restrictions then use
  L̂ in place of L") is not printed; the note itself leaves this to the review — drop the clause
  from the entry. (2) The note describes `rem_nodewise_choices_model` as "two jointly Borel
  systems agreeing off a null set of times have the same solutions … with a condition that does
  not depend on the coefficients", but the clause also assumes the origin values of (A1) and (A2)
  for `C`; the description should name those hypotheses. Line numbers are right.
* `B:sec5:channel-orth` — **accepted**. Lines 603–622 inside the efficiency half 593–656: the
  orthogonality and Cauchy–Schwarz steps; no claim beyond the proof.
* `B:sec5:aux-route` — **accepted**. Lines 658–747 and (4.5)–(4.8) are right; a proof step. The
  note writes the auxiliary tuple as `Θ̃`, `μ̃_i`; the text prints `\bar\Theta` (macro `\au`), a
  transliteration, not a different object.
* `B:eq:dfwd` — **accepted**. Lines 320–347, 320–323, 324–329, 330–335, 336–347 are right; the
  sentence "Throughout this section …" is indeed absent; defs cover the scheme.
* `B:eq:dbwd` — **accepted**. Same passage; (3.2) with `Y^π_N = g(X^π_N, Law X^π_N)` and `ΔM^π_i`
  is in `IsScheme`.
* `B:eq:Spi-norm` — **accepted**. Display (3.3) (lines 405–409) is part of `B:sec3:Spi`.
* `B:eq:pfwd` — **accepted**. Lines 448–454, 454–462, 463–467 are right; `IsPerturbedScheme` and
  `Follows`, with the source data in `B:sec3:perturbation-norm`.
* `B:eq:pbwd` — **accepted**. (3.6) with `Y'_N = g + ζ` is in `IsPerturbedScheme`.
* `B:eq:Pnorm` — **accepted**. (3.7) is part of `B:sec3:perturbation-norm`.
* `B:eq:pert` — **accepted**. (3.9) is the conclusion of `prop_pert`.
* `B:eq:CX` — **accepted**. (3.10) is in `HVecCand.Epi` (`resX`).
* `B:eq:CY` — **accepted**. (3.11) is in `HVecCand.Epi` (`resY`).
* `B:eq:Epi` — **accepted**. (3.12) is `HVecCand.Epi`.
* `B:eq:eff` — **accepted**. (4.1) is the conclusion of `thm_eff`.
* `B:eq:rel` — **accepted**. (4.2) is the conclusion of `thm_rel`.
* `B:eq:discrete` — **accepted**. (4.3) is the conclusion of `thm_discrete`.
* `B:eq:Ceff` — **accepted**. (4.4), lines 594–602, residual identities inside the proof.
* `B:eq:aux` — **accepted**. (4.5), lines 659–669, the auxiliary recursion inside the proof (same
  `Θ̃`/`\bar\Theta` transliteration as `B:sec5:aux-route`).
* `B:eq:gap` — **accepted**. (4.6), lines 681–685, inside the proof.
* `B:eq:pertbd` — **accepted**. (4.7), lines 696–702, inside the proof.
* `B:sec3:Dpi-norm` — **accepted**. Lines 552–555 are right; `formal` with `def_Dpi_norm`, the
  identity at the printed norm (3.3).
* `B:eq:kw-decomp` — **accepted**. (3.4), lines 425–428, is the decomposition in `lem_kw`.
* `B:eq:srcnorm` — **accepted**. (3.8), lines 480–483, is part of `B:sec3:perturbation-norm`.


## The scope decisions of §5 and Appendix B at `aef0a71f`, reviewed

Reviewer: `claude-auditor`, a model of the same family as the author of the decisions. Manuscript:
revision `aef0a71f`, sources in `manuscript/paper/`. Each note was read sentence by sentence against
the vendored text; a decision marked not accepted stays recorded as unreviewed.

* `B:def:Dc` — **accepted**. Definition 5.1 is lines 756–768, (5.1) 758–765 with its lead-in at
  757, the M-term sentence 766–767: all as the note says; `definition` with `contErr` is right.
  (The entry's `title` field, "True continuous error", is not the printed "Continuous-time
  error"; the note itself is correct.)
* `B:def:Reg` — **accepted**. Definition 5.3 is lines 783–792, (5.2) 785–791 after the sentence
  at 784; it now holds only the definition (the sampled tuple and the projection sentence are
  Definition 5.2), so `definition` with `reg` is right and the history is labelled as such.
* `B:lem:regvanish` — **not accepted** (defect of the note). "lem_regvanish takes the solution as
  a hypothesis in the class sup_t E|V_t|² < ∞ of 4fe69c21, which is larger" is false of the
  current proposition: `ContinuousSolution` is `SolutionSEnl`, i.e. `SolutionS` with the `E sup`
  bounds, exactly the printed 𝒮 (as the note of `B:sec:contres` says). The clause itself covers
  Lemma 5.4 (lines 794–800).
* `B:ass:reg` — **not accepted** (defect of the note). Lines 804–814, (5.3) and the product-norm
  weight are right; but "The note on the norms of (5.3) (line 816) is B:sec5:omega-rate" cites a
  line that at aef0a71f holds the "By continuity in time" sentence (`B:sec5:time-regular-reps`);
  the norms note is not printed at this revision. Say "(line … at <old revision>)" or drop it.
* `B:prop:discerr` — **not accepted** (defect of the note). Lines 819–831, the quoted statement,
  the (A1)–(A5) hypotheses and the proof lines 832–886 are right; "prop_discerr takes it as a
  hypothesis over the larger class" is false: `ContinuousSolution` is the printed class 𝒮.
* `B:thm:cont` — **not accepted** (defect of the note). Lines 892–908, (5.5) 893–898, the rate
  part 899–907, proof 909–957 and the two clauses (with the vanishing conjunct of the abstract and
  §1.2(B)) are right; "the clauses take it as a hypothesis over the larger class" is false, the
  class is exactly 𝒮.
* `B:lem:freezing-error` — **not accepted** (defect of the note). Lines 748–763, "differences"
  (line 751), (B.2)/(B.3) are right; "Θ is taken in SolutionSEnl, the class of 4fe69c21, larger
  than the printed 𝒮 ... so the clause implies the printed lemma" is false: `SolutionSEnl` now
  carries the `E sup` bounds and is the printed 𝒮.
* `B:sec:contres` — **accepted**. Lines 752–754 quoted correctly; one clause
  (`sec6_continuous_wellposed`) covers existence and uniqueness in 𝒮 (`E sup`), d ≥ 1 from §2.1;
  the dropped 4fe69c21 sentence is correctly reported as not printed.
* `B:sec6:martingale-vanishes` — **accepted**. Lines 887–890 quoted correctly; the bound is
  `prop_discerr`'s last summand and the limit is the clause; nothing else is claimed.
* `B:sec7:proofs` — **accepted**. Proof of Proposition 5.5, lines 832–886; the steps named
  (Definition 5.2 cited, aligned coefficient display, auxiliary tuple, r₀ˣ = r_Tʸ = 0 at 863,
  "Applying (4.6) with Θ̂ = Θ̄", Theorem 4.1(ii)) are on the page; old line numbers are labelled.
  The `number` field still reads "proof of Prop 5.4" (now 5.5).
* `B:sec7:aux-tuple` — **accepted**. Lines 838–862 hold Θ̄ ∈ 𝒮_π (838), Θ̄ᵢ, μ̄ᵢ "for 0 ≤ i < N",
  the coefficient display 845–852 and Θ̃ with (5.4) 853–862; the five defs cover these objects,
  and "Θ̄ ∈ 𝒮_π" holds by construction of `sampledCand`. Old line numbers are labelled.
* `B:sec7:proof-upper` — **accepted**. Proof of Theorem 5.6, lines 909–957, with (5.7), (5.8)
  and the new lead-in "By Proposition 5.5 and the squared triangle inequality in 𝒮_π" (939). The
  `number` field still reads "proof of Thm 5.5" (now 5.6).
* `B:app:regvanish` — **accepted**. Appendix B.1 proof body appendices.tex 666–743 (environment
  665–744); the joint V = (Z, U) step in K, B_τ and the (J − 1)τ bound are displayed as stated.
* `B:eq:Dc` — **accepted**. (5.1) is part of Definition 5.1, covered by `contErr`.
* `B:eq:Reg` — **accepted**. (5.2) is part of Definition 5.3, covered by `reg`.
* `B:eq:omega` — **accepted**. (5.3) is part of (A5), covered by `timeModulus`.
* `B:eq:cont` — **accepted**. (5.5) is the main display of Theorem 5.6 (`thm_cont`).
* `B:eq:cont-rate` — **accepted**. (5.6) is the rate display of Theorem 5.6 (`rem_cont_rate`).
* `B:eq:auxcont` — **accepted**. (5.4), lines 855–862 after the lead-in 853–854, a step of the
  proof of Proposition 5.5; its objects are the defs of `B:sec7:aux-tuple`.
* `B:eq:projDc` — **accepted**. (5.7), lines 935–938 (lead-in 934), a step of the proof of
  Theorem 5.6.
* `B:eq:freezesum` — **accepted**. (B.2) is part of Lemma B.1 (`lem_freezing_error`, `freezeSum`).
* `B:eq:discgap` — **accepted**. (B.3) is part of Lemma B.1 (`lem_freezing_error`, `Dpi` of Θ̄
  against Θ̃).
* `B:sec5:time-regular-reps` — **accepted**. Lines 816–817 quoted correctly; formal with
  `sec5_time_regular_reps`; the reading of "every grid node" and the history are stated.
* `B:eq:projDpi` — **accepted**. (5.8), lines 940–943 with the lead-in at 939 as quoted; a proof
  step of Theorem 5.6.
* `B:def:grid-sampling` — **accepted** (the decision). Definition 5.2, lines 770–781, the sampled
  tuple 771–778 and the asserted projection sentence 779–780 (formal, `def_reg_projection`) are
  described correctly. The clause's witness is not adequate; see `AU3.md`, Not accepted.


## The scope decisions of Appendix A at `aef0a71f`, reviewed

Reviewer: `claude-auditor`, a model of the same family as the author of the decisions. Manuscript:
revision `aef0a71f`, sources in `manuscript/paper/`. Each note was read sentence by sentence against
the vendored text; a decision marked not accepted stays recorded as unreviewed.

* `B:lem:contstep` (formal): **accepted**. Every line reference checked (611–616, 604–610, 602,
  620–625, 480–483, 563–565, 612–615, 617–655 and its parts, 431–483, 570–602), and every quote
  matches. The single clause lem_contstep covers the lemma together with the uniqueness and
  Lipschitz sentences its proof relies on. The rest of the proof is proof steps.
* `B:app:stab` (proof-step): **not accepted** (defect of the note; the scope kind is right). The
  note says the proof "calls the first step 'Summation and monotonicity'", but the first step is
  "One-step expansion" (line 121). "Summation and monotonicity" is the second step (line 152).
  It also calls lines 99–363 "the proof of Proposition 3.4", but the proof runs to the \qed at
  line 424. Lines 365–424 are B:app:stab-closure, and the note should say the region stops at
  the rank closure. The other sentences are correct: (3.7) at line 173, ‖s‖²_src, (A.8)/(A.9)
  combined in (A.10), and the displayed terminal bound.
* `B:app:rank-closure` (formal): **accepted**. The quotes at lines 358–359, 359–360, 360–361 and
  362–363 are exact. The clauses app_rank_cases and app_rank_floor cover the injectivity, the
  definitions of the cases, and the n = m dichotomy. The remark on the earlier revision is
  history and claims nothing about aef0a71f.
* `B:app:rank-floor` (formal): **accepted**. The definition of μ⋆ is at lines 365–372, and
  μ⋆⁻¹ appears at lines 409 and 420, which presupposes positivity. Line 478 says "Case B … has
  α > 0". The observation that the text no longer says which branch is run at n = m is accurate,
  and it is an observation, not a hidden claim.
* `B:app:stab-closure` (proof-step): **accepted**. Lines 365–424 are right, as are τ_stab at
  line 413, the case estimates at 374–396 and the absorption at 403–424. All of it is steps of
  the proof of Proposition 3.4. The C_stab dependence printed at line 420 does not conflict with
  Proposition 3.4.
* `B:app:kw` (proof-step): **accepted**. Lines 6–94 are the proof of Lemma 3.3. The three steps
  described (line 57; line 59 with (3.4); lines 74–92) match the text. Uniqueness of Z, U is at
  line 33, a step of the same proof.
* `B:app:wp` (formal): **accepted**. Every line reference checked: 431–446, 453–483, 480–483,
  557–565, 485–521, 523, 565–566, 568, 570–602, 604–610. The ten clauses cover every claim of
  lines 428–610. The ansatz, the p_i recursion, B_i and ‖B_i⁻¹‖ ≤ 1 (lines 525–556) are not
  named, but they are steps toward "E₀ has a unique solution", which app_wp_linear_base_stab
  holds.
* `B:app:wp-steps` (formal): **accepted**. Lines 657–659 and 659–660 are right, and τ_wp is at
  line 568. The closed-form argument is correct. The two clauses (app_wp_finite_continuation and
  app_wp_tau_wp) cover the passage.
* `B:eq:rawabs` (proof-step): **accepted**. (A.5) is at lines 183–187, and its last term is
  K_ε(E|δX₀|² + ‖s‖²_src) as stated. A period is missing after "(lines 183–187)", which is
  cosmetic.
* `B:eq:fbwd` (proof-step): **accepted**. (A.10) is at lines 328–341. It is introduced by
  "Combining (A.8) and (A.9) yields" (line 327), and the terminal Lipschitz display follows at
  lines 342–356, inside the region.
* `B:eq:caseclose` (proof-step): **accepted**. (A.11) is at lines 397–401, and its right-hand
  side is C(EG + E|δX₀|² + ‖s‖²_src). It is a step of the proof of Proposition 3.4.
* `B:eq:homotopy` (part-of): **accepted**. (A.12) is at lines 431–446 and is the definition of the
  homotopy. It is covered in B:app:wp by app_wp_homotopy through `linearGenerator` and
  `Coeffs.interp`, which I checked term by term against (A.12). The note only names the entry.
* `B:eq:hom-source-lip` (formal): **accepted**. Lines 570–582, 585–596 and 598–602 are right,
  and so are the signs of 𝒬. The clause app_wp_hom_source_lip states (A.14) with
  L_hom = Lhom(L′, T), which is "depends only on L′ and T".
* `B:eq:bwdY` (proof-step): **accepted**. (A.8) is at lines 282–290, inside the region 277–290,
  and is the backward Grönwall step of the proof of Proposition 3.4.
* `B:eq:bwdZU` (proof-step): **accepted**. (A.9) is at lines 313–326, inside the region 291–326:
  the summed Z, U, M estimate, a proof step.
* `B:eq:hom-lip-constant` (part-of): **accepted**. (A.13), L′ = max{L, β₁‖G‖, β₂‖G‖, ‖G‖}
  (lines 458–460). The claim that the interpolated coefficients satisfy (A2) uniformly with L′
  is app_wp_homotopy (Assumption23 at L′) in B:app:wp, and the Lean L′ is the same expression.
