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
extractor (`location` the first line, `source_region.end_line` the last). No region crosses a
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
(`figs/aposteriori_fulllaw.tex` line 5; `rem_fulllaw_dissipation_min_corr` and `_spectrum`),
`Λ = 1`, `η = 10⁻³` and the rate `999` (`figs/aposteriori_infmark.tex` lines 9–11;
`sec8_infmark_rate`), and `J = 4` with the type energy `1` (`figs/aposteriori_nigmark.tex` lines 6
and 8; `sec8_nig_types`, `sec8_nig_moments`). The others are numerical settings or outputs that no
clause states: `α = 0.4` and `β₂ = 0.5` of the sine benchmark (`figs/aposteriori_sine.tex` lines
5–6), `Λ = 1` of the continuous-mark benchmark (`figs/aposteriori_contmark.tex` line 9), the
unprinted `apocert.smallness` (`results-macros.tex` line 4), and the bands, correlations, grids,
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
further passages and macro definitions in other files (scheme `tex-regions-v1`, `source_parts`);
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

**Values printed through generated macros that no pin covers.** The pinned text prints these
values by macro name; the macro definitions lie in generated files outside every region, so a
change of a value there reopens no reading. The installed checker pins one passage per claim and
cannot add the defining lines to the claims that state them. Each value is stated by the
propositions named:

| File and line | Macro | Value | Printed at | Stated by |
|---|---|---|---|---|
| `results-macros.tex` 3 | `\rv{apocert.coupling}` | `0.2` | Table 10, scalar rows (appendices 1055–1057) | `tab_certcard_scalar` (`B:tab:certcard`, `B:subsec:benchmark-protocol`, `B:rem:direct-benchmark-mono`); `rem_direct_benchmark_mono_floors` (`B:rem:direct-benchmark-mono`) |
| `results-macros.tex` 5 | `\rv{apocert.G}` | `1` (`α`) | Table 10 (appendices 1055–1058) | `tab_certcard_scalar` (scalar rows); `rem_joint_admiss` (`α = 1` for every full-rank `G` meeting the determinant condition, the rank row with `tab_certcard_rank_geometry`) |
| `results-macros.tex` 6 | `\rv{apocert.betaOne}` | `1` | Table 10, Remark D.2 (appendices 1132), body 1189, 1272, 1736, 1775 | `tab_certcard_scalar`, `rem_direct_benchmark_mono_floors`; the rank row's `β = 1` in `tab_certcard_rank_geometry`; the prints in §8.1.1, Table 1 and §9.1.1 are settings over which the statements quantify |
| `results-macros.tex` 7 | `\rv{apocert.betaStrong}` | `2` | Table 10, Remark D.2, body 1190, 1736, 1776 | `tab_certcard_scalar`, `rem_direct_benchmark_mono_floors` |
| `results-macros.tex` 8 | `\rv{apocert.betaWeak}` | `0.3` | Table 10, Remark D.2, body 1190, 1736, 1777 | `tab_certcard_scalar`, `rem_direct_benchmark_mono_floors` |
| `figs/aposteriori_mono.tex` 1–3 | `\monoBaseVal`, `\monoStrongVal`, `\monoWeakVal` | `0.95`, `1.95`, `0.25` | Remark D.2 (appendices 1133) | `rem_direct_benchmark_mono_floors` (`B:rem:direct-benchmark-mono`) |
| `figs/aposteriori_mono.tex` 4 | `\monoFullLawVal` | `0.84` | Remark D.3 (appendices 1164), Remark D.2 (1135), the figure caption (1226), §8.1.2 (body 1313) | `rem_fulllaw_dissipation_min_corr` (`B:rem:fulllaw-dissipation`, `B:ssec:fulllaw-setup`), `rem_fulllaw_dissipation_spectrum` (`B:rem:fulllaw-dissipation`) |
| `figs/aposteriori_fulllaw.tex` 5 | `\flLamVal` | `(0.15, 0.10, 0.08, 0.06)` | §8.1.2 (body 1287), Remark D.3 (appendices 1161) | `rem_fulllaw_dissipation_min_corr`, `rem_fulllaw_dissipation_spectrum` |
| `figs/aposteriori_infmark.tex` 9–11 | `\infLambdaVal`, `\infEpsVal`, `\infRateVal` | `1`, `10⁻³`, `999` | §8.1.5 (body 1392, 1420, 1422) | `sec8_infmark_rate` (`B:ssec:infmark`) |
| `figs/aposteriori_nigmark.tex` 6 | `\nigTypesVal` | `4` (`J`) | §8.1.6 (body 1452), Table 2 (body 1514) | `sec8_nig_types` (`B:ssec:nigmark`), at the reported `J = 4` |
| `figs/aposteriori_nigmark.tex` 8 | `\nigTypeEnergyVal` | `1` (`δ/α`) | §8.1.6 (body 1466) | `sec8_nig_types` with `sec8_nig_moments` (`B:ssec:nigmark`) |

The other macros of these files are numerical settings or outputs that no clause states, as the
section above lists.

**The rank-case matrices.** `tab_certcard_rank_geometry` states facts about three matrices that
the manuscript does not print: `G = (1, 1/2)` for `m < n`, `((1, 0.3), (0.2, 1))` for `m = n` and
`(1, 1/2)ᵀ` for `m > n`, taken from the paper's benchmark code (`make_case` in
`mvfbsdej/benchmarks/vector.py`, lines 21–29, of the manuscript's repository at `9d76681b`); a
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
