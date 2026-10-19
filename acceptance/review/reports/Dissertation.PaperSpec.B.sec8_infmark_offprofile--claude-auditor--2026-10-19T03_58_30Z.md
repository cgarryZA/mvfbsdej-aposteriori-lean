### B:ssec:infmark: Dissertation.PaperSpec.B.sec8_infmark_offprofile
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1728a77ed8efd119b (pl-fp-v1:4e682606e3057eb562953dafab18fd0d323db3e76b599aef2c2313eafd4e2743)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:58:30Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
Reading of spec:Dissertation.PaperSpec.B.sec8_infmark_offprofile
Clause: "truncation-only scoring inflates the off-profile ratio by exactly
Lambda/(Lambda - Sigma(eta)_22) = 1 + O(eta)".
Paper (§8.1.5, body.tex 1389-1447): E = (0,1], nu(de) = Lambda e^{-2} de; weighted features
q_j(e) = e phi_j(e) with phi_j the cosine basis of L2([0,1], de) (phi_0 = 1, phi_j = sqrt2 cos(j pi
e)), Gram <q_j, q_k>_{L2(nu)} = Lambda delta_{jk}; small-jump covariance on V_J:
Sigma(eta)_{jk} = ∫_{(0,eta]} q_j q_k dnu = Lambda ∫_0^eta phi_j phi_k de = O(eta). Discarding
sub-eta marks charges mark-shape errors at the truncated Gram Lambda I - Sigma(eta); for an
off-profile perturbation (U perturbed along a feature direction orthogonal to the driving profile;
the "22" entry is that direction's diagonal entry), Dpi (full measure) / Epi(truncated) over
Dpi / Epi(matched, full measure) = Lambda/(Lambda - Sigma(eta)_22), and this = 1 + O(eta) as
eta -> 0.

A faithful formal statement must contain:
- Setting: Lambda > 0, cutoff eta in (0,1) (so that Lambda - Sigma_22 > 0), the measure and
  features as above; Sigma(eta)_22 defined as the genuine integral over (0, eta] (with the paper's
  indexing — which feature "22" designates must be the off-profile one).
- (a) Exact factor: the off-profile ratio under truncation-only scoring divided by the matched
  ratio equals Lambda/(Lambda - Sigma(eta)_22). Ideally derived from the estimator: for a U-only
  perturbation eps·q (q the off-profile feature) the matched Epi charges ||q||^2_{L2(nu)} = Lambda
  per unit, truncation charges Lambda - Sigma_22, Dpi is the same; a purely algebraic statement
  "D/(c(Lambda - S)) / (D/(c Lambda)) = Lambda/(Lambda - S)" is the arithmetic core but does not
  by itself link to the scoring.
- (b) Asymptotics: there are C, eta0 > 0 with |Lambda/(Lambda - Sigma(eta)_22) - 1| <= C eta for
  0 < eta <= eta0 (or IsBigO as eta -> 0+).
Comparison (verdict recorded 2026-10-19T03:53:21Z):
Comparison: spec:Dissertation.PaperSpec.B.sec8_infmark_offprofile (PaperSpec/B/Sec8InfMark.lean:112-130)

Lean: for Λ > 0, 0 ≤ η < 1, any feature index j, N, τ, coefficients a_i (perturbation δU_i = a_i q_j,
q_j(e) = e φ_j(e), φ_0 = 1, φ_j = √2 cos(jπe); ν_∞ = Λ e⁻² de on (0,1]), with
σ_jj = ∫_{(0,η]} q_j² dν_∞ (= Σ(η)_jj), S = Σ τ E a_i², Dfull = Σ τ E ∫ (a_i q_j)² dν_∞ (the U-term of
Dπ charged in L²(ν)) and Dtrunc = the same over (η, ∞) (charged in L²(ν|(η,1]))):
Dfull = Λ S; Dtrunc = (Λ − σ_jj) S; Λ − σ_jj > 0; ∀ Epi, Dfull/Epi = Λ/(Λ − σ_jj) · Dtrunc/Epi;
1 ≤ Λ/(Λ − σ_jj); and Λ/(Λ − σ_jj) ≤ 1 + 4η for η ≤ 1/4.
Against my reading:
- "Charging them at the truncated Gram ΛI − Σ(η) only": the off-profile error is charged Λ S under
  the full measure (Gram Λ I) and (Λ − Σ(η)_jj) S after discarding the sub-η marks ✓ — exact, with
  Σ(η)_jj the genuine integral.
- "Inflates the off-profile ratio … by exactly Λ/(Λ − Σ(η)_22)": stated as the ratio of the
  full-measure ratio Dfull/Eπ to the truncated-measure ratio Dtrunc/Eπ against the same estimator
  value — i.e. "matched scoring" read as the error and the estimator taken in the same (truncated)
  measure, the full-measure Dπ against that Eπ being the mismatched score. Under the other reading
  (matched = covariance-completed full-measure Dπ/Eπ), the factor is Eπ^full/Eπ^trunc, which equals
  Dfull/Dtrunc because a U-only perturbation's estimator is (1 + β₁²) times its jump charge in the
  scoring measure (Remark 8.1 / App. D, the isometry); that proportionality is not restated here.
  Both readings give the same exact factor, and the charges Dfull, Dtrunc carry the entire
  computation.
- "= 1 + O(η)": made explicit, 1 ≤ factor ≤ 1 + 4η for η ≤ 1/4 ✓ (σ_jj ≤ 2Λη).
- Index "22": the statement holds for every feature j, so it covers the paper's off-profile index
  whatever its numbering (q_2 in 0-based numbering is the off-profile cosine direction) — broader.
- P any measure, a_i arbitrary (identities hold regardless; junk integrals scale consistently).
- Witness: Λ = 1, η = 1/1000 ≤ 1/4 and a positive S — the hypotheses can be met at the paper's
  cutoff scale.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (i) "Matched scoring" is represented by the off-profile error's charge in the truncated measure
against the same estimator value, so the inflation is Dfull/Dtrunc (Dfull = ΛS, Dtrunc = (Λ − Σ(η)_jj)S
are the exact charges of δU_i = a_i q_j under ν and ν|(η,1]); if matched scoring is read as the
covariance-completed full-measure score, the same factor follows because a U-only perturbation's
estimator is proportional ((1+β₁²)) to its jump charge in the scoring measure, a fact stated
elsewhere (exact effectivity) and not repeated here. (ii) Σ(η)_22 is generalised to Σ(η)_jj for every
feature index j, covering the off-profile direction whatever its numbering. (iii) "1 + O(η)" is made
explicit as 1 ≤ factor ≤ 1 + 4η for η ≤ 1/4.
Disagreements with the author's review (shown 2026-10-19T03:58:14Z): Same verdict; one disagreement on the reading of "matched scoring".
- The author asserts that the estimator Eπ "is the same number in both ratios (it is computed once
  from the simulation), so it cancels", i.e. matched scoring = the same Eπ against the error charged
  in L²(ν|(η,∞)). §9.1.6 (body.tex:1941-1945) describes the matched case instead as "the drive is
  covariance-completed and scoring uses the full measure", against which truncation-only scoring
  inflates the ratio. Under that reading Eπ differs between the two scorings (completed vs
  truncated drive) and the inflation is Eπ^full/Eπ^trunc with the full-measure Dπ fixed; it equals
  Λ/(Λ − Σ(η)_jj) only because a U-only perturbation's estimator is proportional ((1 + β₁²)) to its
  jump charge in the scoring measure (exact effectivity, the isometry), a bridge the proposition
  does not state. Both readings give the same exact factor, so the proposition's content (the two
  charges ΛS and (Λ − Σ(η)_jj)S, the factor and its 1 + 4η bound) suffices; but the review should
  record that the "same Eπ" reading is a choice and name the bridge for the other reading.
- Minor: the claim "D_full is the whole Dπ of the perturbed candidate" is the identification by
  inspection the author already flags; I agree with it for a U-only perturbation of the exact tuple.
