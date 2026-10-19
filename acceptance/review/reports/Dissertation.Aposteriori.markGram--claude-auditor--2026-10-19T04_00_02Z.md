### B:sec9:second-moments, B:ssec:infmark: Dissertation.Aposteriori.markGram
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9027336d937ccd12992c9e39a1e35639 (pl-fp-v1:5e62fccf0ce791d10cfc91fe2fac3669bbb3cf7b8955571ea6e17d9a53a13978)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:19Z):
Reading for def:Dissertation.Aposteriori.markGram (claims B:sec9:second-moments, B:ssec:infmark).

Paper notion: the L^2(ν) Gram matrix of a finite family of mark features q_0..q_{J-1}
(scalar or R^m-valued functions of the mark):
   markGram(q)_{jk} = ⟨q_j, q_k⟩_{L^2(ν)} = ∫_E q_j(e) q_k(e) ν(de)  (∫ ⟨q_j(e), q_k(e)⟩ ν(de)
   for vector-valued features),
the matrix whose value Λ I (§8.1.5), δ_jk (§8.1.6) or the truncated Λ I - Σ(η) the paper
reports; through the compensated-Poisson isometry E[(∫a ΔÑ)(∫a' ΔÑ)] = τ ∫ a a' dν, τ·Gram is
the covariance of the jump increments over the feature span.
A faithful Lean definition: Matrix (Fin J) (Fin J) R with entries ∫ q_j q_k dν (or the inner
product of Lp elements). Edge cases: a Bochner integral of a non-integrable product is 0 (junk);
harmless when the features are in L^2(ν) (products then integrable), so the propositions using
markGram must have or imply q_j ∈ L^2(ν) (a nonzero diagonal value implies integrability of
q_j^2); the measure must be ν (the full Lévy measure, or a restriction where the paper means
the truncated Gram).
Comparison (verdict recorded 2026-10-19T03:51:13Z):
Comparison for def:Dissertation.Aposteriori.markGram (Aposteriori/CutoffCompletion.lean:65-68).

Lean: markGram ν s J := Matrix.of (j k ↦ ∫_{e∈s} q_j(e) q_k(e) dν), q_j = weightedFeature j = e φ_j(e),
j, k < J.
Against my reading (the L²(ν) Gram ⟨q_j, q_k⟩ of the mark features, possibly restricted):
- Entries ∫ q_j q_k dν over a mark set s: with s = the whole support it is the Gram Λ I of §8.1.5, with
  s = (0, η] the small-jump covariance Σ(η), with s = (η, ∞) the truncated Gram Λ I − Σ(η) — exactly the
  three matrices the paper uses (Sec8InfMark, Sec8InfMarkScoring use nuInf Λ with Ioc 0 η, Ioi η and
  J = 4). ✔ τ · markGram is the covariance of the jump increments over V_J (used so in the
  completed-increment statements). ✔
- Specialisation: the features are fixed to the weighted cosine features e φ_j on ℝ-valued marks,
  rather than an arbitrary family; that is the family whose Gram the claims in question (§8.1.5,
  §9.1.6 cutoff case) use.
- Junk: Bochner integral = 0 if q_j q_k is not ν-integrable on s; every use is with nuInf Λ on a
  subset of (0, 1], where |q_j q_k| Λ e⁻² ≤ 2Λ against Lebesgue, so the entries are genuine.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the Gram is defined only for the weighted cosine features
q_j(e) = e φ_j(e) of §8.1.5 on scalar marks, with a mark set s parameter giving the full Gram, the
small-jump covariance Σ(η) (s = (0,η]) and the truncated Gram (s = (η,∞)) — the matrices the paper
uses; (2) real-valued Bochner entries, junk 0 off integrability, never reached since every use is
with ν = Λ e⁻² de on (0,1], where the products are integrable.
Disagreements with the author's review (shown 2026-10-19T03:58:23Z): none
