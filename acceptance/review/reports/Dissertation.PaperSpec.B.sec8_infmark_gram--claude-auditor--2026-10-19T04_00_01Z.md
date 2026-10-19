### B:rem:benchreg-inf, B:ssec:infmark: Dissertation.PaperSpec.B.sec8_infmark_gram
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1d16ec71c0e36fe43 (pl-fp-v1:d8b4a2c6a9b25266e8cf1dae6cc28b86bdcace3b2d25df8b4583d4b0cb1f0303)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:18Z):
Reading for spec:Dissertation.PaperSpec.B.sec8_infmark_gram (§8.1.5: the weighted features
q_j(e) := e φ_j(e) have Gram (⟨q_j, q_k⟩_{L^2_ν})_{j,k} = Λ I). Source body.tex:1389-1408.

Setting: E = (0,1], ν(de) = Λ e^{-2} de (Λ = 1 in the paper; general Λ >= 0 / > 0 fine),
φ_j the cosine basis of §8.1.4 (φ_0 = 1, φ_j = √2 cos(jπe)), q_j(e) = e φ_j(e).
Conclusion: ∀ j, k (all indices, or at least j, k < J with J = 4 "throughout"; the displayed
Gram is for the features used, the family q_0..q_{J-1}; a statement for all j, k is broader
and fine): q_j ∈ L^2(ν) and ∫_{(0,1]} q_j(e) q_k(e) ν(de) = Λ δ_jk.
Edge cases: ν must be the measure Λ e^{-2} de on (0,1] (infinite mass), not on [0,1] with an
atom/junk at 0 (Lean's 0^{-2} = 0 at e = 0 is harmless as {0} is null); the inner product in
L^2(ν) must be the genuine one (if written as a Bochner integral of q_j q_k, integrability
holds since e^2 · e^{-2} cancels, so no junk); the density e^{-2} not e^{-1}.
Comparison (verdict recorded 2026-10-19T03:47:19Z):
Comparison for spec:Dissertation.PaperSpec.B.sec8_infmark_gram (PaperSpec/B/Sec8InfMark.lean:96-103).

Lean: ∀ Λ > 0, ∀ j k : ℕ, weightedFeature j ∈ L²(nuInf Λ) ∧ ∫ q_j q_k d(nuInf Λ) = if j = k then Λ else 0,
with weightedFeature j e = e · cosBasis j e (q_j = e φ_j, cosBasis the §8.1.4 basis) and
nuInf Λ = (Leb restricted to (0,1]).withDensity (ofReal (Λ / e²)) (BenchmarkInfActivity.lean:49-51).
Against my reading:
- ν = Λ e⁻² de on E = (0,1] (Ioc, so no mass at 0; density e⁻², not e⁻¹). ✔
- q_j(e) = e φ_j(e) with φ_j the cosine basis. ✔
- Gram Λ I for all indices j, k (contains the J = 4 family used). ✔
- Membership in L²(ν) stated, so the Bochner integrals are genuine inner products. ✔
- Λ > 0 general (paper Λ = infLambdaVal = 1); witness sec8_infmark_Lambda_hypotheses : (0:ℝ) < 1. ✔
The clause is printed in §8.1.5 (and used in Remark D.1). Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:22Z): none
