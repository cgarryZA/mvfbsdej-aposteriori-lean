### B:ssec:contmark, B:ssec:matched: Dissertation.PaperSpec.B.sec8_contmark_basis
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba16cd0e37b08a76bf0 (pl-fp-v1:50fca5b9c3d6a326d6b351129e2d77ef493ca6eac660f12100e29a507855883a)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:18Z):
Reading for spec:Dissertation.PaperSpec.B.sec8_contmark_basis. Clause: the cosine basis is
orthonormal in L^2([0,1], de) (Gram Λ I in L^2(ν)), χ = φ_0 + φ_1/2, the off-profile directions
φ_j, j >= 2, are orthogonal to χ; U_perp = φ_2 is orthogonal in L^2(ν) to χ.
Sources body.tex:1357-1387 (§8.1.4), 1972-1985 (§9.1.7).

Setting: E = [0,1], ν = Λ de (Lebesgue on [0,1] scaled by Λ; Λ = 1 in the paper; general Λ > 0
or Λ >= 0 is broader and fine). The "orthonormal cosine basis of L^2([0,1], de)":
φ_0 ≡ 1, φ_j(e) = √2 cos(jπe), j >= 1 (§9.1.7 confirms φ_2 = √2 cos(2πe)).
χ(e) = 1 + (√2/2) cos(πe).
Conclusions:
 (a) ∀ j, k ∈ N: ∫_0^1 φ_j φ_k de = δ_jk (orthonormality in L^2([0,1], de));
 (b) ∀ j, k: ∫ φ_j φ_k dν = Λ δ_jk (Gram Λ I in L^2(ν));
 (c) χ = φ_0 + φ_1/2 (pointwise on [0,1], or as L^2 elements);
 (d) ∀ j >= 2: ⟨φ_j, χ⟩_{L^2(ν)} = 0 (off-profile directions orthogonal to χ);
 (e) in particular ⟨φ_2, χ⟩_{L^2(ν)} = 0 with φ_2(e) = √2 cos(2πe).
Quantifiers: all indices j, k (not only j, k < J for a fixed J, which would be narrower unless
the paper's finite family; the paper says "the orthonormal cosine basis", so the whole
family). "Basis" in the sense of completeness is not part of this clause beyond
orthonormality (the paper uses only the Gram/orthogonality facts here); a statement of
orthonormality alone is the clause's content. Integrals over [0,1] (Icc vs Ioc irrelevant,
Lebesgue-null endpoints).
Comparison (verdict recorded 2026-10-19T03:47:02Z):
Comparison for spec:Dissertation.PaperSpec.B.sec8_contmark_basis (PaperSpec/B/Sec8ContMark.lean:65-79).

Lean: ∀ Λ > 0, with ν := ofReal Λ • Leb|[0,1]:
  (∀ j, cosBasis j ∈ L²(ν)) ∧ (∀ j k, ∫ φ_j φ_k dν = if j = k then Λ else 0)
  ∧ (∀ e, 1 + (√2/2) cos(πe) = φ_0(e) + ½ φ_1(e)) ∧ (∀ j ≥ 2, ∫ φ_j χ dν = 0),
cosBasis j e = if j = 0 then 1 else √2 cos(jπe) (Aposteriori/CutoffCompletion.lean:57-59).
Against my reading:
- The basis: φ_0 = 1, φ_j = √2 cos(jπe) — the orthonormal cosine basis of L²([0,1]); φ_2 = √2 cos(2πe)
  as in §9.1.7. ✔
- (a) orthonormality in L²([0,1], de): the instance Λ = 1 of the Gram conjunct (ν = de on [0,1]). ✔
- (b) Gram Λ I in L²(ν) for all j, k ∈ ℕ (whole family, not truncated), with membership in L²(ν) so
  the Bochner integrals are genuine. ✔
- (c) χ = φ_0 + φ_1/2 pointwise for every e. ✔ (χ written out as printed.)
- (d) ∀ j ≥ 2: ⟨φ_j, χ⟩_{L²(ν)} = 0. ✔ (e) the case j = 2 is U_⊥ ⊥ χ (claim B:ssec:matched). ✔
- Setting: general Λ > 0 (paper: Λ = contLambdaVal = 1), ν = Λ de on [0,1] (Icc, endpoints null). ✔
- Witness `sec8_contmark_basis_hypotheses : (0:ℝ) < 1` — the printed Λ = 1 satisfies the hypothesis.
Both claims (B:ssec:contmark, B:ssec:matched) state these facts at this revision.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:22Z): none
