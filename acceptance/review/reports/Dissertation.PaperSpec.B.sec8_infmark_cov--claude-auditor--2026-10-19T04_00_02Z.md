### B:ssec:infmark: Dissertation.PaperSpec.B.sec8_infmark_cov
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba172a7e0b906b2b7aa (pl-fp-v1:9c7e22cd4f831cbb3116d57eb9d5e43feed8ed6cca612f2432a5fa37d887b2a8)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:19Z):
Reading for spec:Dissertation.PaperSpec.B.sec8_infmark_cov (§8.1.5: the small-jump covariance
satisfies Σ(η) = O(η)). Source body.tex:1418-1432.

Setting: E = (0,1], ν = Λ e^{-2} de, q_j(e) = e φ_j(e) (cosine basis), V_J = span{q_0..q_{J-1}},
J = 4 (general J fine). The small-jump channel (0, η] "contributes the closed-form covariance
Σ(η) on V_J": Σ(η)_{jk} = ∫_{(0,η]} q_j q_k dν = Λ ∫_0^η φ_j φ_k de (the Gram of the features
restricted to the small-jump set; the per-cell covariance of the omitted increments is
τ Σ(η)).
Conclusion: Σ(η) = O(η) as η → 0+: ∃ C, ∃ η_0 > 0 (or for all η ∈ (0,1]), ∀ η ∈ (0, η_0]:
|Σ(η)_{jk}| <= C η for all j, k < J (entrywise or in any matrix norm; equivalent in finite
dimension). The constant C may depend on Λ, J (not on η). Explicit bound C = 2Λ works.
Edge: Σ(η) must be the restriction to (0,η] of the L^2(ν) Gram (with ν's density Λ e^{-2}), not
the Gram on (η, 1] (the truncated Gram Λ I - Σ(η)); the claim is an asymptotic as η → 0, so a
statement "for all η in (0,1]" is stronger and fine.
Comparison (verdict recorded 2026-10-19T03:50:46Z):
Comparison for spec:Dissertation.PaperSpec.B.sec8_infmark_cov (PaperSpec/B/Sec8InfMark.lean:105-110).

Lean: ∀ Λ > 0, ∀ η ∈ [0, 1], ∀ j k : ℕ, |∫_{(0,η]} q_j q_k d(nuInf Λ)| ≤ 2Λη.
Against my reading:
- Σ(η)_{jk} = ∫_{(0,η]} q_j q_k dν with q_j = e φ_j and ν = Λ e⁻² de on (0,1] — the restriction of the
  L²(ν) Gram to the small-jump set (not the truncated Gram on (η,1]). ✔
- O(η): an explicit bound C η with C = 2Λ (independent of η, j, k) for every η ∈ [0,1] — stronger than
  the asymptotic statement, and for all indices (contains V_J, J = 4). ✔
- Junk check: q_j q_k is ν-integrable on (0,η] (|q_j q_k| Λ e⁻² = Λ|φ_j φ_k| ≤ 2Λ against Lebesgue on a
  bounded interval), so the Bochner integral is the genuine entry, not a junk 0 that would make the
  upper bound trivially true. ✔
- Witness sec8_infmark_cov_hypotheses (printed Λ = 1, η = 10⁻³). ✔
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:23Z): none
