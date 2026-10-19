### B:ssec:nigmark: Dissertation.PaperSpec.B.sec8_nig_exponent
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba18873021a0b39d497 (pl-fp-v1:72abf66bb02896867d22a003d18110e41832b1dfc9aab588e45c3d079eea65e8)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:18Z):
Reading for spec:Dissertation.PaperSpec.B.sec8_nig_exponent (§8.1.6: the symmetric Lévy
exponent, without a finite first-moment assumption). Source body.tex:1482-1488.

Setting: ν_0(de) = (δα/π) K_1(α|e|)/|e| de on R \ {0}, α > 0, δ > 0 (paper: δ = α), K_1 the
modified Bessel function of the second kind (genuine definition).
Conclusion: for every u ∈ R, e ↦ cos(ue) - 1 is ν_0-integrable and
     ∫ (cos(ue) - 1) ν_0(de) = δ(α - √(α^2 + u^2)).
"Without a finite first-moment assumption": the statement must not assume ∫|e| ν_0 < ∞ (which is
false) or use the uncompensated form; the integrability of cos(ue) - 1 must be established (or
asserted), not a junk Bochner integral. Quantifier: all u ∈ R (not only u in a bounded range).
(The companion sentence "the odd part of the Lévy exponent vanishes" is a separate fact; this
clause is the cosine formula.)
Comparison (verdict recorded 2026-10-19T03:48:50Z):
Comparison for spec:Dissertation.PaperSpec.B.sec8_nig_exponent (PaperSpec/B/Sec8NIG.lean:74-79).

Lean: ∀ α δ u : ℝ, 0 < α → 0 < δ → Integrable (e ↦ cos(ue) − 1) ν₀ ∧ ∫ (cos(ue) − 1) dν₀ = δ(α − √(α²+u²)),
ν₀ = nigMeasure α δ (genuine K₁ via its integral representation).
Against my reading:
- All u ∈ ℝ, α, δ > 0 (paper's δ = α an instance). ✔
- Integrability of cos(ue) − 1 asserted (so the Bochner integral is genuine), with no first-moment
  hypothesis (none is assumed; ∫|e| dν₀ = ∞ is a separate conjunct of sec8_nig_moments). ✔
- Value δ(α − √(α²+u²)) as printed. ✔
- Witness α = δ = 1. ✔
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:22Z): none
