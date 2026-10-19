### B:ssec:nigmark: Dissertation.PaperSpec.B.sec8_nig_cutoff
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba137b2c80c7d359de8 (pl-fp-v1:0d4ccf4c777283776098787cac064b21a8900963c93b9423b6123be88a13833b)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:18Z):
Reading for spec:Dissertation.PaperSpec.B.sec8_nig_cutoff (§8.1.6: every symmetric cutoff has
an integrable zero compensator, and the omitted small-jump quadratic energy tends to zero).
Source body.tex:1475-1482.

Setting: ν_0(de) = (δα/π) K_1(α|e|)/|e| de on R \ {0}, K_1 the modified Bessel function of the
second kind, α > 0, δ > 0 (paper normalises δ = α; general δ > 0 broader, fine).
Conclusions:
 (a) for every η > 0: e ↦ e is ν_0-integrable on {|e| > η} and ∫_{|e|>η} e ν_0(de) = 0
     ("each truncated integral is already centred and no compensator is subtracted");
 (b) ∫_{|e|<=η} e^2 ν_0(de) → 0 as η → 0+ (the omitted small-jump quadratic energy, which is
     what makes the compensated truncated integrals converge in L^2 as e ∈ L^2(ν_0)).
Quantifiers: (a) for all η > 0; (b) a limit statement as η ↓ 0 (Filter.Tendsto at 𝓝[>] 0, or
for every sequence η_n ↓ 0). The density must be the NIG density with the genuine K_1 (a
faithful definition of K_1, e.g. its integral representation ∫_0^∞ e^{-z cosh t} cosh t dt).
Edge: the cutoff sets {|e| > η} vs {|e| >= η} irrelevant (null boundary).
Comparison (verdict recorded 2026-10-19T03:47:44Z):
Comparison for spec:Dissertation.PaperSpec.B.sec8_nig_cutoff (PaperSpec/B/Sec8NIG.lean:64-72).

Lean: ∀ α δ > 0,
  (∀ η > 0, IntegrableOn id {e | η < |e|} ν₀ ∧ ∫_{η<|e|} e dν₀ = 0)
  ∧ Tendsto (η ↦ ∫⁻_{|e|≤η} e² dν₀) (𝓝[>] 0) (𝓝 0),
ν₀ = nigMeasure α δ = Leb.withDensity (ofReal (nigDensity α δ e)), nigDensity = (δα/π) K₁(α|e|)/|e|
off 0 (0 at e = 0), nigK1 z = ∫_{t>0} exp(−z cosh t) cosh t dt — the standard integral
representation of K₁ for z > 0 (only z = α|e| > 0 is used).
Against my reading:
- NIG Lévy measure with genuine K₁ (not assumed via its asymptotics). ✔ zero mass at the origin. ✔
- (a) for every η > 0, e is ν₀-integrable on {|e| > η} and the truncated compensator vanishes. ✔
- (b) small-jump quadratic energy ∫_{|e|≤η} e² dν₀ → 0 as η ↓ 0, in ℝ≥0∞ (lintegral; no junk). ✔
- α, δ > 0 general (paper δ = α); witness sec8_nig_hypotheses : 0 < 1 ∧ 0 < 1 (α = δ = 1). ✔
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:22Z): none
