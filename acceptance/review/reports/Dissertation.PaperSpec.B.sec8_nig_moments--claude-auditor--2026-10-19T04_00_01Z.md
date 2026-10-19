### B:ssec:nigmark: Dissertation.PaperSpec.B.sec8_nig_moments
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba17ad408028a702f8c (pl-fp-v1:11b1548ebaac1d5f1428ff07bda418a49dd4524e4099f06b68f73a437648bdff)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:18Z):
Reading for spec:Dissertation.PaperSpec.B.sec8_nig_moments (§8.1.6: σ-finiteness, infinite
mass and first absolute moment, finite second moment). Source body.tex:1462-1470.

Setting: ν_0(de) = (δα/π) K_1(α|e|)/|e| de on R \ {0} (α > 0, δ > 0; paper sets δ = α), K_1 the
modified Bessel function of the second kind.
Conclusions:
 (a) ν_0 is σ-finite;
 (b) ν_0(R \ {0}) = ∞;
 (c) ∫ |e| ν_0(de) = ∞;
 (d) ∫ e^2 ν_0(de) < ∞ — the paper prints the value δ/α (= 1 when δ = α, "nigTypeEnergyVal");
     the clause name says "finite second moment", so finiteness is the clause; a statement of
     the exact value δ/α would be stronger and also faithful. (I record that the exact value is
     claimed in the paper; if only finiteness is stated, the value must be covered elsewhere,
     e.g. by the types clause "total quadratic energy is J".)
Edge: ν_0 as a measure on R with the density (junk value at 0 harmless, {0} null, but the
density must be finite a.e. for σ-finiteness to be genuine); lintegral (ENNReal) is the right
place for "= ∞" (a Bochner integral would give 0 for a non-integrable |e|).
Comparison (verdict recorded 2026-10-19T03:47:56Z):
Comparison for spec:Dissertation.PaperSpec.B.sec8_nig_moments (PaperSpec/B/Sec8NIG.lean:56-62).

Lean: ∀ α δ > 0, SigmaFinite ν₀ ∧ ν₀{0} = 0 ∧ ν₀(ℝ) = ⊤ ∧ ∫⁻ |e| dν₀ = ⊤ ∧ ∫⁻ e² dν₀ = ofReal(δ/α),
ν₀ = nigMeasure α δ (density (δα/π) K₁(α|e|)/|e| with the integral representation of K₁).
Against my reading:
- (a) σ-finiteness ✔; (b) infinite mass: ν₀(ℝ) = ⊤ together with ν₀{0} = 0 gives ν₀(ℝ∖{0}) = ∞ ✔;
  (c) ∫|e| dν₀ = ∞ as a lintegral (genuine "= ∞") ✔; (d) the second moment equals δ/α — the printed
  value (= nigTypeEnergyVal = 1 at δ = α), stronger than mere finiteness and exactly the paper. ✔
- The measure lives on ℝ with zero mass at 0, the paper's ν₀ on ℝ∖{0}. ✔
- α, δ > 0 general (paper's δ = α is an instance); witness α = δ = 1. ✔
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:22Z): none
