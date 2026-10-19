### B:sec9:second-moments, B:ssec:nigmark: Dissertation.PaperSpec.B.nigK1
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 29fbc050c7ff42ca607330a3fe9624a8 (pl-fp-v1:e5d2991885f0773fb7c5e30ccf7332a4e634686181354c62d62fa2c33b49a9bd)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:24Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:52Z):
Reading for def:Dissertation.PaperSpec.B.nigK1 (locked before any Lean is seen)

Paper notion (body.tex §8.1.6 "Infinite activity, sampled exactly", l.1449ff): K_1 is "the
modified Bessel function of the second kind" (of order 1), used in the symmetric NIG Levy
density nu_0(de) = (delta*alpha/pi) K_1(alpha|e|)/|e| de on R\{0}; the paper uses
K_1(z) ~ z^{-1} as z -> 0 (so nu_0 ~ (delta/pi)|e|^{-2} at 0) and the NIG characteristic
exponent/second moment int e^2 nu_0 = delta/alpha.

What a faithful Lean definition must be:
- A real function K1 : R -> R that agrees, for every z > 0, with the standard Macdonald
  function K_1(z). Acceptable equivalent integral representations on z > 0:
  K_1(z) = int_0^infty exp(-z cosh t) cosh t dt,
  K_1(z) = z int_1^infty exp(-z t) sqrt(t^2-1) dt,
  K_1(z) = (z/4) int_0^infty exp(-t - z^2/(4t)) t^{-2} dt, etc.
  (A different order, e.g. K_0, or the first kind I_1, or a missing normalising factor,
  would be wrong.)
- Only arguments alpha|e| with alpha > 0 and e != 0, i.e. z > 0, are used by the paper; any
  junk value at z <= 0 is harmless as long as the measure built from it only evaluates K1
  at positive arguments or on a Lebesgue-null set (e = 0) — check that in nigMeasure.
- If defined by a Lebesgue/Bochner integral, Lean's junk 0 for a non-integrable integrand
  must not occur at z > 0 (the integrand is integrable there), so the value is the true K_1.
- Must be nonnegative (indeed positive) on z > 0 so that the density is a genuine
  nonnegative density (or the ENNReal.ofReal truncation in a withDensity is harmless).
Comparison (verdict recorded 2026-10-19T03:41:11Z):
Comparison for def:Dissertation.PaperSpec.B.nigK1 (Sec8NIG.lean:29-31)

Lean: nigK1 z = ∫_{t ∈ (0,∞)} exp(-z cosh t) cosh t dt (volume restricted to Ioi 0), ℝ → ℝ.

Item by item against the locked reading:
- Order/kind: the standard Macdonald integral K_ν(z) = ∫_0^∞ e^{-z cosh t} cosh(νt) dt at ν = 1.
  Correct order 1, second kind, no missing normalising factor. ✓
- For z > 0 the integrand is continuous and bounded by e^{-z cosh t} cosh t, which decays like
  exp(-z e^t/2) e^t, so it is integrable on (0,∞) and the Bochner integral is the true K_1(z)
  (no junk at positive arguments). ✓
- For z ≤ 0 the integrand is not integrable (≥ cosh t), so Lean returns 0: a junk value outside
  the domain of K_1. The only use is nigDensity α δ e = δα/π · nigK1(α|e|)/|e| for e ≠ 0 (the
  density is set to 0 at e = 0), and every proposition of Sec8NIG quantifies 0 < α, 0 < δ, so
  only positive arguments α|e| > 0 are ever evaluated (the asymptotic statement uses 𝓝[>] 0). ✓
- Positivity on z > 0 (integral of a positive continuous function), so the ENNReal.ofReal in
  nigMeasure does not truncate anything. ✓
Verdict: faithful with representation choices (total function with junk 0 off the domain).
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) K_1 is defined by its standard integral representation
∫_0^∞ e^{-z cosh t} cosh t dt, equal to the modified Bessel function of the second kind of
order 1 for every z > 0; (2) as a total function ℝ → ℝ it takes Lean's junk value 0 for z ≤ 0
(non-integrable integrand), outside K_1's domain. Harmless: it is only evaluated at α|e| with
α > 0 and e ≠ 0 (nigDensity zeroes the origin, all propositions assume 0 < α).
Disagreements with the author's review (shown 2026-10-19T03:41:20Z): none
