### B:sec9:second-moments, B:ssec:nigmark: Dissertation.PaperSpec.B.nigDensity
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash b36ac5132ab71a9ce7f5e787fa567baf (pl-fp-v1:7fefa7d803bba435b05e9472c77ab7ff13b04f1820c5c9f9c043402eb1d37a97)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:36Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:19Z):
PaperSpec.B.nigDensity.  Paper (body.tex §8.1.6 B:ssec:nigmark, appendix figure B:fig:jumpenergy):
the symmetric Normal-inverse-Gaussian Levy measure on R \ {0}
    nu_0(de) := (delta alpha / pi) * K_1(alpha |e|) / |e|  de,
with K_1 the modified Bessel function of the second kind of order 1, parameters alpha > 0,
delta > 0 (the paper then sets delta = alpha to normalise int e^2 nu_0 = delta/alpha = 1).
So nigDensity must be the Lebesgue density e |-> (delta*alpha/pi) * K_1(alpha*|e|) / |e| for
e != 0.  Requirements for a faithful definition:
 * K_1 must be the genuine modified Bessel function of the second kind of order 1, e.g.
   K_1(z) = int_0^inf exp(-z cosh t) cosh t dt for z > 0 (or any equivalent standard formula:
   K_1(z) = z int_1^inf exp(-z s) sqrt(s^2-1) ds, or (z/4)... ); NOT the first-kind I_1, not
   K_0, not an asymptotic approximation like 1/z.
 * Constant delta*alpha/pi (with pi = Real.pi), argument alpha*|e| (absolute value, symmetric
   density), division by |e|.
 * At e = 0: the measure lives on R \ {0}; any value at 0 is harmless since {0} is Lebesgue-null
   (Lean's x/0 = 0 gives 0 there if K_1(0) is junk-finite).  Negative/zero parameters: the paper
   only uses alpha, delta > 0; junk values there harmless if unused.
 * If valued in ENNReal (via ofReal) for use with withDensity, ofReal is fine since the density is
   nonnegative for alpha, delta > 0 (K_1 > 0 on (0, inf)).
 * The parameters must be in the paper's order/meaning (alpha = tail parameter, delta = scale),
   and if the definition fixes delta = alpha it must say so; the paper's density is with general
   delta and then delta = alpha.
 * The integral of the density over R\{0} is infinite and int e^2 nu_0 = delta/alpha; these are
   consequences (claims of §8.1.6), not part of the definition.
Comparison (verdict recorded 2026-10-19T03:43:44Z):
Lean (PaperSpec/B/Sec8NIG.lean:33): nigDensity α δ e = if e = 0 then 0 else
  δ * α / π * nigK1 (α * |e|) / |e|,  nigK1 z = ∫_{t>0} exp(−z cosh t) cosh t dt.
* formula: ((δα/π) K_1(α|e|))/|e| — the paper's (δα/π) K_1(α|e|)/|e| (body.tex §8.1.6), with
  general δ (the paper then sets δ = α; the definition keeps the printed general form).  Parameter
  order (α, δ, e) is a naming choice; α is the tail parameter inside K_1, δ the scale.  Matches.
* K_1: nigK1 is the standard integral representation K_ν(z) = ∫_0^∞ e^{−z cosh t} cosh(νt) dt at
  ν = 1, valid (integrable) for z > 0; not I_1, not K_0, not an asymptote.  For α > 0, e ≠ 0 the
  argument α|e| > 0, so the genuine K_1 is used.
* e = 0 set to 0: {0} is Lebesgue-null and excluded in the paper.  For z ≤ 0 the Bochner integral
  of a non-integrable function is 0 (junk); all statements assume 0 < α, 0 < δ.  The measure is
  built with ENNReal.ofReal (nigMeasure), fine since the density is ≥ 0 for α, δ > 0.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. The density is set to 0 at e = 0, a Lebesgue-null point the paper excludes (ν_0 lives on ℝ∖{0}).
2. nigK1 is a Bochner integral, so for z ≤ 0 (non-integrable integrand) it is the junk value 0;
   the density is evaluated there only when α ≤ 0, which no statement allows (all assume
   0 < α, 0 < δ).
3. δ is kept general (the paper prints the general density and then normalises δ = α).
Disagreements with the author's review (shown 2026-10-19T03:44:00Z): none
