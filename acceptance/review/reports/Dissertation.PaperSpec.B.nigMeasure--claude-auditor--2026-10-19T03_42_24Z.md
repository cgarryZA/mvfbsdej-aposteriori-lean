### B:sec9:second-moments, B:ssec:nigmark: Dissertation.PaperSpec.B.nigMeasure
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ea818ead5580ae3c8ee4fbf192d7baa8 (pl-fp-v1:95a0e4c9ef922c73b775aaa24cd2edb1e872228522da81deab572c1aaac48d3f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:24Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:52Z):
Reading for def:Dissertation.PaperSpec.B.nigMeasure (locked before any Lean is seen)

Paper notion (body.tex l.1452-1458): the one-type symmetric Normal-inverse-Gaussian Levy
measure
   nu_0(de) := (delta*alpha/pi) * K_1(alpha|e|)/|e| de   on R\{0},
with K_1 the modified Bessel function of the second kind, parameters alpha > 0, delta > 0
(the paper then sets delta = alpha). The full mark space is E = {1..J} x (R\{0}) with
nu = sum_j delta_j (x) nu_0; that is a separate object. Properties claimed: nu_0 infinite,
int|e| nu_0 = inf, int e^2 nu_0 = delta/alpha, symmetric, characteristic exponent
int(cos(ue)-1) nu_0 = delta(alpha - sqrt(alpha^2+u^2)).

A faithful Lean definition must be:
- a measure on R (or on R\{0}, or on a subtype) equal to Lebesgue measure with density
  e |-> (delta*alpha/pi) K_1(alpha|e|)/|e| for e != 0, giving the point 0 mass 0 (if on R,
  any value of the density at e = 0 is harmless since {0} is Lebesgue-null; but it must not
  be an atom at 0);
- parametrised by alpha and delta (or by alpha only if delta = alpha is built in — then it
  is the paper's normalised special case, which is what the paper uses, but the docstring /
  usage should say so);
- the density is nonnegative for alpha, delta > 0; if built with ENNReal.ofReal, negative
  junk values (alpha <= 0, delta <= 0 or K1 junk at nonpositive arguments) are truncated to 0
  — harmless for the paper's parameters alpha, delta > 0;
- the constant must be delta*alpha/pi (not delta/pi, not alpha/pi), and the Bessel
  argument alpha|e| (not |e|, not alpha e).
Comparison (verdict recorded 2026-10-19T03:41:11Z):
Comparison for def:Dissertation.PaperSpec.B.nigMeasure (Sec8NIG.lean:33-39)

Lean: nigMeasure α δ = volume.withDensity (e ↦ ofReal (nigDensity α δ e)), with
nigDensity α δ e = 0 if e = 0, else δ·α/π · nigK1(α|e|)/|e|.

Against the reading:
- Measure on ℝ, absolutely continuous w.r.t. Lebesgue, density (δα/π) K_1(α|e|)/|e| off the
  origin: exactly ν_0(de) of body.tex l.1452-1455. Constant δα/π ✓, Bessel argument α|e| ✓,
  division by |e| ✓.
- Origin: density 0 there and {0} is Lebesgue-null, so ν_0({0}) = 0 (no atom); the measure on ℝ
  is the paper's measure on ℝ∖{0} extended by zero. ✓
- Parameters α, δ kept separate (the paper's general definition before it normalises δ = α);
  the normalisation is applied in sec8_nig_types (nigMeasure α α). ✓
- ENNReal.ofReal: for α, δ > 0 the density is ≥ 0 (nigK1 > 0 on (0,∞)), so nothing is
  truncated; for nonpositive parameters it truncates junk, outside the paper's parameters. ✓
- The full mark measure ν = Σ_j δ_j ⊗ ν_0 is built separately (count on Fin J × nigMeasure). ✓
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) ν_0 is a measure on ℝ rather than on ℝ∖{0}: its density is set to
0 at e = 0 and {0} is Lebesgue-null, so ν_0({0}) = 0 and the restriction to ℝ∖{0} is the paper's
measure; (2) the density enters through ENNReal.ofReal, which changes nothing for α, δ > 0 (the
density is then nonnegative) and only truncates junk at parameters the paper never uses;
(3) α and δ are independent parameters, the paper's later normalisation δ = α being applied
at the use site (nigMeasure α α in sec8_nig_types).
Disagreements with the author's review (shown 2026-10-19T03:41:20Z): none
