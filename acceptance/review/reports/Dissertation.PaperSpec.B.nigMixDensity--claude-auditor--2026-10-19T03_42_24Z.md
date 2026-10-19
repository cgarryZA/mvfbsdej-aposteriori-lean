### B:sec9:second-moments, B:ssec:nigmark: Dissertation.PaperSpec.B.nigMixDensity
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash b36ac5132ab71a9cb7c82b4e70b402a7 (pl-fp-v1:f9b07397e6ca70cfa61d4fb206295e28df932e72d6c7d364df1ad2a952b9b6f4)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:24Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:52Z):
Reading for def:Dissertation.PaperSpec.B.nigMixDensity (locked before any Lean is seen)

Paper notion (body.tex l.1478-1482): "Each type's cell increment therefore has the
NIG(alpha,0,0,delta tau) law. In its normal variance-mixture representation the increment is
sqrt(V) xi, where V is inverse-Gaussian and xi is standard normal; the pairs (V,xi) are
independent across types."  The "mixing density" of that representation is the density of V.

For NIG(alpha, beta=0, mu=0, delta') with delta' = delta*tau (cell length tau), the mixing law
of V is the inverse-Gaussian law with mean delta'/alpha and shape delta'^2, i.e. on v > 0
   p(v) = delta'/sqrt(2 pi) * v^{-3/2} * exp(delta' alpha - (delta'^2/v + alpha^2 v)/2)
        = sqrt(lambda/(2 pi v^3)) exp(-lambda (v - m)^2/(2 m^2 v)),  m = delta'/alpha,
          lambda = delta'^2,
and p(v) = 0 for v <= 0. (Equivalently: the first-passage density of a Brownian motion with
drift alpha to level delta'.)

A faithful Lean definition must be:
- a function of v (with parameters alpha, delta' — or alpha, delta and the time tau)
  equal to the above IG density for v > 0 and 0 (or irrelevant, if only used through a
  measure restricted to v > 0) for v <= 0;
- with the correct dependence on the time/cell parameter: delta' = delta*tau scales
  BOTH the mean (delta tau/alpha) and the shape ((delta tau)^2); a density with mean
  delta/alpha regardless of tau would be the time-1 law only;
- integrate to 1 over (0,inf) (a probability density), with mean delta'/alpha (so
  E[V] = delta' / alpha, and Var(sqrt V xi) = E V = delta tau / alpha, matching
  tau * int e^2 nu_0 = tau delta/alpha).
If instead the Lean name denotes the NIG density of the mixture sqrt(V) xi itself, it must
be x |-> (alpha delta'/pi) e^{delta' alpha} K_1(alpha sqrt(delta'^2 + x^2))/sqrt(delta'^2+x^2).
Either way the object is a probability density determined by (alpha, delta tau).
Comparison (verdict recorded 2026-10-19T03:41:11Z):
Comparison for def:Dissertation.PaperSpec.B.nigMixDensity (Sec8NIG.lean:41-44)

Lean: nigMixDensity α a v = if 0 < v then a/√(2π v³) · exp(aα − a²/(2v) − α² v/2) else 0.

Against the reading (IG mixing density of V for NIG(α,0,0,δτ), mean δτ/α, shape (δτ)²):
- With a = δτ: a/√(2πv³) · exp(aα − a²/(2v) − α²v/2) = √(λ/(2πv³)) exp(−λ(v−m)²/(2m²v)) with
  λ = a², m = a/α (expand: −α²(v − a/α)²/(2v) = −α²v/2 + aα − a²/(2v)). Exactly the reading's
  formula. ✓ Mean a/α, shape a², as the docstring says. ✓
- Zero for v ≤ 0. ✓
- Cell scaling: the parameter a is the cell parameter; nigMixMeasure's docstring and the
  proposition sec8_nig_mixture instantiate a = δ·τ, so both mean and shape scale with τ. ✓
- For a ≤ 0 or α ≤ 0 the formula is junk (negative or non-normalised), outside the paper's
  parameters (all uses assume 0 < α, 0 < δ, 0 < τ). ✓
- It is the mixing density (of V), not the NIG density of √V ξ; the reading allowed either, and
  the mixture is formed in sec8_nig_mixture via the product with N(0,1). ✓
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the density is parametrised by α and a single cell parameter a,
which the uses set to a = δτ (so mean δτ/α and shape (δτ)², the IG law of the NIG(α,0,0,δτ)
variance mixture); (2) it is a total function, 0 for v ≤ 0 (where IG has no mass) and junk for
nonpositive α or a, parameters the paper never uses (every proposition assumes α, δ, τ > 0).
Disagreements with the author's review (shown 2026-10-19T03:41:21Z): none
