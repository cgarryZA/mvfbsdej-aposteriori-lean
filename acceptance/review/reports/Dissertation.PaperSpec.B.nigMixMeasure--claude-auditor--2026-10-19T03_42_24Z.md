### B:sec9:second-moments, B:ssec:nigmark: Dissertation.PaperSpec.B.nigMixMeasure
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ea818ead5580ae3c91c7596cd3cc860e (pl-fp-v1:059b1dd0a9fdc0f71aa3862f8c1e6354188074246851bd2e0d048c42f6146857)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:24Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:52Z):
Reading for def:Dissertation.PaperSpec.B.nigMixMeasure (locked before any Lean is seen)

Paper notion (body.tex l.1478-1482): the normal variance-mixture representation of the
symmetric NIG(alpha,0,0,delta tau) cell increment: sqrt(V) xi with V inverse-Gaussian
(mean delta tau/alpha, shape (delta tau)^2) and xi ~ N(0,1) independent of V. The
"mixture measure" is the law of sqrt(V) xi,
   int_{(0,inf)} N(0, v)(dx) p_IG(v) dv,
which equals NIG(alpha,0,0,delta tau): characteristic function
   exp(tau * delta (alpha - sqrt(alpha^2+u^2))) = exp(tau * int (cos(ue)-1) nu_0(de)),
variance delta tau/alpha.

A faithful Lean definition must be:
- a probability measure on R equal to the IG-mixture of centred Gaussians N(0,v) with the
  mixing density of nigMixDensity (Lean: e.g. a Measure.bind of the IG law with
  v |-> gaussianReal 0 v, or volume.withDensity of the NIG density), parameters (alpha,
  delta*tau);
- with v |-> N(0,v) the Gaussian of VARIANCE v (not standard deviation v);
- if the variance parameter in Lean is NNReal, the coercion of v <= 0 must not matter
  (IG puts no mass on v <= 0);
- or, if the Lean name denotes the mixing law of V itself, it must be the IG probability
  measure with the density of nigMixDensity (restricted to v > 0).
The time/cell scaling delta -> delta tau must enter as in the paper.
Comparison (verdict recorded 2026-10-19T03:41:11Z):
Comparison for def:Dissertation.PaperSpec.B.nigMixMeasure (Sec8NIG.lean:46-48)

Lean: nigMixMeasure α a = volume.withDensity (v ↦ ofReal (nigMixDensity α a v)) on ℝ.

Against the reading: the reading allowed the name to denote either the mixture law of √V ξ or the
mixing law of V. Lean (docstring "positive variance mixing law ... a = δτ") is the mixing law
of V: the inverse-Gaussian law with density nigMixDensity, mean a/α, shape a², no mass on
v ≤ 0. ✓
- It is a probability measure for α, a > 0 (claimed in sec8_nig_mixture as part of the
  statement, not assumed). ✓
- The NIG(α,0,0,δτ) mixture itself is (nigMixMeasure α (δτ)).prod (gaussianReal 0 1) pushed by
  (v, ξ) ↦ √v ξ, used in sec8_nig_mixture; there Real.sqrt of v ≤ 0 is 0 but that set is null. ✓
- Time/cell scaling enters through a = δτ at the use site. ✓
- ofReal truncation only matters at junk parameters. ✓
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the measure is the inverse-Gaussian mixing law of V on ℝ (density 0
on v ≤ 0), and the NIG cell law of √V ξ is formed at the use site as the image of its product
with N(0,1); (2) it is parametrised by α and the cell parameter a, set to δτ at the uses;
(3) the density enters through ENNReal.ofReal, which truncates only at nonpositive parameters
the paper never uses.
Disagreements with the author's review (shown 2026-10-19T03:41:21Z): none
