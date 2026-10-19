### B:ssec:nigmark: Dissertation.PaperSpec.B.sec8_nig_mixture
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba19a3b5c371868d425 (pl-fp-v1:78800f447316394def43e59aa2024a6d47c3458b6a7a51d698de1044fe421b69)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:19Z):
Reading for spec:Dissertation.PaperSpec.B.sec8_nig_mixture (§8.1.6: the variance mixture is a
probability law with the exact NIG cell characteristic function; the product law supplies
independence of V and ξ). Source body.tex:1488-1493.

Setting: α > 0, δ > 0 (δ = α in the paper), cell length τ > 0. NIG(α, β=0, μ=0, δτ) has
characteristic function φ(u) = exp(δτ(α - √(α^2 + u^2))) = exp(τ ∫(cos(ue) - 1) ν_0(de)).
Normal variance mixture: increment = √V ξ, V inverse-Gaussian with mean δτ/α and shape (δτ)^2
(the IG mixing law of the symmetric NIG with γ = √(α^2 - β^2) = α), ξ ~ N(0,1) independent of V.
Conclusions:
 (a) the law of √V ξ under the product law IG ⊗ N(0,1) (i.e. Measure.map (v, x) ↦ √v x of the
     product) is a probability measure;
 (b) its characteristic function equals exp(δτ(α - √(α^2 + u^2))) for every u ∈ R (the exact
     NIG(α,0,0,δτ) law, equivalently the cell exponent τ·δ(α - √(α^2+u^2)));
 (c) under the product law, V and ξ (the coordinates) are independent.
The IG law must be the genuine one (density (δτ)/√(2π) v^{-3/2} exp(-(α v - δτ)^2/(2v)) on
v > 0, i.e. IG(mean δτ/α, shape (δτ)^2)), and must itself be a probability measure. Quantifiers:
all u ∈ R, all τ > 0 (or the specific cell length), α, δ > 0. "(V, ξ) independent across types"
belongs to the independent-types clause, not this one.
Comparison (verdict recorded 2026-10-19T03:51:35Z):
Comparison for spec:Dissertation.PaperSpec.B.sec8_nig_mixture (PaperSpec/B/Sec8NIG.lean:81-91).

Lean: ∀ α δ τ > 0, with IG := nigMixMeasure α (δτ) (density (a/√(2πv³)) exp(aα − a²/(2v) − α²v/2) on
v > 0, a = δτ, i.e. IG(mean δτ/α, shape (δτ)²) — the same as my reading's density after expanding
−(αv − a)²/(2v)):
  (1) IsProbabilityMeasure IG;
  (2) ∀ u, ∫ exp(−u²v/2) dIG(v) = exp(δτ(α − √(α²+u²)));
  (3) ∀ u, ∫ exp(i u √v x) d(IG ⊗ N(0,1))(v, x) = exp(δτ(α − √(α²+u²))).
Against my reading:
- (a) the mixture is a probability law: (1) makes the mixing law a probability measure; with
  gaussianReal 0 1 the product, hence the law of √V ξ, is one. ✔
- (b) exact NIG(α,0,0,δτ) cell characteristic function of √V ξ for every u: (3), the characteristic
  function computed under the product law (√v harmless at v ≤ 0, where IG has no mass); (2) is the
  conditional (Laplace-transform) form. ✔ It matches τ times the exponent of sec8_nig_exponent.
- (c) independence of V and ξ: encoded by taking their joint law to be the product IG ⊗ N(0,1), which
  is what "the product law supplies independence" says; under a product law the coordinates are
  independent (no separate IndepFun conjunct, none needed for the claim's use).
- IG and N(0,1) are genuine (IG by explicit density, Mathlib's gaussianReal). α, δ, τ > 0 general. ✔
- Witness α = δ = 1 (τ free, > 0). Not vacuous.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:23Z): none
