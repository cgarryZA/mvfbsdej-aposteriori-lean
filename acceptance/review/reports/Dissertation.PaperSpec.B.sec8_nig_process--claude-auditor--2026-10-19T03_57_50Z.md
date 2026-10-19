### B:ssec:nigmark: Dissertation.PaperSpec.B.sec8_nig_process
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1ccfc90b09dbe8403 (pl-fp-v1:3caeaff9eac439fd793111a6ba8bd066a55962d0e04167f1022b08c94f5ac59d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:57:50Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
Reading of spec:Dissertation.PaperSpec.B.sec8_nig_process
Clause: "A single NIG type: compensated cutoff convergence, zero mean, correct variance, and
equality in law with the variance-mixture sampler."
Paper (§8.1.6): nu0(de) = (delta alpha/pi) K_1(alpha|e|)/|e| de on R\{0} (alpha, delta > 0; the
paper sets delta = alpha); int e^2 nu0 = delta/alpha; int|e| nu0 = ∞. For a Poisson random measure
N with intensity dt ⊗ nu0 on one type: the cell jump integral is the L2 limit as eta -> 0 of the
compensated integrals over {|e| > eta}, ∫_{(t_i,t_{i+1}] x {|e|>eta}} e Ñ(ds,de) (which by
symmetry equal the uncompensated ones); the limit has mean 0 and variance tau ∫ e^2 nu0 = tau
delta/alpha; its law is NIG(alpha, 0, 0, delta tau), which equals the law of sqrt(V) xi with V
inverse-Gaussian (mean delta tau/alpha, shape (delta tau)^2 in the standard parametrisation) and
xi ~ N(0,1) independent of V.

A faithful formal statement must contain, for one type (alpha, delta > 0, tau > 0):
(1) L2 convergence (as eta -> 0+) of the truncated compensated integrals of e against the
    compensated PRM over the cell (with genuine PRM hypotheses: Poisson counts, independence on
    disjoint sets, intensity tau·nu0);
(2) the limit has mean zero;
(3) its variance is tau ∫ e^2 nu0(de) = tau delta/alpha (with nu0 the NIG Lévy density, K_1 the
    modified Bessel function);
(4) its law equals the law of sqrt(V) xi, V ~ IG with the right parameters, xi ~ N(0,1)
    independent (equivalently NIG(alpha,0,0,delta tau)), e.g. via equality of characteristic
    functions exp(tau delta(alpha - sqrt(alpha^2 + u^2))).
Taking as hypotheses facts that are the substance (e.g. the char. exponent identity
∫(cos(ue)-1) nu0 = delta(alpha - sqrt(alpha^2+u^2)), or that the limit exists) would make the
statement narrower/weaker; a hypothesis that Lévy measure is given abstractly with assumed
moments would not be "the NIG" type.
Comparison (verdict recorded 2026-10-19T03:50:34Z):
Comparison: spec:Dissertation.PaperSpec.B.sec8_nig_process (PaperSpec/B/Sec8NIGProcess.lean:29-43)

Lean: ∀ α, δ > 0: nigMeasure α δ is σ-finite, and for every probability space, every Poisson random
measure N with intensity dt ⊗ ν₀ (ν₀ = nigMeasure α δ on ℝ), every cell 0 ≤ a < b, with
J = compensatedProfile N (e ↦ e) a b (the compensated integral ∫_{(a,b]×ℝ} e Ñ(ds,de), an L² limit):
J ∈ L²; E J = 0; E J² = (b − a) δ/α; the truncated compensated integrals of e·1_{|e|>η} converge to J
in L² as η → 0⁺; and Law(J) = Law(√V ξ) with (V, ξ) ~ nigMixMeasure α (δ(b − a)) ⊗ N(0,1).
Definitions checked: nigK1 z = ∫_0^∞ e^{−z cosh t} cosh t dt (the standard integral of K₁);
nigDensity = (δα/π) K₁(α|e|)/|e| off 0 (zero at 0, a null set) — the printed ν₀; nigMixDensity
α a v = a/√(2πv³) exp(aα − a²/(2v) − α²v/2) = the inverse-Gaussian density with mean a/α and shape a²
(expanding −a²(v − a/α)²/(2(a/α)²v)), i.e. for a = δτ exactly the mixing law of NIG(α, 0, 0, δτ). ✓
Against my reading: (1) compensated cutoff L² convergence ✓; (2) zero mean ✓; (3) variance
τ ∫ e² ν₀ = τ δ/α ✓ (τ = b − a); (4) equality in law with the variance-mixture sampler √V ξ, V
inverse-Gaussian, ξ standard normal independent (product measure) ✓. The genuine PRM structure
(Poisson counts, independence) of LevyStochCalc, not an assumed abstract increment. None of the
substance is taken as a hypothesis (the Lévy exponent identity is not assumed). General α, δ > 0
(the paper's single-type claims are stated with general δ; δ = α is a later normalisation). A
single type = a PRM with intensity ν₀ on ℝ (ν₀{0} = 0, so the marks are effectively ℝ \ {0}).
Witness: σ-finiteness and the existence of a PRM with intensity nigMeasure 1 1.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:57:35Z): none
