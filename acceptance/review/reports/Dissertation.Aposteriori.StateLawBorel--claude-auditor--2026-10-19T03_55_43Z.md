### B:subsec:fulllaw: Dissertation.Aposteriori.StateLawBorel
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 982ba704fd7e50f20000000000000000 (pl-fp-v1:06063d75a10376178c2491e86db315cb71092f71da6b909805b28806d15966b0)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:55:43Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:40Z):
Reading of def:Dissertation.Aposteriori.StateLawBorel
Paper notion: in the state-law case (§2.3: law argument restricted to Law(X_s), Wasserstein on
P2(R^n)), the coefficients b, sigma, h, f : [0,T] x H x P2(R^n) -> (R^n, R^{n x d}, L2(nu;R^n), R^m)
and g : R^n x P2(R^n) -> R^m are "deterministic jointly Borel functions of their displayed
arguments" (body.tex 180-181), with the jump coefficient read through a jointly measurable
representative h(t, theta, e, rho).
A faithful Lean definition: a structure (StateLawBorel) bundling joint (Borel) measurability of
each state-law coefficient in (t, theta, rho) — with the Borel sigma-algebra of the W2 topology on
P2(R^n) (or an equivalent standard measurable structure on laws) — and of g in (x, rho), and for h
joint measurability including the mark (or Borel measurability as an L2(nu)-valued map). It must
not impose more (e.g. continuity) than joint measurability; the measurable structure on the space
of laws must be one under which the paper's coefficients (e.g. mean-dependent ones) are measurable.
Comparison (verdict recorded 2026-10-19T03:45:11Z):
Comparison: def:Dissertation.Aposteriori.StateLawBorel (Aposteriori/StateLawTransfer.lean:82-111)

Lean: a structure over T and state-law coefficients b̃, σ̃, h̃, f̃ : ℝ → H → P₂(ℝⁿ) → (ℝⁿ, ℝ^{n×d},
L²(ν;ℝⁿ), ℝᵐ) and g : ℝⁿ → P₂(ℝⁿ) → ℝᵐ, with fields: each (t, θ, ρ) ↦ ψ̃(t, θ, ρ) Borel measurable
on [0,T] × H × P2W(ℝⁿ) (Borel σ-algebra of the product topology, P₂ with the W₂ metric topology),
h̃ as a map into L²(ν; ℝⁿ) with its Borel σ-algebra; (x, ρ) ↦ g(x, ρ) Borel on ℝⁿ × P2W(ℝⁿ).
Against my reading: joint Borel measurability of each coefficient in its displayed arguments,
deterministic maps, with the law space carrying the W₂ topology — the paper's "deterministic
jointly Borel functions of their displayed arguments" in the state-law case; nothing stronger
(no continuity). It mirrors the full-tuple JointBorel (Spec/Assumptions.lean:68) with P₂(H) replaced
by P₂(ℝⁿ). The topology of H (max-of-channels norm) equals the Hilbert-norm topology, so the Borel
σ-algebra is the paper's. h̃ measurable as an L²(ν)-valued map is the reading the paper's
"h(t,θ,μ) ∈ L²(ν;ℝⁿ)" supports. Mean-dependent coefficients (continuous in W₂) are measurable, so
the class contains the paper's benchmarks.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:55:35Z): none
