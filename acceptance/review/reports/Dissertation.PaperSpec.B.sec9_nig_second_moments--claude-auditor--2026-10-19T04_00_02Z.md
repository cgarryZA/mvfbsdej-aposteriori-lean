### B:sec9:second-moments: Dissertation.PaperSpec.B.sec9_nig_second_moments
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1723b89a0c1719452 (pl-fp-v1:35c735076cec8ba5a1d06260ed4dd2193cc76814edd2b762a8444406e8102176)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:19Z):
Reading for spec:Dissertation.PaperSpec.B.sec9_nig_second_moments (§9.1.6: the exactly sampled
NIG increments have the second moments required by Definition 3.3 over the type profiles).
Source body.tex:1948-1952 with §8.1.6 and Def 3.3.

Setting: J types, ν = Σ_j δ_j ⊗ ν_0, δ = α; per cell of length τ, the type increments
I_j = ∫ q_j ΔÑ_i, sampled exactly as independent NIG(α,0,0,δτ) variables (= √V_j ξ_j,
independent across types), independent of ΔW_i and of F_{t_i}. Definition 3.3 identities over
the span of the type profiles q_j (integrands a = Σ c_j q_j, a' = Σ c'_j q_j with c, c'
F_{t_i}-measurable or deterministic): E_i[∫ a ΔÑ_i] = 0, E_i[(∫aΔÑ)(∫a'ΔÑ)^T] = τ ∫ a a'^T dν,
E_i[ΔW (∫ aΔÑ)^T] = 0.
Conclusion (core, "second moments"): the sampled increment vector (I_1, ..., I_J) has
E I_j = 0 and E[I_j I_k] = τ ⟨q_j, q_k⟩_{L^2(ν)} = τ δ_jk (each NIG(α,0,0,δτ) has mean 0 and
variance δτ/α = τ at δ = α; independence gives zero cross moments), hence for coefficient
vectors c, c': E[Σ c_j I_j] = 0 and E[(Σ c_j I_j)(Σ c'_k I_k)] = τ Σ c_j c'_j = τ ⟨a, a'⟩_{L^2(ν)}.
A faithful statement must derive these moments from the actual NIG cell law (or the
variance-mixture representation), not assume them; mean zero and the covariance τ·Gram are
required; orthogonality to ΔW (independence) may be included or covered by the protocol.
Edge: integrability (NIG has all moments; must not be junk), the variance must be δτ/α
evaluated at δ = α (= τ), consistent with the Gram δ_jk of §8.1.6.
Comparison (verdict recorded 2026-10-19T03:52:50Z):
Comparison for spec:Dissertation.PaperSpec.B.sec9_nig_second_moments
(PaperSpec/B/Sec9SecondMoments.lean:49-62).

Lean: ∀ α δ τ > 0, ∀ J, ∀ c c' : Fin J → ℝ, with S := Π_j (IG(δτ) ⊗ N(0,1)) (independent types) and
inc a p := Σ_j a_j √V_j ξ_j:
  E_S[inc c] = 0 ∧ E_S[inc c · inc c'] = τ ∫ (c_{q.1} q.2)(c'_{q.1} q.2) d(count ⊗ ν₀).
Against my reading:
- The sampled increments are derived from the actual sampler law (product over types of the
  IG ⊗ N(0,1) variance mixture whose characteristic function is the exact NIG cell law,
  sec8_nig_mixture), not assumed moments. ✔
- Mean zero for every profile combination Σ c_j q_j. ✔
- Covariance: E[(Σ c_j I_j)(Σ c'_k I_k)] = τ ⟨Σ c_j q_j, Σ c'_j q_j⟩_{L²(count⊗ν₀)} — the τ·Gram identity
  of Definition 3.3 over the span of the type profiles (j,e) ↦ c_j e; it holds with general δ (both
  sides equal τ(δ/α)Σ c_j c'_j), and at δ = α this is τ Σ c_j c'_j as in §8.1.6. ✔
- Junk: the integrands are integrable (E|√V ξ|² = E V < ∞), and the nonzero cross-moment value forces
  integrability anyway, so the Bochner integrals are genuine. ✔
- Representation: one cell in isolation with deterministic profile coefficients and unconditional
  moments; Def 3.3 states conditional moments for F_{t_i}-measurable integrands, which reduce to
  these because the cell increment is drawn independently of F_{t_i} (coefficients frozen). The
  Brownian cross moment E_i[ΔW (∫a ΔÑ)ᵀ] = 0 is not part of this statement; it is a property of the
  independent sampling of the jump and Brownian drivers rather than of "the driver's second moments
  over the feature span" that the clause concerns.
- Witness α = δ = τ = 1. Not vacuous.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) a single cell with deterministic profile coefficients c, c' and
unconditional moments, in place of the conditional identities E_i[·] for F_{t_i}-measurable
integrands — equivalent because the sampled cell increment is independent of F_{t_i} (freeze the
coefficients); (2) the Brownian cross moment of Def 3.3 is not included — it follows from the
independent sampling of the jump and Brownian increments, while the clause is about the jump
driver's own second moments over the type-profile span; (3) general δ (the paper's δ = α is an
instance; the identity is the τ·Gram form either way).
Disagreements with the author's review (shown 2026-10-19T03:58:23Z): Minor: the author calls it faithful without qualification; I record representation choices the
review should mention: a single cell with deterministic profile coefficients and unconditional
moments in place of Def 3.3's conditional identities for F_{t_i}-measurable integrands (equivalent
because the sampled increment is independent of F_{t_i}), and the Brownian cross moment
E_i[ΔW (∫a ΔÑ)ᵀ] = 0 of Def 3.3 is not part of the statement (it follows from the independent
sampling of the drivers, not from the jump driver's second moments the clause is about).
