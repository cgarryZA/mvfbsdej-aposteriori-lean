### B:ssec:sine: Dissertation.Aposteriori.sineZbar
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 18eb469130579b59fa5c6a493a9065ce (pl-fp-v1:678e57f3f368331541f2c6e5ffc957d9410921f815bd710d7ab17921591f7944)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:54:49Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
# Reading: def:Dissertation.Aposteriori.sineZbar
Paper notion (body.tex:1346-1350, Lemma 3.4): the exact Brownian integrand of the sine benchmark,
Z^pi_i = tau^{-1} E_i[Y_{i+1} dW_i^T]. With dX_i = sigma0 dW_i + h0 dNt_i and
E[e^{i k sigma0 dW} dW] = i k sigma0 tau e^{-k^2 sigma0^2 tau/2}:
  Z_i = A_{i+1} sigma0 + eps k sigma0 Re(Psi_i e^{i k X_i})
(using Psi_{i+1} phi = Psi_i). A faithful sineZbar must equal this as a function of (i, x) (with
A_{i+1} = a + beta2 (T - t_{i+1}), the factor k sigma0, and the real part Re(Psi_i e^{ikx})); in
a d-dimensional representation, the row vector this times the unit Brownian direction.
Comparison (verdict recorded 2026-10-19T03:51:53Z):
# Comparison: def:Dissertation.Aposteriori.sineZbar (BenchmarkSineIntegrand.lean:98-106)
Lean: Z̄ᵢ = A_{i+1}(σ₀, h₀) + εkσ₀ Re c · (1, 0) + ε Im c · (0, cos(kh₀) − 1) + ε Re c · (0, sin(kh₀))
in ℝ¹ ⊕₂ L²(ν), A_{i+1} = a + β₂(T − (i+1)T/N), c = sineRot at node i = Ψᵢe^{ikXᵢ}.
- My reading: Zᵢ = A_{i+1}σ₀ + εkσ₀ Re(Ψᵢe^{ikXᵢ}). The Brownian coordinate of the Lean's pair is
  exactly this (A_{i+1}σ₀ + εkσ₀ Re c). The pair also carries the jump coordinate
  A_{i+1}h₀ + ε(Im c (cos kh₀ − 1) + Re c sin kh₀) = A_{i+1}h₀ + ε Im(c(e^{ikh₀} − 1)) = the exact Uᵢ
  of Lemma 3.4 I derived. So sineZbar is the exact pair (Zᵢ, Uᵢ) in the integrand space, not Zᵢ
  alone — a bundling choice; both components are the paper's closed forms.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. sineZbar bundles the exact Brownian integrand Zᵢ = A_{i+1}σ₀ + εkσ₀ Re(Ψᵢe^{ikXᵢ}) and the exact
   jump integrand Uᵢ = A_{i+1}h₀ + ε Im(Ψᵢe^{ikXᵢ}(e^{ikh₀} − 1)) into one element of ℝ¹ ⊕₂ L²(ν)
   (the integrand space of the step); its two coordinates are the paper's closed forms from
   Lemma 3.4, so nothing is lost or added.
2. The jump profile is general (h₀ ∈ L²(ν)); the single-mark formula is the instance.
Disagreements with the author's review (shown 2026-10-19T03:54:45Z): none
