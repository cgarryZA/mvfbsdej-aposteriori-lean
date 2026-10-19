### B:ssec:sine: Dissertation.Aposteriori.sineGammaIm
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 99305ea62fd4a2ff5ef9e086d3792e70 (pl-fp-v1:fce511521923683d5c41b7b48a3ebe3e65e0e808f315b7c02f42be2edc53722b)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:54:24Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
# Reading: def:Dissertation.Aposteriori.sineGammaIm
Paper notion (body.tex:1338-1350): in the closed form Y_i = A_i X_i + eps Im(Psi_i e^{i k X_i}),
the complex factor Gamma_i := Psi_i e^{i k X_i} (Psi_i = phi^{N-i}) appears through its imaginary
part (in Y and in U) and its real part (in Z). sineGammaIm must be Im(Psi_i e^{i k x}) as a function
of the state x (and i, N), i.e. Im(Psi_i) cos(k x) + Re(Psi_i) sin(k x); faithful iff equal to this.
At i = N (Psi_N = 1) it is sin(k x), matching g. Alternatively, if Gamma denotes another complex
factor (e.g. e^{i k h0} - 1 in the U-coefficient, or Psi_i alone), the Im part of that exact factor.
Edge cases: the power phi^{N-i} must use the same N and tau = T/N as the grid; complex
exponent/power conventions (natural number power of a complex number) are unproblematic.
Comparison (verdict recorded 2026-10-19T03:51:53Z):
# Comparison: def:Dissertation.Aposteriori.sineGammaIm (BenchmarkSineRemainder.lean:124-126)
Lean: the L²(ν) class of e ↦ sin(k h₀(e)) (h₀(e) its coordinate), shown square-integrable by
|sin x| ≤ |x|.
- My reading: either Im(Ψᵢe^{ikx}) or, "if Gamma denotes another complex factor (e.g.
  e^{ikh₀} − 1 in the U-coefficient)", the Im part of that exact factor. Here Γ is the jump profile
  γ = e^{ikh₀} − 1 and the Lean is Im γ = sin(kh₀), as an element of L²(ν). Matches; it enters
  U = A_{i+1}h₀ + ε Im(c γ) = … + ε(Im c (cos kh₀ − 1) + Re c sin kh₀) exactly as derived.
- Edge: Lp class (ν-a.e.); single mark: the number sin(kh₀).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:54:19Z): none
