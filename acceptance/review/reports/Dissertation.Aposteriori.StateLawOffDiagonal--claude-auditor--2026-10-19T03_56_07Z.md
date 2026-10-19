### B:subsec:fulllaw: Dissertation.Aposteriori.StateLawOffDiagonal
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ef82e149e32353f40000000000000000 (pl-fp-v1:11c6df54bc0da90aaa50b10f4b5d27d272777c13f22a56b5e7c6aca311b4a7a1)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:56:07Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
Reading of def:Dissertation.Aposteriori.StateLawOffDiagonal
Paper notion: Assumption C.1 (Off-diagonal law regularity; scoring only) in the state-law case:
there is L_mu < ∞ such that for every t in [0,T], theta in H and rho, rho' in P2(R^n),
  ||psi(t, theta, rho) - psi(t, theta, rho')|| <= L_mu W2(rho, rho'),  psi in {b, sigma, h, f},
in the coefficient norms of Assumption 2.3, together with |g(x, rho) - g(x, rho')| <= L_mu W2(rho,
rho') for all x in R^n.
A faithful Lean definition: a structure with field(s) asserting exactly these bounds for every
t in [0,T] (not a.e.), every point theta, every pair of laws (point fixed, law free), for the
four interior coefficients and g, with a common constant L_mu (>= 0 or < ∞).
Comparison (verdict recorded 2026-10-19T03:46:00Z):
Comparison: def:Dissertation.Aposteriori.StateLawOffDiagonal (Aposteriori/StateLawTransfer.lean:259-279)

Lean: structure with four fields: for ψ ∈ {b̃, σ̃, h̃, f̃}, ∀ t ∈ [0,T], ∀ θ ∈ H, ∀ ρ, ρ' ∈ P₂(ℝⁿ),
‖ψ̃(t, θ, ρ) − ψ̃(t, θ, ρ')‖ ≤ L_μ W₂(ρ, ρ') (w2P, Euclidean W₂ on P₂(ℝⁿ)), coefficient norms
Euclidean / Frobenius / L²(ν) / Euclidean.
Against my reading: the interior bound of Assumption C.1 in the state-law case exactly: every t in
[0,T] (not a.e.), point fixed and law free, common constant L_μ. ✓ The g bound of C.1 is not a field
(the docstring calls this the interior bound); g is already a state-law map, so its bound is the
same as in the full-tuple C.1 (TerminalOffDiagonalLawLipschitz in the repository) and is supplied
separately where C.1 is assembled. As the interior part, the definition is the paper's notion.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:56:01Z): none
