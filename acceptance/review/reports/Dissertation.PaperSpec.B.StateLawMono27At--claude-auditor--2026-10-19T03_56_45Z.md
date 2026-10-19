### B:subsec:fulllaw: Dissertation.PaperSpec.B.StateLawMono27At
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash f6d19c76d5a8f2714c3f9bd3fcd4b701 (pl-fp-v1:0b3a2c79cc938b0bae44961c4ee9f6bfd34cad23053fcaaff517d3bcfc22ec69)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:56:45Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
Reading of def:Dissertation.PaperSpec.B.StateLawMono27At
Paper notion: the interior monotonicity inequality of Assumption 2.5 (a displayed inequality of
the assumption; "27" presumably an equation number in a numbering I cannot see) in the state-law
case at a fixed time t: for all F_t-measurable square-integrable tuples Theta, Theta' with their
own state laws Law(X), Law(X'),
  E[<delta b, G^T delta Y> + <delta sigma, G^T delta Z>_F + <-delta f, G delta X> +
    ∫_E <delta h(e), G^T delta U(e)> nu(de)]
  <= -beta1 E[|G^T delta Y|^2 + |G^T delta Z|_F^2 + ||G^T delta U||^2_{L2(nu)}] - beta2 E|G delta X|^2.
A faithful Lean definition: this inequality, at the given t, for every pair of diagonal inputs (the
quantification over random tuples on the given probability space and their own laws, laws taken as
state laws Law(X)), with the pairing = stateLawPairing (unit 28). Quantifying only over
deterministic inputs would be weaker (narrower hypothesis content); over off-diagonal (point,
arbitrary law) pairs, stronger.
Comparison (verdict recorded 2026-10-19T03:47:25Z):
Comparison: def:Dissertation.PaperSpec.B.StateLawMono27At (PaperSpec/B/Sec2StateLawMono.lean:56-75)

Lean: ∀ p, p' ∈ 𝒟_t (strongly ℱ_t-measurable L² tuples with their laws), the state-law pairing at
(Θ, Law X), (Θ', Law X') (Law X = lawP2 P (Θ.1)) is integrable and
E[stateLawPairing] ≤ −β₁ E[|Gᵀ δY|² + |Gᵀ δZ|_F² + ‖Gᵀ δU‖²_{L²(ν)}] − β₂ E|G δX|².
Against my reading: the interior monotonicity inequality of Assumption 2.5 ("(2.7)", the
companion paper's numbering) at a fixed time, state-law case, over all diagonal pairs (random F_t-
measurable L² tuples, not only deterministic ones; not off-diagonal), laws read as Law(X) ✓; RHS
with GX Gᵀ, GZ Gᵀ (= Gᵀ ⊗ I_d on the m×d channel, Frobenius), GU Gᵀ ν (pointwise Gᵀ in L²(ν)) and
GX G ✓. Integrability of the pairing is required (the printed expectation must exist; automatic
under Assumption 2.3 for L² inputs) — same form as the full-tuple Mono27At.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:56:40Z): none
