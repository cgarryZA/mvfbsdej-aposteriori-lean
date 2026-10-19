### B:rem:nodewise: Dissertation.Aposteriori.Spec.yAbsYPerturbAt
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 6ff6baf030b0e257f5bf3ec407d2478d (pl-fp-v1:c0f0b99dd4728c60a66730ea125047624d4b55bd0c336e3073f8fde021ae41b1)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:30Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:40Z):
# Reading: def:Dissertation.Aposteriori.Spec.yAbsYPerturbAt
Paper notion (Remark 3.2, body.tex:396-406): the perturbation that "replace[s] b at the single time
T/2 by b(T/2,theta,mu)+y|y|". As a definition parametrised by a time t0 ("PerturbAt"), it must be
the drift perturbation term
  (t, theta, mu) |-> if t = t0 then y*|y| else 0      (scalar case m=n=d=1, y the Y-component of theta),
law-free, valued in R^n = R, added to b only (the other coefficients sigma, h, f, g receive zero
perturbation). Used with t0 = T/2. If the definition instead returns a whole perturbed coefficient
record, then it must equal the given coefficients except b(t0,.,.) + y|y| at t = t0.
Edge cases: the perturbation must vanish at every t != t0 (so it is supported on the single
Lebesgue-null time {t0}); it must be y|y| (odd, |.|-growth quadratic), which gives
db = 2r^2 at (0,r,0,0) vs (0,-r,0,0) on top of the linear part; it must not depend on mu.
Comparison (verdict recorded 2026-10-19T03:40:12Z):
# Comparison: def:Dissertation.Aposteriori.Spec.yAbsYPerturbAt (Rem32YAbsY.lean:63-68)
Lean: a Coeffs ν 1 1 d record with b t θ _ = if t = T/2 then toLp (fun _ => θ.2.1 0 * |θ.2.1 0|)
else 0; σ = h = f = 0; g = 0.
- My reading: the drift perturbation 1_{t = t0} y|y| with t0 = T/2, law-free, zero in the other
  coefficients. Here the time is fixed to T/2 from the argument T (exactly the remark's use).
  y = θ.2.1 0, the single coordinate of the Y-channel ℝ¹. Matches.
- Vanishes at every t ≠ T/2; law-free; y|y| (odd, not y²). Matches.
- The g := 0 field is not used: Coeffs.perturb keeps the baseline's g. Harmless.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:52:26Z): none
