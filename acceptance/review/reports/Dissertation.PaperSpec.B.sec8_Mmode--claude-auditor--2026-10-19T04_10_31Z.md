### B:sec8:Mmode: Dissertation.PaperSpec.B.sec8_Mmode
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1a6748406a4d2691c (pl-fp-v1:ebec8185ab7ef3caa9dea0978371d31016ac7faa9afd9bd269af0e63be5f105d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:10:31Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:43Z):
Reading (locked before any Lean): sec8_Mmode — body.tex:1218-1222.

Claim: for the affine benchmark (M^pi = 0), perturbing only the M-channel (candidate =
exact tuple except M^, admissible) gives D_pi = E_pi = E|M^_N|^2.
General form: for any model and exact solution, a candidate equal to the exact tuple except
M^ = M^pi + M (M admissible, M_0 = 0) has D_pi = E_pi = E|M_N|^2 (= E|M^_N - M^pi_N|^2); with
M^pi = 0 this is E|M^_N|^2.
Faithful statement: equalities D_pi = E_pi and both = the M energy, with the M-channel
admissible (martingale so that max_i E|M_{i+1}|^2 = E|M_N|^2) and the exact tuple an exact solution
(so its residuals vanish). Broader versions are fine with the affine benchmark as instance.
Comparison (verdict recorded 2026-10-19T04:03:06Z):
Comparison: sec8_Mmode (Sec8MMode.lean:43-58).
- Setting: any model C (broader than the affine benchmark) with an exact discrete solution Theta^pi
  (IsScheme + Follows) whose orthogonal martingale vanishes (M^pi = 0 — the affine benchmark's
  property, its own unit sec8_affine_M_zero); candidate Theta with X, Y and (Z, U) equal to those of
  Theta^pi and an arbitrary admissible M (element of S_pi): an M-only perturbation.
- Conclusion: D_pi = E_pi = sum_c E|M_c,N|^2 = E|M^_N|^2 — equal estimator and error, equal to the
  M energy. Exactly the printed "D_pi = E_pi = E|M^_N|^2".
- Instance: the linear benchmark (M^pi = 0); witness sec8_Mmode_hypotheses.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:10:23Z): none
