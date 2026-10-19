### B:ssec:sine: Dissertation.PaperSpec.B.sec8_sine_nonzero_M
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba14ddbbf3f50c856ee (pl-fp-v1:4226af2042b58d5625691eff09b864515087c0eac50b057edad5d8d49c303191)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:09:24Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:42Z):
Reading (locked before any Lean): sec8_sine_nonzero_M — body.tex:1337-1340.

Claim: for the sine-terminal benchmark (X_{i+1} = X_i + sigma0 DeltaW_i + h0 DeltaN~_i,
f = beta2 x, g = a x + eps sin(k x)), the exact discrete solution's Kunita–Watanabe remainder M^pi
is nonzero because the nonlinear terminal term makes the centred one-step increment contain
components orthogonal to the spans of DeltaW_i and DeltaN~_i. Clause: this holds on every grid
(every N >= 1, including N = 1), for arbitrary initial data xi0, under nondegenerate noise.
Faithful statement: for parameters with eps != 0, k != 0 and nondegenerate noise (at least
sigma0 != 0 — with sigma0 = 0 and pure Poisson jumps there are resonant cases k h0 in 2 pi Z where
sin(k(x + h0 n)) is affine/constant in the jump count and the remainder vanishes; so the
nondegeneracy hypothesis must exclude such cases), every N >= 1, every xi0 in L^2(F_0), the exact
discrete solution has M^pi not identically zero (E|M^pi_N|^2 > 0). The solution referred to is the
genuine solution of the scheme (3.1)-(3.2) on the standing basis (or the closed-form reference of
the paper, which is that solution). Hypotheses must be satisfiable at the reported parameters.
Comparison (verdict recorded 2026-10-19T03:59:13Z):
Comparison: sec8_sine_nonzero_M (Sec8Sine.lean:58-73).
- Setting: standing basis with d = 1, any sigma-finite nu and h0 in L^2(nu) (broader than the
  single mark), T > 0, any N >= 1 (every grid, including N = 1), any beta2, a.
- Theta: any exact discrete solution of the sine scheme (IsScheme + Follows sineCoeffs) — the
  reference; X_0 arbitrary F_0-measurable L^2 (arbitrary initial data).
- Hypotheses: eps != 0, k != 0, and nondegenerate noise: sigma0 != 0 or sin(k h0(e)) not nu-a.e. 0.
  Some nondegeneracy is necessary (sigma0 = h0 = 0 gives a deterministic, affine-in-noise
  situation with M = 0; pure jumps with k h0 in 2 pi Z give sin(k(x + h0 n)) independent of n and
  M = 0). The Lean condition is a sufficient one; it excludes the pure-jump resonance k h0 in
  (2j+1) pi where M is still nonzero, but such parameters are not claimed by the paper either (its
  benchmark has sigma0 = h0 = 0.5). The clause itself says "under nondegenerate noise".
- Conclusion: E|M_N|^2 > 0 — the KW remainder of the exact solution is nonzero.
- Witness: a = 1, eps = 3/10, k = 2, beta2 = 1/2, sigma0 = 1/2 (the printed alpha = 0.4, beta2 =
  0.5), with an exact solution on a fine grid: non-vacuous at the intended instance.
Verdict: faithful with representation choices (the formal nondegeneracy condition).
Witness: —
Verdict: faithful with representation choices — Representation choice: the paper asserts M^pi != 0 for its sine benchmark without stating a
nondegeneracy condition; the clause adds "under nondegenerate noise", which the Lean makes precise
as eps != 0, k != 0 and (sigma0 != 0 or sin(k h0) not nu-a.e. zero). Some such condition is needed
(the claim fails e.g. for sigma0 = h0 = 0 or for pure jumps with k h0 in 2 pi Z), the condition holds
at the printed benchmark (sigma0 = h0 = 0.5), and the only parameters it excludes beyond the
necessary ones (pure jumps with k h0 an odd multiple of pi) are not discussed by the paper. Broader
in nu and h0 (any sigma-finite mark measure), every N >= 1, arbitrary initial data.
Disagreements with the author's review (shown 2026-10-19T04:09:17Z): Minor, on classification: the author records "faithful"; I record "faithful with representation
choices" because the nondegeneracy hypothesis is the formaliser's (the paper states none). It is a
sufficient condition, met by the printed benchmark; it excludes, besides the genuinely degenerate
cases, the pure-jump parameters with k h0 an odd multiple of pi, where sin(k h0) = 0 a.e. yet the
remainder is still nonzero (cos(k h0) = -1 makes the terminal term non-affine in the jump count).
The paper does not discuss pure-jump sine benchmarks, so this is a representation choice, not a
narrowing of the printed claim.
