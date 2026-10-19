### B:ssec:sine: Dissertation.PaperSpec.B.sec8_sine_reference
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba199fb7ccee707dde8 (pl-fp-v1:6c1972c27dc7e126ae7509f2585ed8271510941591146a6a2c517fafb1c6073f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:09:41Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:42Z):
Reading (locked before any Lean): sec8_sine_reference — body.tex:1337-1351.

Sine benchmark (n = m = d = 1, single mark, X decoupled: X_{i+1} = X_i + sigma0 DeltaW_i +
h0 DeltaN~_i, X_0 = xi0; f(x) = beta2 x; g(x) = a x + eps sin(kx); b = 0, sigma, h constant).
Printed reference: phi := E[exp(i k (sigma0 DeltaW_i + h0 DeltaN~_i))] (independent of i),
Psi_i := phi^{N-i} (Psi_N = 1), A_i := a + beta2 (T - t_i), and
  Y^pi_i = A_i X_i + eps Im(Psi_i e^{i k X_i}),
with Z^pi_i, U^pi_i "from the conditional identities of Lemma 3.4, evaluated in closed form
through the one-step characteristic function" (Z_i = tau^{-1} E_i[Y_{i+1} DeltaW_i], U_i the
weak/Riesz identity, single mark: (tau nu(E))^{-1} E_i[Y_{i+1} DeltaN~_i]) and M^pi the KW
remainder. "All four printed components" = X^pi, Y^pi, Z^pi, U^pi.
Faithful statement: on the standing basis, for every N, xi0 in L^2(F_0) and parameters, the tuple
(X, Y, Z, U, M) so defined is the exact discrete solution (solves (3.1)-(3.2) with Y_N =
g(X_N), M admissible), i.e. the exact solution's components equal these formulas a.s.;
including the explicit value of phi (e^{-k^2 sigma0^2 tau/2} times the Poisson factor
exp(tau nu(E)(e^{i k h0} - 1 - i k h0))) if stated, and closed forms of Z, U consistent with
Lemma 3.4. Must not take the Y-formula as a hypothesis.
Comparison (verdict recorded 2026-10-19T03:59:59Z):
Comparison: sec8_sine_reference (Sec8Sine.lean:41-56).
- Setting: standing basis, d = 1, any sigma-finite nu and h0 in L^2(nu), any parameters, T > 0,
  N >= 1; Theta any exact discrete solution of the sine benchmark (IsScheme + Follows sineCoeffs;
  then X follows the decoupled recursion X_{i+1} = X_i + sigma0 DeltaW_i + int h0 dN~_i).
- Conclusions (no closed form taken as hypothesis):
  Y_j = sineYbar(X)_j = (a + beta2 (T - t_j)) X_j + eps Im(phi^{N-j} e^{ikX_j}) for all j, with
  phi = exp(tau psi(k)), psi(u) = -u^2 sigma0^2/2 + int (e^{iuh0} - 1 - iuh0) dnu — the one-step
  characteristic function E exp(ik(sigma0 DeltaW + int h0 dN~)); so A_i, Psi_i, phi exactly as
  printed (Psi_N = 1).
  (Z_i, U_i) = sineZbar: Brownian part A_{i+1} sigma0 + eps k sigma0 Re(c), jump part A_{i+1} h0 +
  eps[Im(c)(cos(k h0) - 1) + Re(c) sin(k h0)], c = Psi_i e^{ikX_i} — I checked this is
  tau^{-1} E_i[Y_{i+1} DeltaW] and the Riesz representative of Lemma 3.4 computed through the
  characteristic function: "Z, U from the conditional identities of Lemma 3.4, evaluated in
  closed form".
  DeltaM_i = eps Im(Psi_{i+1} e^{ikX_i} R_i) with R_i the one-step remainder (the KW remainder).
- Covers the components of the exact reference (X via the scheme, Y, Z, U, M); stated for every
  exact solution, existence being witnessed (sec8_sine_nonzero_M_hypotheses) at the printed
  parameters.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:09:32Z): none on the verdict. Minor observation: the shared witness has h0 = 0 (no jump floor), so it does
not exercise the jump part of the closed forms (the printed protocol uses h0 = 0.5); the
proposition has no hypotheses beyond being an exact solution, so this does not affect
non-vacuity, but a witness with h0 != 0 would better match the instance the paper intends.
