### B:sec8:lsmc-identities: Dissertation.PaperSpec.B.sec8_lsmc_single_mark
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1feb9bc6e999e7357 (pl-fp-v1:ca208f4a9bdeab710480c5921eff501b682fb481b800e20e8bd093f6f5624e42)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:08:06Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:41Z):
Reading (locked before any Lean): sec8_lsmc_single_mark — body.tex:1645-1653.

Claim: in the scalar single-mark benchmark (E a single point with mass nu(E) in (0, infinity),
DeltaN~_i = N~((t_i,t_{i+1}], E) scalar), for the discrete backward equation
DeltaY_i = -f_i tau + Z_i DeltaW_i + U_i DeltaN~_i + DeltaM_i with Y_i, f_i, Z_i, U_i
F_{t_i}-measurable square-integrable, Y_{i+1} square-integrable, DeltaM_i an admissible increment,
  U_i = (tau nu(E))^{-1} E_i[Y_{i+1} DeltaN~_i]   a.s.,
by the Riesz/weak identity of Lemma 3.4 with test integrand a = 1:
E_i[R DeltaN~_i] = tau nu(E) U_i for R = Y_{i+1} - E_i Y_{i+1}, and E_i[E_i(Y_{i+1}) DeltaN~_i] = 0.
Faithful statement: hypotheses = the backward step identity, measurability/integrability,
admissibility of DeltaM_i (at least E_i[DeltaM_i DeltaN~_i] = 0) and the standing increment
identities (E_i[DeltaW DeltaN~] = 0, E_i[DeltaN~^2] = tau nu(E), E_i[DeltaN~] = 0); conclusion the
a.s. formula. Requires 0 < nu(E) < infinity and tau > 0. A statement on the standing basis or on an
abstract driver satisfying the identities is fine; broader (vector/any finite single mark) is fine.
Comparison (verdict recorded 2026-10-19T03:54:49Z):
Comparison: sec8_lsmc_single_mark (Sec8LSMC.lean:73-93).
- Single mark: nu = lam * delta_{e0}, lam > 0 (0 < nu(E) < infinity). Standing basis, tau = T/N.
- Theta^pi: any vector tuple satisfying the Euler scheme (backward relation Y_{i+1} = Y_i - tau f_i +
  I_i(Z_i, U_i) + DeltaM_i with f_i, Y_i, Z_i, U_i F_{t_i}-measurable L^2 and M admissible
  (HBackwardData's M_mart/M_orth)), any n, m — broader than the scalar benchmark (any scheme
  solution with any coefficient values; the formula only needs the backward step).
- Conclusion: for every i, c, a.s. and nu-a.e. e, U_{c,i}(e) = (tau nu(E))^{-1}
  E_i[Y_{c,i+1} DeltaN~_i], with DeltaN~_i = N((t_i, t_{i+1}] x E) - tau nu(E) the compensated count
  (toReal of the a.s. finite count). Exactly the printed U-identity (nu-a.e. on a single atom =
  at e0).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:08:00Z): none
