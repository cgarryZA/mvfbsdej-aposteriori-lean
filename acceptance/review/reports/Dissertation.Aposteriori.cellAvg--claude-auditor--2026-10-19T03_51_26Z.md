### B:abstract, B:def:Reg, B:discussion, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:zfeedback, B:thm:cont: Dissertation.Aposteriori.cellAvg
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash c7d6411829cd852b128e503c0c1a608b (pl-fp-v1:372b2647b8d9c1720e6667d051a66ec68bb88631f3a536418fb4c5e7b8448197)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:26Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:30Z):
# Reading (locked): def cellAvg

Paper notion: Definition 5.2 (B:def:Reg): the conditional time-average over a grid cell,
  (1/tau) E_i[ int_{t_i}^{t_{i+1}} V_s ds ],  E_i = E[ . | F_{t_i}], tau = T/N, t_i = i tau,
the L^2-optimal F_{t_i}-measurable approximation of V on [t_i,t_{i+1}]; used for Zcheck_i (V=Z,
matrix-valued) and Ucheck_i (V=U, L^2(nu)-valued; Bochner conditional expectation, or fibrewise
in e, Appendix B "acts fibrewise in e"). Also the operator Pi_tau.
What a faithful Lean definition must be: for a process V : [0,T] x Omega -> (Banach/Hilbert space)
with E int |V|^2 < inf, the random variable omega |-> (1/tau) * condExp_{F_{t_i}} (omega' |->
int_{t_i}^{t_{i+1}} V_s(omega') ds)(omega). Requirements:
 * conditional expectation w.r.t. F_{t_i} of the standing (enlarged) filtration;
 * the time integral over the cell [t_i,t_{i+1}] (open/closed endpoints immaterial) w.r.t. Lebesgue;
 * normalisation 1/tau with tau = t_{i+1}-t_i > 0 (grid uniform);
 * value space: R^{m x d} for Z with Frobenius structure (only linear structure matters here), or
   L^2(nu;R^m) for U (Bochner), or fibrewise (e |-> (1/tau)E_i[int U_s(e) ds]) which agrees
   nu-a.e. with the Bochner one for jointly measurable U.
Edge cases: Lean's Bochner integral is 0 for non-integrable paths and condExp is 0 for
non-integrable functions -- harmless under the paper's integrability (E int |V|^2 < inf gives
pathwise integrability a.s. and an L^2 random variable). A definition using 1/(t_{i+1}-t_i) vs 1/tau
is the same on the uniform grid. Order "condExp of integral" vs "integral of condExp" -- these
agree under integrability (Fubini for condExp) but the paper's is condExp of the integral.
Comparison (verdict recorded 2026-10-19T03:44:58Z):
# Comparison: def cellAvg (Dissertation/Aposteriori/CellAverage.lean:133-137)

Lean: cellAvg F P V a b := (b - a)^{-1} • P[fun omega => int_{s in Icc a b} V omega s | F a], for
V : Omega -> R -> H, H a real Banach space (NormedSpace R, CompleteSpace).
Against my reading:
* (1/tau) E_i[int_{t_i}^{t_{i+1}} V_s ds]: with a = t_i, b = t_{i+1}, (b-a)^{-1} = 1/tau on the
  uniform grid. The order is condExp of the pathwise integral, as printed. Matches.
* Conditional expectation w.r.t. F a = F_{t_i} of the filtration passed in (the standing enlarged
  filtration at the use sites). Matches.
* Value space generic H: covers R^{m x d} (zCell, with EuclideanSpace (Fin m x Fin d)) and
  L^2(nu;R^m) (uCell, Bochner conditional expectation of the L^2(nu)-valued variable). The paper says
  Bochner conditional expectations for vector-, matrix- and L^2(nu)-valued variables (§3). Matches.
* Closed cell Icc a b vs (t_i, t_{i+1}]: Lebesgue-null difference. Harmless.
* Junk: the pathwise Bochner integral is 0 on a non-integrable path, and condExp is 0 for a
  non-integrable function. Under E int |V|^2 < inf the path integral is in L^2 (memLp_setIntegral_Icc),
  so the junk cases do not arise where the paper uses the notion. (b-a)^{-1} = 0 when b = a: never
  used (tau > 0).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) The cell is the closed interval [a, b] rather than (t_i, t_{i+1}], a
Lebesgue-null difference. (2) The value space H is a generic Banach space. That covers the
Frobenius-normed Z-channel (EuclideanSpace R (Fin m x Fin d)) and L^2(nu;R^m) for U, with the
Bochner conditional expectation the paper specifies. (3) Lean's junk values (Bochner integral 0 on
a non-integrable path, condExp 0 off L^1, (b-a)^{-1} = 0 at b = a) do not arise under the paper's
E int |V|^2 < inf and tau > 0: the cell integral is then in L^2 (memLp_setIntegral_Icc).
Disagreements with the author's review (shown 2026-10-19T03:51:09Z): none
