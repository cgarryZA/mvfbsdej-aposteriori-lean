### B:abstract, B:def:Reg, B:discussion, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:zfeedback, B:thm:cont: Dissertation.Aposteriori.zCell
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 0810fd30db6c30df668631cb3aa8854d (pl-fp-v1:ff9fda10a2d6755fc8caa99643b4d3e1b81023fc8ef299bd62ccc28c0cd27f12)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:39Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:31Z):
# Reading (locked): def zCell

Paper notion: Definition 5.2: Zcheck_i := (1/tau) E_i[ int_{t_i}^{t_{i+1}} Z_s ds ] in R^{m x d},
tau = T/N, E_i = E[. | F_{t_i}] of the standing filtration; the L^2-optimal F_{t_i}-measurable
approximation of Z on the cell.
Faithful Lean definition: (1/tau) times the conditional expectation given F_{t_i} of the (pathwise
Bochner/Lebesgue) time integral of Z over [t_i,t_{i+1}] (endpoints immaterial), matrix-valued (or
any linear representation of R^{m x d}, e.g. Fin m -> Fin d -> R or EuclideanSpace of size m*d).
Edge: junk 0 for non-integrable Z harmless for Z in H^2_W. Should be the condExp of the integral
(equivalent to integral of condExp under integrability).
Comparison (verdict recorded 2026-10-19T03:47:05Z):
# Comparison: def zCell (Sampling.lean:50-54)

Lean: zCell F P T N Z i := cellAvg F P (zMat Z) (gridPt T N i) (gridPt T N (i+1)) :
Omega -> EuclideanSpace R (Fin m x Fin d), i.e. (t_{i+1}-t_i)^{-1} E[int_{Icc} Z_s ds | F_{t_i}].
Against my reading: Zcheck_i = (1/tau) E_i[int_{t_i}^{t_{i+1}} Z_s ds] in R^{m x d}, condExp of the
integral, matrix represented as the l2 vector over index pairs (Frobenius norm). Matches; closed cell
is a null difference; junk cases do not arise for Z in H^2_W (cellAvg comparison).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) The m x d matrix is EuclideanSpace R (Fin m x Fin d), whose norm is the
Frobenius norm. (2) The cell is closed, with t_i = i T/N. (3) The junk values of cellAvg (Bochner 0
on non-integrable paths, condExp 0 off L^1) do not arise for Z in H^2_W. The definition is
otherwise (1/tau) times the conditional expectation given F_{t_i} of the cell integral, as printed.
Disagreements with the author's review (shown 2026-10-19T03:51:33Z): none
