### B:abstract, B:def:Reg, B:discussion, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:zfeedback, B:thm:cont: Dissertation.Aposteriori.reg
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 0a10238a60cdd9b0824f8c5dd99bfe5b (pl-fp-v1:197b363c530d9040dc8ebbc8999a4390e6749076fc735924117f8e3ef5da62a1)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:39Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:30Z):
# Reading (locked): def reg

Paper notion: Definition 5.2, eq. (B:eq:Reg): the path-regularity modulus of the continuous solution
Theta=(X,Y,Z,U):
  R(tau) := max_{0<=i<=N-1} sup_{t in [t_i,t_{i+1}]} ( E|X_t - X_{t_i}|^2 + E|Y_t - Y_{t_i}|^2 )
          + sum_i E int_{t_i}^{t_{i+1}} ( |Z_s - Zcheck_i|_F^2 + ||U_s - Ucheck_i||_{L^2(nu)}^2 ) ds,
with Zcheck_i = tau^{-1} E_i[int_{t_i}^{t_{i+1}} Z_s ds], Ucheck_i likewise (L^2(nu)-valued /
fibrewise), tau = T/N, t_i = i tau. It is a function of the grid (N) for the fixed solution.
Faithful Lean definition: exactly regState + regIntegrand with those meanings: closed cell, single
sup of the sum of the X and Y terms, conditional cell averages w.r.t. F_{t_i}, Frobenius norm,
L^2(nu) norm. Edge cases: sSup unbounded = junk 0 (bounded for X,Y in S^2); integrals of
non-integrable functions junk 0 (harmless for Z,U in H^2). Lemma 5.3 says R(tau) -> 0 as tau -> 0,
i.e. as N -> inf.
Comparison (verdict recorded 2026-10-19T03:46:22Z):
# Comparison: def reg (Dissertation/Aposteriori/Reg.lean:73-78)

Lean: reg F P nu T N X Y Z U := regState P T N X Y + regIntegrand F P nu T N Z U, in [0, inf].
Against my reading: R(tau) = state part + integrand part of (B:eq:Reg), tau = T/N, indexed by N.
regState (Reg.lean:56-62): sup_{i < N} sup_{t in Icc t_i t_{i+1}} (E|X_t - X_{t_i}|^2 + E|Y_t -
Y_{t_i}|^2) -- single sup of the sum, closed cell, t_i = gridPt T N i = i T/N. Matches.
regIntegrand (Reg.lean:64-71): sum_{i < N} E int_{Icc t_i t_{i+1}} (|zMat Z_s - zCell_i|^2 +
||uFib U_s - uCell_i||^2) ds, with zCell/uCell = cellAvg (tau^{-1} E[int Z | F_{t_i}], Bochner
L^2(nu;R^m)-valued for U). Matches.
ENNReal-valued (no sSup/integral junk); Frobenius (zMat) and L^2(nu;R^m) (uFib) norms; uFib's junk 0
only on a null set for U in H^2_N; filtration F a parameter (the standing enlarged one at use sites).
Lemma 5.3's "R(tau) -> 0 as tau -> 0" becomes N -> inf for fixed T, as in the paper's tau = T/N.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) The value is in [0, inf], so there is no sSup or integral junk. (2)
The modulus is indexed by N with tau = T/N and nodes i T/N. (3) The time integrals run over closed
cells, a null difference. (4) Z is read through zMat (the Frobenius norm) and U through uFib, an
L^2(nu;R^m) class that is junk 0 only on a dt x dP-null set for U in H^2_N. The cell averages are
the Bochner conditional expectations of cellAvg. (5) The filtration is a parameter, the standing
enlarged one at the use sites. As printed, the state part takes a single sup over each closed cell
of the sum of the X and Y terms.
Disagreements with the author's review (shown 2026-10-19T03:51:32Z): none
