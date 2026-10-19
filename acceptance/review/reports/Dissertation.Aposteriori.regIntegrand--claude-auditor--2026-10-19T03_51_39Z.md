### B:abstract, B:def:Reg, B:discussion, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:zfeedback, B:thm:cont: Dissertation.Aposteriori.regIntegrand
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash d14fe1f2041dbce801f4bf1dc694a600 (pl-fp-v1:474424ae3047758fccbe4f74e90e4932b66d2b02bc2c6f3eda26d410ce326f51)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:39Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:30Z):
# Reading (locked): def regIntegrand

Paper notion: the integrand part of R(tau) (B:eq:Reg):
  sum_{i=0}^{N-1} E int_{t_i}^{t_{i+1}} ( |Z_s - Zcheck_i|_F^2 + ||U_s - Ucheck_i||_{L^2(nu)}^2 ) ds,
Zcheck_i = (1/tau) E_i[int_{t_i}^{t_{i+1}} Z_s ds], Ucheck_i = (1/tau) E_i[int U_s ds] (L^2(nu)-valued
Bochner, or fibrewise in e -- Appendix B), tau=T/N. Equivalently ||Z - Pi_tau Z||^2_{L^2(dt x dP)}
+ ||U - Pi_tau U||^2_{L^2(dt x dP x nu)}.
Faithful Lean definition: this number with Frobenius norm for Z, L^2(nu) norm for U (for a
fibrewise U-version: int int |U_s(e) - Ucheck_i(e)|^2 nu(de) ds), sum over i < N, expectation
w.r.t. P. Edge cases as for reg (integrability junk harmless in H^2). A Z-only or U-only variant
would be a component, not the paper's term.
Comparison (verdict recorded 2026-10-19T03:46:22Z):
# Comparison: def regIntegrand (Reg.lean:64-71)

Lean: sum_{i in range N} lintegral_omega lintegral_{s in Icc t_i t_{i+1}} (||zMat Z omega s -
zCell F P T N Z i omega||_e^2 + ||uFib nu U omega s - uCell F P nu T N U i omega||_e^2) ds dP.
zCell = cellAvg F P (zMat Z) t_i t_{i+1} (values in EuclideanSpace (Fin m x Fin d), Frobenius);
uCell = cellAvg F P (uFib nu U) t_i t_{i+1} (values in L^2(nu; R^m), Bochner condExp).
Against my reading: sum_i E int_{t_i}^{t_{i+1}} (|Z_s - Zcheck_i|_F^2 + ||U_s - Ucheck_i||^2) ds with
Zcheck_i, Ucheck_i = tau^{-1} E_i[int Z], tau^{-1} E_i[int U]. Matches. The U-average is the Bochner
version (not fibrewise), which the paper allows (§3: Bochner conditional expectations) and which
agrees with the fibrewise one nu-a.e.
ENNReal; closed cells; uFib junk 0 only on a dt x dP-null set (U in H^2_N).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) The value is in [0, inf]. (2) The integrals run over closed cells
[t_i, t_{i+1}], a null difference. (3) Z is Frobenius-normed through zMat. U is the L^2(nu;R^m)
class uFib (junk 0 only on a dt x dP-null set for U in H^2_N), and Ucheck_i is the Bochner
conditional cell average in L^2(nu;R^m). The paper's §3 prescribes Bochner conditional
expectations, and this version agrees nu-a.e. with the fibrewise one. (4) The grid is t_i = i T/N.
Disagreements with the author's review (shown 2026-10-19T03:51:32Z): none
