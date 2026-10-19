### B:ssec:infmark: Dissertation.PaperSpec.B.sec8_infmark_truncated_scoring
Pins: manuscript B None; project 6efd2a07b85a65093cd1b04064154b61a877b18a; hash ed839d34f480cba1667559fdc7d6de49 (pl-fp-v1:e455621e5928266f58921bdcec212cc51a4ada9b0657bef7cad78a264a6ff416)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T08:06:57Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T07:47:04Z):
# Reading: spec:Dissertation.PaperSpec.B.sec8_infmark_truncated_scoring (§8.1.5, last para)

Printed: "Discarding the sub-eta marks instead would mis-score mark-shape errors, charging them
at the truncated Gram Lambda I - Sigma(eta) only, so that scoring the full-measure Dpi against
its Epi inflates the off-profile ratio over matched scoring by exactly
Lambda/(Lambda - Sigma(eta)_22) = 1 + O(eta)."
Clause: the truncated increments charge a mark-shape error at the truncated Gram
Lambda I - Sigma(eta) and the matched ones at Lambda I, with Dpi = Lambda |w|^2 S; for the
off-profile direction q_j, Dpi against the truncated Epi is exactly Lambda/(Lambda-Sigma_jj)
times Dpi against the matched Epi.

Setting: infinite-activity benchmark of §8.1.5 (E = (0,1], nu = Lambda e^{-2} de, q_j =
e phi_j, Gram Lambda I, V_J, Sigma(eta)_{jk} = int_0^eta q_j q_k dnu), scalar linear model
m = n = d = 1 with h = h0 chi_inf - beta1 U. A mark-shape perturbation of the exact tuple: only
U perturbed, hatU_i = U_i + eps_i (w . q) with w in R^J (coefficient vector in the feature
basis), X, Y, Z, M unchanged.
 * Dpi = sum_i tau E||hatU_i - U_i||^2_{L^2(nu)} = Lambda |w|^2 S, S = sum_i tau eps_i^2 (or
   the analogous scalar).
 * matched scoring (full-measure increments, e.g. completed): the jump terms of Epi are
   charged at the full Gram: E|int (w.q) dNtilde_i|^2 = tau Lambda |w|^2, so
   Epi_match = (1 + beta1^2) Lambda |w|^2 S (by Remark 7.1 mechanism);
 * truncated scoring (sub-eta marks discarded): charged at w^T (Lambda I - Sigma(eta)) w:
   Epi_trunc = (1 + beta1^2) w^T(Lambda I - Sigma) w S.
 * for w = e_j (off-profile direction q_j, the paper's j = 2), with Lambda - Sigma_jj > 0:
   Dpi / Epi_trunc = Lambda/(Lambda - Sigma_jj) * Dpi / Epi_match ("exactly").
A faithful statement must derive the two Epi's from the estimator's definition with the two
increment families (or at least from the jump-term second moments of the two increment
families), must use the real Sigma(eta) of the benchmark, and must give the exact ratio
factor Lambda/(Lambda - Sigma_jj). The printed claim names Sigma_22 (j = 2); generalising to
any j is broader and harmless. "= 1 + O(eta)" is not in this clause. If the Lean only states
the arithmetic identity (a/b)/(a/c)= c/b for abstract positive reals, with Dpi, Epi's as free
inputs, that is a reduction that carries the conclusion as a hypothesis (vacuous-ish /
mismatched in content). Need Lambda - Sigma_jj > 0 (true for eta < 1).
Comparison (verdict recorded 2026-10-19T07:59:42Z):
# Comparison: sec8_infmark_truncated_scoring

Lean (PaperSpec/B/Sec8InfMarkScoring.lean:37-95).
Setting: any probability space and filtration F; Lambda > 0, 0 <= eta < 1, T >= 0, N >= 1;
grid drivers D on R (+)_2 L^2(nu_inf) ("matched": full measure) and D_eta on
R (+)_2 L^2(nu_inf restricted to (eta, inf)) ("truncated": sub-eta marks discarded), both with
tau = T/N and node sigma-algebras inside F. HGridDrivers' steps are L2IncrementStep: increments
of F_{t_i}-measurable L^2 integrands with E|I U|^2 = tau ||U||^2, orthogonal to the past,
F_{t_{i+1}}-measurable - the Def. 3.3 identities in abstract form. nu_inf = Lambda e^{-2} de on
(0,1], q_k = e phi_k (cosine basis), J = 4 - as printed.
Model: exact discrete solutions Theta_pi (over nu) and Theta_pi_eta (over nu_eta) of the scalar
linear benchmark benchCoeffs (G = 1; abar, cbar, Gbar, beta1, beta2, sigma0, a jump floor h0 in
L^2(nu) resp. h0_eta in L^2(nu_eta)) with initial datum xi0: IsScheme + Follows + initial value.
Candidates: X, Y, M equal (a.e.) to the exact ones, jump integrand U_i + a_i v with
v = sum_k w_k q_k (in L^2(nu) resp. L^2(nu_eta)), Brownian integrand unchanged - the printed
mark-shape perturbation (off-profile when w = e_j, j >= 2).
Conclusions with S = sum_i tau E a_i^2, smallGram = markGram(nu, (0,eta], 4) = Sigma(eta):
 Dpi (full measure, candidate vs Theta_pi) = Lambda |w|^2 S;
 Ematched = Theta.Epi over D = (1 + beta1^2) Lambda |w|^2 S (charged at Lambda I);
 Etrunc = Theta_eta.Epi over D_eta = (1 + beta1^2) w^T (Lambda I - Sigma(eta)) w S (charged at
   the truncated Gram);
 for w = e_j: Dpi / Etrunc = Lambda/(Lambda - Sigma(eta)_jj) * (Dpi / Ematched).
This is my reading item by item: both estimators are computed from Def. 3.9 along the two
increment families (not taken as free inputs), Sigma(eta) is the benchmark's small-jump Gram,
and the factor is exact. j general (printed: j = 2, the off-profile direction q_2) - broader.
The paper's "= 1 + O(eta)" is not in this clause (correct). For S = 0 the Lean's ratios are
0/0 = 0 on both sides (true junk case; the paper's claim needs S > 0). Lambda - Sigma_jj > 0 holds
for eta < 1.
Representation: "truncation-only scoring" is modelled as the truncated benchmark over nu_eta
with its own exact solution and the same perturbation, scored on D_eta; Dpi stays the
full-measure error. That matches "scoring the full-measure Dpi against its Epi" with the
sub-eta marks discarded; the charge of the mark-shape error is what the claim is about.
Witness sec8_infmark_truncated_scoring_hypotheses: Lambda = 1, eta = 10^{-3} (the printed
values), D = the genuine Levy grid drivers of a Levy driver with nu_inf on the enlarged
filtration, D_eta = D restricted to integrands extended by zero below eta (genuinely discarding
sub-eta marks), the benchmark with abar = 0, cbar = Gbar = 1/5, beta = 1, sigma0 = 1/2,
h0 = chi_inf/2, xi0 = 0, exact solutions from the existence theorem, perturbation along q_2
with a_i = 1, S = 1 > 0. An intended instance (abar = 0 differs from the 0.2 of the protocol,
immaterial since the proposition is for all abar).
Claimed at this revision: yes (§8.1.5 last paragraph).
Verdict: broader (abstract increment families, general Lambda, eta, T, N, parameters, w, a, j).
Witness: —
Verdict: broader — Broader: the matched and truncated increments are any grid drivers on R (+) L^2(nu) and on
R (+) L^2(nu restricted to (eta,inf)) with the Def. 3.3 isometry/orthogonality properties, and
Lambda > 0, eta in [0,1), T, N, the benchmark parameters, the mark shape w, the amplitudes a_i
and the direction index j are all general. The printed claim is the instance Lambda := 1,
eta := 10^{-3}, D := the full-measure (Levy or covariance-completed) cell increments of the
§8.1.5 benchmark, D_eta := the increments with the sub-eta marks discarded, the benchmark
coefficients of §8.1.5, w := e_2 (off-profile q_2), giving the factor Lambda/(Lambda -
Sigma(eta)_22). The truncated estimator is modelled as the truncated benchmark's own exact
solution plus the same perturbation scored on D_eta (a representation of "discarding the sub-eta
marks").
Disagreements with the author's review (shown 2026-10-19T08:06:50Z): none
