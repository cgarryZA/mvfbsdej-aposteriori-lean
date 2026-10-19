### B:ssec:infmark, B:sec9:second-moments: Dissertation.PaperSpec.B.sec8_infmark_completion
Pins: manuscript B None; project 6efd2a07b85a65093cd1b04064154b61a877b18a; hash ed839d34f480cba19c8369b4f2374dd1 (pl-fp-v1:69485be94dae3e31b92ddf1ae8651a56e50d33e79741d86957031d099d25403f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T08:06:50Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T07:47:04Z):
# Reading: spec:Dissertation.PaperSpec.B.sec8_infmark_completion (§8.1.5 + §9.1.6)

Setting (§8.1.5): E = (0,1], nu(de) = Lambda e^{-2} de (Lambda = 1 in the paper; any
Lambda > 0 is a harmless broadening); cosine basis phi_0 = 1, phi_j = sqrt2 cos(j pi e) of
L^2([0,1],de); features q_j(e) = e phi_j(e), j < J (J = 4), Gram Lambda I in L^2(nu);
V_J = span{q_0..q_{J-1}}. Cutoff eta in (0,1). Grid cells (t_i, t_{i+1}], tau = T/N.
Small-jump covariance on V_J: Sigma(eta)_{jk} = int_{(0,eta]} q_j q_k dnu
  (= Lambda int_0^eta phi_j phi_k de, O(eta)).
Completed increment on cell i, for an integrand a = sum_j c_j q_j in V_J (c possibly random
F_{t_i}-measurable, square integrable):
  I_i(a) = int_{(eta,1]} a dNtilde_i  +  c . xi_i,
with Ntilde the compensated Poisson random measure (marks > eta simulated explicitly) and xi_i a
centred Gaussian vector in R^J with covariance tau Sigma(eta), independent across cells, of
Delta W, (and of the large-jump part and of F_{t_i}).
Claims to formalise:
 (1) (construction) such Gaussian completion increments exist / are used: per cell an
     independent N(0, tau Sigma(eta)) vector; (descriptive, but the formal content is (2)).
 (2) for integrands in V_J, the completed increments satisfy the identities of Def. 3.3
     w.r.t. the FULL Levy measure nu, for every eta: E_i[I_i(a)] = 0,
     E_i[Delta W_i I_i(a)^T] = 0, E_i[I_i(a) I_i(a')^T] = tau int_E a a'^T dnu (full nu),
     with E_i the conditional expectation given F_{t_i}.
 (3) (§9.1.6) hence they have the second moments required by Def. 3.3 over the feature span:
     E[I_i(a) I_i(a')] = tau <a,a'>_{L^2(nu)} for a,a' in V_J.
A faithful formal statement must have: the real mark space and measure (or a general sigma-
finite mark space with a cut set of the right measure), the actual Sigma(eta) as the
small-jump Gram on V_J, the Gaussian independent of the conditioning sigma-algebra, conditional
(not only unconditional) identities for F_{t_i}-measurable integrand coefficients -- or at
least, if only deterministic integrands are covered, that is narrower than "for integrands in
V_J" in the sense of Def 3.3 (whose integrands are F_{t_i}-measurable random). A purely
deterministic covariance identity "Gram_{(eta,1]} + Sigma(eta) = Gram_{full} on V_J" is the
heart of (3) but does not by itself state anything about increments (it would be a narrower,
algebraic core). Check whether "w.r.t. the full measure" is the full nu on (0,1].
Comparison (verdict recorded 2026-10-19T07:58:20Z):
# Comparison: sec8_infmark_completion (§8.1.5 and §9.1.6)

Lean (PaperSpec/B/Sec8InfMark.lean:48-81), one grid cell:
 data: probability space; tau > 0, Lambda > 0, 0 < eta < 1; L : Fin 4 -> Omega -> R (the
 large-jump feature increments), W (Brownian increment, scalar), G : Omega -> R^4, sigma-algebra
 m <= m_Omega (the node sigma-algebra F_{t_i}).
 hypotheses: L_j, W square integrable and measurable; G measurable with law
   N(0, tau * markGram(nuInf Lambda, (0, eta], 4)) = N(0, tau Sigma(eta)), Sigma(eta)_{jk} =
   int_{(0,eta]} q_j q_k dnu; E[L_j | m] = 0; E[L_j L_k | m] = tau Gamma(eta)_{jk} with
   Gamma(eta) = markGram(nu, (eta, inf), 4) = int_{(eta,1]} q_j q_k dnu; E[W L_j | m] = 0;
   G independent of m sup sigma(L) sup sigma(W).
 conclusion: for m-measurable coefficients a, b with E||sum a_j q_j||^2_{L^2(nu)} < inf (same
   for b), with S_j = L_j + G_j:
   E[sum a_j S_j | m] = 0; E[W sum a_j S_j | m] = 0;
   E[(sum a_j S_j)(sum b_k S_k) | m] = tau int (sum a_j q_j)(sum b_k q_k) dnu  (FULL nu).
Definitions: nuInf Lambda = Lambda e^{-2} de on (0,1] (withDensity of Lebesgue on (0,1]);
weightedFeature j e = e cosBasis j e with cosBasis 0 = 1, cosBasis j = sqrt2 cos(j pi e) - the
paper's q_j; J = 4 as printed. markGram over (0, eta] is the paper's Sigma(eta).

Against my reading:
* Gaussian completion with covariance tau Sigma(eta), independent of Delta W: yes (law of G
  and its independence from W, L and m). "Independent across cells" is not stated as such (one
  cell), but what the per-cell identities need - independence of the cell's Gaussian from the
  node sigma-algebra, which contains the earlier cells - is the hypothesis Indep(G, m ...).
* Identities of Def. 3.3 w.r.t. the full measure for integrands in V_J, conditional on F_{t_i},
  for F_{t_i}-measurable random coefficients: yes, all three (mean zero, orthogonality to the
  Brownian increment, conditional covariance tau <a, b>_{L^2(nu)} with the full nu), for every
  eta in (0,1).
* §9.1.6 "have the second moments required by Def. 3.3 over the feature span": the third
  identity.
* The large-jump part is NOT the compensated Poisson integral of the standing basis: it is any
  square-integrable L with the conditional moments of the truncated measure nu|_(eta,1] (the
  Def. 3.3 identities for the cut-off Poisson measure). So the Lean is the implication
  "truncated-measure identities for L + independent N(0, tau Sigma(eta)) completion => full-
  measure identities for L + G" - a generalisation of the printed statement, which follows by
  instantiating L_j := int_{(eta,1]} q_j dNtilde_i, W := Delta W_i, m := F_{t_i} (the cut-off
  compensated increments satisfy those hypotheses by the Def. 3.3 identities for nu|_(eta,1]).
* Witness sec8_infmark_completion_hypotheses: tau = 1/2, Lambda = 1, eta = 1/4, m = bot, W = 0,
  and L a GAUSSIAN vector N(0, tau Gamma(eta)) on a product space, G N(0, tau Sigma(eta)), with
  Sigma(eta)_00 = 1/4 > 0 (nondegenerate completion). This shows the hypotheses are consistent
  (not vacuous), but L is a Gaussian stand-in and W = 0, not the cut-off Poisson increments and
  Brownian increment of the benchmark the paper intends; the intended instance is the
  instantiation above, not exhibited by the witness.
Claimed at this revision: yes (§8.1.5 "For integrands in V_J, the completed increments satisfy
the identities of Definition 3.3 with respect to the full Levy measure, for every eta"; §9.1.6).

Verdict: broader.
Witness: —
Verdict: broader — Broader: the large-jump part is an arbitrary square-integrable vector L with the conditional
moments of the cut-off measure (E[L_j|m] = 0, E[L_j L_k|m] = tau int_{(eta,1]} q_j q_k dnu,
E[W L_j|m] = 0) instead of the cut-off compensated Poisson integrals, and W, m are arbitrary.
The printed claim is the instance L_j := int_{(eta,1]} q_j dNtilde_i (marks above eta of the
Poisson measure with intensity Lambda e^{-2} de on (0,1]), W := Delta W_i, m := F_{t_i}, G := the
cell's N(0, tau Sigma(eta)) completion, independent of F_{t_i}, the cut-off increments and Delta W
(independence across cells gives independence of F_{t_i}); the cut-off increments meet the
hypotheses by the Def. 3.3 identities for nu restricted to (eta,1]. Caveat: the witness exhibits
the hypotheses only with a Gaussian stand-in for L, W = 0 and m = bot, not with the intended
Poisson/Brownian increments.
Disagreements with the author's review (shown 2026-10-19T08:06:31Z): Disagreement on the label and on the witness; none on the mathematics.
1. Label: the author records faithful with representation choices; I record broader. The
   proposition holds for EVERY square-integrable L with the cut-off measure's conditional
   moments, any W and any m, and the printed claim is about the cut-off compensated Poisson
   increments of the §8.1.5 benchmark, the Brownian increment and F_{t_i}. That is a
   generalisation that needs an instantiation (L_j := int_{(eta,1]} q_j dNtilde_i, W := Delta
   W_i, m := F_{t_i}, the cut-off increments meeting the hypotheses by the Def. 3.3 identities
   of nu restricted to (eta,1]), not only a change of representation. The author's own
   correspondence says the same ("holds for every L with these moments").
2. Witness: the author reads it as non-degenerate. It shows the hypotheses are consistent, but
   with a Gaussian stand-in for L, m = bot and W = 0, which is not the instance the paper intends.
   No theorem exhibits the hypotheses at the cut-off Poisson increments and the Brownian
   increment of the benchmark. Those are standard facts, so I do not think the proposition is in
   doubt, but by the review rules the witness does not show an intended instance, and the review
   should say so rather than call it non-degenerate.
