### B:abstract, B:app:wp, B:cor:uniq, B:def:Dpi, B:discussion, B:eq:Dpi, B:eq:intro-equiv, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:pert, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:sec4:eff-any-solution, B:sec8:Mmode, B:ssec:matched, B:ssec:rank, B:thm:discrete, B:thm:eff, B:thm:rel: Dissertation.CoupledFBSDEJ.HVecCand.Dpi
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 28470905c599335c5b1506cd4a7e96ba (pl-fp-v1:60b2be8171dda3ec4d5d6c2dcb08ba40451a48294af1b89dc15cab5a211890de)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:37Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:41Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecCand.Dpi (locked before any Lean).

Paper notion ((1.2) body.tex l.168-174; Def 3.9 l.597-603): for a candidate Theta^ and the exact
discrete solution Theta^pi on a grid with N steps, tau = T/N,
 Dpi = max_{0<=i<=N} E|X^_i - X^pi_i|^2 + max_{0<=i<=N} E|Y^_i - Y^pi_i|^2
       + sum_{i=0}^{N-1} tau ( E|Z^_i - Z^pi_i|_F^2 + E||U^_i - U^pi_i||^2_{L^2(nu)} )
       + E|M^_N - M^pi_N|^2
 (= ||Theta^ - Theta^pi||^2_{S_pi}, using max_i E|M_i|^2 = E|M_N|^2 for admissible M).
A faithful Lean Dpi must have exactly these five terms with:
 * max over i in {0,...,N} inclusive for X and Y (not i < N);
 * squared norms (not norms), expectation of the square;
 * sum over i in {0..N-1} with weight tau (the actual mesh, T/N), for Z (Frobenius / Hilbert
   norm) and U (L^2(nu) norm);
 * only the terminal M difference E|M^_N - M^pi_N|^2 (a max_i E|.|^2 variant equals it for
   admissible martingale differences, so it would be a harmless variant under admissibility,
   but not identical in general).
Edge cases: Lean's integral of a non-integrable function is 0 (junk) - harmless for candidates in
S_pi (square-integrable); max over a finite nonempty set (N >= 0 gives {0} nonempty for X,Y);
N = 0 makes the Z,U sum empty (paper has N >= 1). The two arguments must be in the right order
(only squares of differences enter, so order is immaterial).
Comparison (verdict recorded 2026-10-19T03:40:21Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecCand.Dpi:
Dpi Theta Theta' = sup'_{k in Fin (N+1)} sum_a E(X_{a,k} - X'_{a,k})^2
                 + sup'_{k in Fin (N+1)} sum_c E(Y_{c,k} - Y'_{c,k})^2
                 + sum_{i in Fin N} D.tau * sum_c E||Z_{c,i} - Z'_{c,i}||^2_H
                 + sum_c E(M_{c,N} - M'_{c,N})^2.
Against the reading:
 * max over k = 0..N inclusive for X and Y: Fin (N+1), sup' over univ (nonempty): yes.
 * Squared Euclidean norms as coordinate sums: E|dX_k|^2 = sum_a E(dX_{a,k})^2: yes.
 * Z,U term: sum_i tau sum_c E||dZ_{c,i}||^2_H, with H = R^d (+)_2 L^2(nu):
   sum_c ||(dZ_{c.}, dU_c)||^2 = |dZ|_F^2 + ||dU||^2_{L^2(nu;R^m)} (Dpi_eq_fst_add_snd /
   integral_norm_sq_withLp_prod): yes. Weight D.tau = T/N in every statement (drivers
   levyL2GridDriversEnl ... hτ N with τ = T/N).
 * Only the terminal M difference E|dM_N|^2: yes (Fin.last N).
 * Integrability: all components MemLp 2 (structure fields), so no junk integrals.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Squared Euclidean norms written as sums over coordinates.
(2) The Z and U errors enter together as sum_c E||(dZ_{c.}, dU_c)||^2 in R^d (+)_2 L^2(nu), equal
to E|dZ|_F^2 + E||dU||^2_{L^2(nu)} (lemma Dpi_eq_fst_add_snd).
(3) The step weight is the drivers' D.tau; the statements instantiate the drivers with tau = T/N.
(4) Lean's integral junk (0 for non-integrable integrands) is unreachable: all components are
square-integrable by the structure fields.
Disagreements with the author's review (shown 2026-10-19T03:40:28Z): none (the review records the step weight as tau without noting it is the drivers' D.tau, which
equals T/N in every statement because the drivers are levyL2GridDriversEnl ... (0 < T/N) N).
