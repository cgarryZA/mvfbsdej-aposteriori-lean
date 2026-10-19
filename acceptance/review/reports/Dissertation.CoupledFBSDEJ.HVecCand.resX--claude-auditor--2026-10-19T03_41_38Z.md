### B:abstract, B:def:Epi, B:discussion, B:eq:intro-epi, B:eq:intro-equiv, B:intro:equiv, B:prop:benchreg, B:prop:lawbridge, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:ssec:matched, B:ssec:rank, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel: Dissertation.CoupledFBSDEJ.HVecCand.resX
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash d9b31b328f7403928002febe1662deeb (pl-fp-v1:fd0143bb0f9745f56e65caf56eb00ca05ee19df6127dc3b28755c5e9778d1da8)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:38Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:41Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecCand.resX (locked before any Lean).

The paper's forward residual. Two paper objects could be meant (to be resolved by the Lean
docstring/use):
 (a) the boundary residual r_0^X = X^_0 - xi_0 (Def 3.8), with xi_0 the model's initial datum;
 (b) the forward cumulative residual path (3.4):
     C_i^X = X^_{i+1} - X^_0 - sum_{j=0}^{i} ( b^_j tau + sigma^_j Delta W_j
                                               + int_E h^_j(e) Delta Ntilde_j(de) ),
     i = 0..N-1, coefficients at (t_j, X^_j, Y^_j, Z^_j, U^_j, Law(X^_j,Y^_j,Z^_j,U^_j)).
Whichever it is, it must match exactly: for (b), the sum includes j = i, starts at j = 0,
subtracts all three increments, uses X^_{i+1} (so index i is the residual after step i), node
times t_j, the candidate's OWN full-tuple law. A per-step (non-cumulative) residual
Delta X^_i - (b^_i tau + ...) would be a different object (its partial sums are C^X, so it is
acceptable only if Epi then uses the cumulative sum of it). A shifted indexing (C'_i = C_{i-1},
i = 1..N, with C'_0 = 0) is a harmless representation choice if the max in Epi ranges over the
corresponding indices (max_{0<=i<=N-1} E|C_i|^2 = max_{1<=i<=N} E|C'_i|^2, and including C'_0 = 0
in the max changes nothing since E|.|^2 >= 0).
Comparison (verdict recorded 2026-10-19T03:40:21Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecCand.resX (meaning (b) of the reading: the
cumulative forward residual path, per the docstring and its use in Epi):
resX C T i a omega = X_{a,i+1} - X_{a,0} - cum (j |-> tau * evalB j a + incr j (evalS j a)) (i+1),
i : Fin N, with cum F (i+1) = sum_{j < i+1} F j = sum_{j=0}^{i}.
evalB j a = b(t_j, Theta_j, Law Theta_j)_a, evalS j a = (sigma_{a.}, h_a)(t_j, Theta_j, Law Theta_j)
in R^d (+)_2 L^2(nu), t_j = jT/N, Theta_j = (X_j, Y_j, Z_j, U_j) the candidate's node state and
Law Theta_j its own full-tuple law; incr j (sigma_{a.}, h_a) = sigma_{a.}.Delta W_j +
int h_a dNtilde_j at the Levy step.
Against the reading: X^_{i+1} (index i is after step i), minus X^_0, minus the inclusive sum
j = 0..i of all three increments, node times, own law: all as printed in (3.4), coordinate a.
Junk: incr gives 0 if evalS is not square-integrable/adapted, excluded under (2.3) and the
nodewise Lipschitz bound assumed by every statement.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Coordinatewise: one real residual per forward coordinate a (E|C_i^X|^2 = sum_a E(resX i a)^2).
(2) The diffusion and jump terms of coordinate a enter as one increment I_j(sigma_{a.}, h_a) of the
Levy step, equal a.e. to sigma_{a.} Delta W_j + int h_a dNtilde_j; incr's 0 junk branch is
unreachable under (2.3) + nodewise Lipschitz.
(3) The partial sum is cum ... (i+1) with cum exclusive, i.e. the printed inclusive sum j <= i.
(4) The step weight is D.tau (= T/N in the statements), the node times jT/N.
Disagreements with the author's review (shown 2026-10-19T03:40:29Z): none
