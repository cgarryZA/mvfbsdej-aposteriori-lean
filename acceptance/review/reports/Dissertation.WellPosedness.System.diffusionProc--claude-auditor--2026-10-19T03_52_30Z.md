### B:abstract, B:discussion, B:eq:mvfbsdej, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:nodewise, B:rem:zfeedback, B:sec2:progressive, B:sec8:fine-reference, B:sec:contres, B:ssec:lqinv, B:thm:cont: Dissertation.WellPosedness.System.diffusionProc
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 38de1bfa70e0d9f65621b71beed53a93 (pl-fp-v1:fd9aff9beb5c0bd26e0e59d9f3ee7c2164e3f1a2485d8caab9e82efe2b0b9bc1)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:30Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:32Z):
# Reading (locked): def WellPosedness.System.diffusionProc

Paper notion: the diffusion coefficient evaluated along the solution: s |-> sigma(s, Theta_s, mu_s)
in R^{n x d}, with Theta_s = (X_s,Y_s,Z_s,U_s) and mu_s = Law(Theta_s) in P_2(H) (full-tuple law)
-- the integrand of int sigma dW in (1.1); Appendix B.1 writes sigma_s := sigma(s,Theta_s,mu_s).
Faithful Lean definition: (s,omega) |-> sigma(s, tupleAt s omega, Law(tupleAt s)) with the law of
the full tuple (pushforward of P under omega |-> Theta_s(omega) into H), not the state law only
(unless the coefficient is restricted), evaluated at the non-left-limit tuple Theta_s. Matrix-valued
n x d. (Using Theta_s rather than Theta_s^- is the paper's choice for b, sigma, f.)
Comparison (verdict recorded 2026-10-19T03:50:20Z):
# Comparison: def WellPosedness.System.diffusionProc (Solves.lean:104-108)

Lean: diffusionProc P T C X Y Z U i s omega j := indicator_{[0,T]}(s) * C.sigma s (tupleAt nu X Y Z U s
omega) (lawP2 P (tupleAt nu X Y Z U s)) (i, j).
Against my reading: entry (i,j) of sigma(s, Theta_s(omega), mu_s), Theta_s = (X_s, Y_s, Z_s, U_s)
(not left limits), mu_s = Law(Theta_s) on H (pushforward of P under the full tuple): matches.
Cut to 0 off [0,T]: harmless. lawP2 is the Dirac mass at 0 when the tuple is not square integrable
-- for a tuple of the class this happens only on a dt-null set of times (Z_s, U_s in L^2 for a.e. s),
invisible to the integral and to the dt-a.e. identities. tupleAt's U-channel is uLift (0 off
L^2(nu), null set).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) The process is cut to zero off [0,T] and read entrywise (i, j). (2)
The law is lawP2 P (tupleAt ...), the pushforward of the full tuple Theta_s, but the Dirac mass at
0 when the tuple is not in L^2. For a tuple of the class that happens only on a dt-null set of
times, which the stochastic integral and the dt-a.e. identities do not see. (3) The U-channel of
tupleAt is the L^2(nu) class uLift, with junk 0 only on a null set. The coefficient is evaluated at
Theta_s, not at the left limits, as the paper does for sigma.
Disagreements with the author's review (shown 2026-10-19T03:52:03Z): The author's review is empty: the marker at acceptance/review/definitions.md:187 carries no text,
so it records no reading. It should record that diffusionProc is entry (i, j) of
sigma(s, Theta_s, Law Theta_s), with the full-tuple law and evaluation at Theta_s (not the left
limits), cut to [0,T]. lawP2 is the Dirac mass at 0 when the tuple is not in L^2, which for a tuple
of the class happens only on a dt-null set of times.
