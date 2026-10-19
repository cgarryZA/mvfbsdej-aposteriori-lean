### B:abstract, B:discussion, B:eq:mvfbsdej, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:nodewise, B:rem:zfeedback, B:sec2:progressive, B:sec8:fine-reference, B:sec:contres, B:ssec:lqinv, B:thm:cont: Dissertation.WellPosedness.System.jumpProc
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash bfa4317d32adaf7b2cab0921e18838d1 (pl-fp-v1:ed914efee604e15d0baf2ec38b4116df10bf7093d55985d2256a986172d53f57)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:30Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:32Z):
# Reading (locked): def WellPosedness.System.jumpProc

Paper notion: the jump coefficient evaluated along the predictable tuple:
(s,e) |-> h(s, Theta_s^-, e, mu_s^-) = h(s, X_{s-}, Y_{s-}, Z_s, U_s, e, mu_s^-) in R^n
(L^2(nu;R^n)-valued in e), Theta_s^- = (X_{s-},Y_{s-},Z_s,U_s), mu_s^- = Law(Theta_s^-) the predictable
law (§2.1, §2.3); integrand of int int h Nt(ds,de) in the forward equation.
Faithful Lean definition: (s,omega,e) |-> h(s, leftLim tuple, e, Law(leftLim tuple)) with left limits
of X and Y (not X_s, Y_s), Z_s, U_s as they are, and the law of THAT predictable tuple (not
mu_s). Edge: left limit at s=0 (convention X_{0-} = X_0) -- immaterial for the integral; Lean's
leftLim of a non-convergent path is junk (if the path is cadlag, fine). Note mu_s^- = mu_s for a.e.
s (X_{s-} = X_s a.s. for each fixed s for a process with no fixed jump times) -- but the paper uses
mu_s^-, so either is acceptable only with that argument.
Comparison (verdict recorded 2026-10-19T03:50:20Z):
# Comparison: def WellPosedness.System.jumpProc (Solves.lean:122-126)

Lean: jumpProc T gamma i s omega e := indicator_{[0,T]}(s) * gamma i s omega e -- "a representative gamma
of the jump coefficient", cut to [0,T].
Against my reading: I expected (s,omega,e) |-> h(s, Theta_s^-, e, mu_s^-) with left limits of X, Y and
the law of the predictable tuple. jumpProc itself evaluates nothing: it is the externally supplied
function gamma cut to [0,T]. The tie to h is made in PaperAdmissible.jump_rep: for a.e. s in [0,T],
a.s., gamma(., s, omega, .) =nu-ae h(s, tupleAt(leftLimProc X, leftLimProc Y, Z, U) s omega, .,
lawP2 P (that tuple)) -- left limits of X and Y, Z and U unchanged, law of the predictable tuple
(mu_s^-), exactly as in my reading, holding dt x dP x nu-a.e. Wherever jumpProc enters the solution
notion (PaperWeakSolution.fwd) gamma is constrained by jump_rep, and the paper's identities are
dt-a.e. (§2.2) with a P x E-measurable representative (companion (2.4)). So the composite means the
paper's jump integrand; jumpProc alone is the cut-off of a representative.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choice: jumpProc is not an evaluation of h. It is a separately quantified
representative gamma, cut to [0,T]. The meaning h(s, X_{s-}, Y_{s-}, Z_s, U_s, e, mu_s^-) is
imposed by PaperAdmissible.jump_rep, with left limits via leftLimProc and the law of the
predictable tuple, for a.e. s, a.s., nu-a.e. That is harmless because the paper's coefficient
identities are dt-a.e. and the L^2 Poisson integral depends only on the dt x dP x nu class of the
integrand. Every use of jumpProc in the solution notion sits alongside jump_rep, and
ContinuousSolution quantifies gamma existentially.
Disagreements with the author's review (shown 2026-10-19T03:52:03Z): The author's review is empty: the marker at acceptance/review/definitions.md:190 carries no text,
so it records no reading. For this definition that matters, because jumpProc does not evaluate h
at all. It is an externally supplied function gamma cut to [0,T]. Its meaning
h(s, X_{s-}, Y_{s-}, Z_s, U_s, e, mu_s^-) is imposed only by PaperAdmissible.jump_rep (a.e. s,
a.s., nu-a.e.). A review should record that this tie is what makes it faithful, and that every use
of jumpProc in the solution notion sits alongside jump_rep.
