### B:abstract, B:app:wp, B:cor:uniq, B:def:Dpi, B:def:incr-adm, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:kw, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec3:kw-unique, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:sec:scheme, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: LevyStochCalc.Poisson.SimpleProfile.stepIntegral
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash b3a2369982d5c4d3d39ab43903aa4b49 (pl-fp-v1:5a20a7d98d924ed7e9034d90f8ce2153c0b0519894609fe69096ae68b30775e1)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:36Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:40Z):
Reading for def:LevyStochCalc.Poisson.SimpleProfile.stepIntegral (locked before any Lean).

Paper notion: the compensated Poisson integral of a mark profile over a time cell,
int_E a(e) Ntilde((s,t], de) (Def 3.3 with (s,t] = (t_i,t_{i+1}]). For a simple profile
a = sum_k c_k 1_{B_k} it must be the random variable
   omega |-> sum_k c_k * Ntilde(omega)((s,t] x B_k),
   Ntilde((s,t] x B_k) = N((s,t] x B_k) - (t - s) nu(B_k).
Checks: the cell is half-open (s,t] (for Lebesgue intensity and a.s. no fixed-time atoms the
choice of open/closed ends is a.s. irrelevant, so [s,t) or [s,t] would be a harmless
representation choice); the compensator is (t-s) nu(B_k) (Lebesgue measure of the time cell times
nu(B_k)); for s >= t the cell is empty and the value 0 (fine). It must satisfy linearity and the
isometry E|.|^2 = (t-s) sum ... = (t-s)||a||^2_{L^2(nu)} - these are theorems, not part of the
definition.
Comparison (verdict recorded 2026-10-19T03:40:20Z):
Comparison for def:LevyStochCalc.Poisson.SimpleProfile.stepIntegral:
stepIntegral G N a b omega = sum_k G.c k * N.compensated (Ioc a b x G.B k) omega.
Against the reading: sum_k c_k Ntilde((s,t] x B_k) with half-open cell (a,b] as printed in Def
3.3 (Ntilde((t_i,t_{i+1}], de)); compensator (referenceIntensity of the cell) = (b-a)_+ (on
[0,inf)) * nu(B_k), finite since nu(B_k) finite. For b <= a the cell is empty and the value 0.
(For a < 0 the intensity is that of the part in [0,inf): irrelevant, the paper uses a = t_i >= 0.)
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:40:27Z): none
