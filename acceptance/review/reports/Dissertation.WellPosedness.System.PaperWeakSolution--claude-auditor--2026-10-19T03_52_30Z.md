### B:abstract, B:discussion, B:eq:mvfbsdej, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:nodewise, B:rem:zfeedback, B:sec8:fine-reference, B:sec:contres, B:ssec:lqinv, B:thm:cont: Dissertation.WellPosedness.System.PaperWeakSolution
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 0dd47e8a79576bf20000000000000000 (pl-fp-v1:548810fe1944bd5aaa604f0ac1624282d93688676d2b2723c2d83a963efbd173)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:30Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:31Z):
# Reading (locked): def WellPosedness.System.PaperWeakSolution

Paper notion: the solution notion of (1.1) used by paper B ("a square-integrable solution ... if it
solves the equations and lies in S"; the companion paper's existence/uniqueness Theorems 3.3/3.5
deliver it). "Weak" in the implementation's naming presumably refers to the companion paper's
notion where Z,U are dt x dP(-x nu) classes with fixed predictable representatives and coefficient
identities hold dt-a.e. (§2.2), or to a formulation of the equations "for each t a.s."; it should
not be a probabilistically weak solution (on another basis), since paper B works on the fixed
standing basis.
Faithful Lean definition: an admissible tuple (PaperAdmissible / class S) together with:
 * forward equation for every t in [0,T], a.s.: X_t = xi_0 + int_0^t b(s,Theta_s,mu_s) ds
   + int_0^t sigma(s,Theta_s,mu_s) dW_s + int_0^t int_E h(s,Theta_s^-,e,mu_s^-) Nt(ds,de);
 * backward equation for every t in [0,T], a.s.: Y_t = g(X_T,Law X_T) + int_t^T f(s,Theta_s,mu_s) ds
   - int_t^T Z_s dW_s - int_t^T int_E U_s(e) Nt(ds,de);
 * full-tuple law mu_s = Law(Theta_s) on H, predictable tuple Theta_s^- = (X_{s-},Y_{s-},Z_s,U_s)
   and its law mu_s^- for h;
 * integrability of the coefficient processes so that the integrals are genuine (no junk zero),
   which under Assumption 2.2/2.3 follows from the class.
"For each t a.s." vs "a.s. for all t" are equivalent for cadlag processes; acceptable.
If the equations are written with b,f integrals as Bochner pathwise integrals, junk 0 for
non-integrable paths must be excluded by integrability.
Comparison (verdict recorded 2026-10-19T03:50:20Z):
# Comparison: def WellPosedness.System.PaperWeakSolution (PaperWeakSolution.lean:163-216)

Lean: extends PaperWeakTuple F P nu T X Y Z U and PaperAdmissible F P T C X Y Z U gamma, plus
fwd (for each i: a cadlag version M of the multidim Ito integral of row i of sigma along Theta; a.s.,
for all t in [0,T], X_{i,t} = xi0_i + int_{[0,t]} b_i ds + M_t + (cadlag compensated-Poisson L^2
integral of gamma_i)_t) and bwd (for each k: a cadlag version M of int Z_k dW; a.s., for all t in
[0,T], Y_{k,t} = g_k(X_T, Law X_T) + int_{[t,T]} f_k ds - (M_T - M_t) - (J_T - J_t), J the cadlag
compensated L^2 integral of U_k).
Paper notion: the companion paper's "Theta in H^2_weak satisfying (1.1)" (its §3: L^2(0,T;R^j) =
cadlag adapted with E int_0^T |V|^2 < inf; H^2_W, H^2_N predictable; "both identities a.s. for every
t, the null set independent of t, h at the predictable tuple"); paper B uses it only through
SolutionS (adding the S^2 bounds). (I read the companion's text in /home/user/mvfbsdej-well-
posedness/paper/sections/03-main-results.tex at its current revision, which the PaperSpec/A pin
e939294 may precede; the definitions there are as in the Lean docstring.)
Against my reading:
* Admissible tuple + both equations of (1.1) for all t on one full-measure set: matches.
* b, sigma, f at (Theta_s, Law Theta_s), full tuple law on H; h at (Theta_s^-, mu_s^-) via gamma:
  matches (see PaperAdmissible).
* Terminal value g(X_T, Law X_T): matches (terminalVal).
* Ito integrals: LevyStochCalc's L^2 integrals, Brownian with a cadlag version M chosen
  existentially, Poisson as the library's cadlag modification. Matches "both sides cadlag".
* The class here is H^2_weak (E int |X|^2 < inf), not S: as the name says; SolutionS adds
  sup_t E|.|^2. Faithful to the companion notion.
* Integrability of coefficient processes demanded (PaperAdmissible): implied under the assumptions.
* Junk: drift integrals pathwise Bochner, inside "a.s." with finite energy; lawP2 = Dirac 0 off L^2
  only on null time sets for the class (X_T in L^2 follows from the forward equation, cf. the
  companion's Remark 3.2 encoded in PaperWeakS2).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) Coordinate encoding. Each forward and backward identity is stated per
coordinate, with the multidimensional Ito integral of the row and a cadlag version of the Brownian
integral chosen existentially. (2) The identities hold for every t in [0,T] on one full-measure
set, as the papers state ("null set independent of t"). (3) The integrability and measurability of
the coefficient processes are fields (PaperAdmissible); the standing assumptions imply them. (4) h
enters through the representative gamma at the predictable tuple and its law. (5) The tuple class
is the companion's H^2_weak (PaperWeakTuple), and SolutionS adds paper B's S^2 bounds. (6) Junk
values occur only on null sets.
Disagreements with the author's review (shown 2026-10-19T03:52:03Z): none
