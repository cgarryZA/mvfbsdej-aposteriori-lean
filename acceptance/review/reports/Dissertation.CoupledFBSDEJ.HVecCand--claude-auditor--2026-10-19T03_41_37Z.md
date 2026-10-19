### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Dpi, B:def:Epi, B:discussion, B:eq:Dpi, B:eq:intro-epi, B:eq:intro-equiv, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:lawbridge, B:prop:pert, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec:deepsolver, B:ssec:matched, B:ssec:rank, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel: Dissertation.CoupledFBSDEJ.HVecCand
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 59b5a292e64875950000000000000000 (pl-fp-v1:f50669ab3354fca4b49c6273f24d3080316c7b2d62d9f133bcdfc74d4451976d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:37Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:41Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecCand (locked before any Lean).

Paper notion (Intro l.156-163, §3 l.367-371, the solution space S_pi l.435-455, §3.4 l.582-586):
a candidate is a tuple Theta^ = (X^, Y^, Z^, U^, M^) on the grid pi with
   X^_i in R^n (0<=i<=N), Y^_i in R^m (0<=i<=N), Z^_i in R^{m x d} (0<=i<N),
   U^_i in L^2(nu;R^m) (0<=i<N), M^_i in R^m (0<=i<=N),
in S_pi: each component F_{t_i}-adapted and square-integrable, M^_0 = 0 and M^ admissible
(Def 3.3: E_i[Delta M_i] = 0, E_i[Delta M_i Delta W_i^T] = 0, E_i[Delta M_i (int a dNtilde_i)^T] = 0
for every square-integrable F_{t_i}-measurable L^2(nu) integrand a). It need not satisfy the
scheme. The same type also serves for the exact discrete solution Theta^pi.
A faithful Lean structure may:
 * be pure data (five random sequences indexed by N, values at indices beyond N ignored), with
   adaptedness, integrability and admissibility imposed as hypotheses where the paper imposes
   them (Epi is defined "for any candidate in S_pi"); this is a harmless representation choice
   provided the propositions that use it impose the S_pi conditions (otherwise a proposition
   quantifying over all HVecCand would be broader, which is fine for efficiency-type claims
   only if they remain true);
 * use general (real inner product / Hilbert) spaces for the five value spaces (broader; the
   paper's R^n, R^m, R^{m x d} with Frobenius norm, L^2(nu;R^m) are instances), as long as the
   norms used in Dpi are the paper's (Euclidean, Frobenius, L^2(nu)).
Check: U^ is L^2(nu;R^m)-valued (not a single mark value); Z^ uses the Frobenius norm; the M
component is present (fifth channel).
Possible representation: the Brownian and jump integrands (Z^_i, U^_i) combined into one
element of the Hilbert direct sum R^{m x d} (+) L^2(nu;R^m) (l^2-sum norm), with a single
"martingale driver" z |-> z_W Delta W_i + int z_U dNtilde_i. That is harmless iff the squared norm
of the combined element is |Z|_F^2 + ||U||^2_{L^2(nu)} (l2 / Hilbert sum, not sup norm) and the
driver splits as the sum of the Brownian and compensated-Poisson increments. Then Dpi's term
sum_i tau E||(Z,U)^_i - (Z,U)^pi_i||^2 equals the paper's Z + U terms.
Comparison (verdict recorded 2026-10-19T03:40:20Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecCand.
Lean: over drivers D (node sigma-algebras F_i, step tau, increment steps I_i with H-valued
integrands): X : Fin n -> Fin (N+1) -> Omega -> R, Y : Fin m -> Fin (N+1) -> Omega -> R,
Z : Fin m -> Fin N -> Omega -> H, M : Fin m -> Fin (N+1) -> Omega -> R; all MemLp 2; X, Y, M
F_i-strongly measurable, Z F_i-strongly measurable at step i; M_0 = 0 a.e.;
E[M_{i+1} - M_i | F_i] = 0; <I_i U, M_{i+1} - M_i>_{L^2} = 0 for every U in L^2(F_i; H).
Against the reading:
 * Five channels: X (n coords, i <= N), Y (m coords, i <= N), M (m coords, i <= N), and the two
   integrands combined: Z c i in H = R^d (+)_2 L^2(nu) for the Levy drivers is
   (row c of Z_i, coordinate c of U_i); l^2-sum norm |Z_{c.}|^2 + ||U_c||^2 (WithLp 2 product),
   and the driver of the combined integrand is z . Delta W + int u dNtilde (the reading's
   anticipated harmless representation). Index ranges match (Fin (N+1), Fin N).
 * S_pi conditions are fields: adapted, square-integrable, M_0 = 0, admissible.
 * Admissibility: E_i[Delta M] = 0 is M_mart. The paper's conditional orthogonality
   E_i[Delta M Delta W^T] = 0, E_i[Delta M (int a dNtilde_i)^T] = 0 is stated as unconditional
   L^2 orthogonality of each coordinate Delta M^c to I_i U for every F_i-measurable L^2
   integrand U. These are equivalent for the Levy increment step: (=>) take U = 1_A (e_k, 0) and
   1_A (0, a), A in F_i (I_i(1_A h) = 1_A I_i h, coeFn_levyL2StepOver_I_indicatorConstLp), giving
   the conditional identities; (<=) the conditional identities give orthogonality for bounded
   F_i-coefficients, and density plus the isometry of I_i extend it to all L^2(F_i; H).
 * Generality (any inner-product H, any drivers D) is broader structure; the paper's candidate is
   the instance at the Levy drivers over the enlarged filtration, which the statements use.
 * Not required to satisfy the scheme: correct.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) R^n-, R^m-valued sequences stored coordinatewise (Fin n -> Fin (N+1) -> Omega -> R); squared
Euclidean norms become coordinate sums downstream.
(2) The Brownian and jump integrands are stored together per backward coordinate c as
(Z_{c.}, U_c) in H = R^d (+)_2 L^2(nu) with the l^2 product norm, so sum_c ||Z_c||^2 =
|Z|_F^2 + ||U||^2_{L^2(nu;R^m)} and I_i(z,u) = z.Delta W_i + int u dNtilde_i.
(3) Admissibility as unconditional L^2 orthogonality of Delta M^c to every increment I_i U with U
in L^2(F_i; H), plus E[Delta M|F_i] = 0: equivalent to the conditional identities of Def 3.3 for
the Levy increment step (I_i is F_i-linear on indicators; density + isometry).
(4) Abstract drivers D and inner-product space H: the paper's candidate is the instance at the
Levy grid drivers with tau = T/N used by the statements. M_0 = 0 only a.e.
Disagreements with the author's review (shown 2026-10-19T03:40:28Z): No disagreement on the meaning; the review omits two points that carry the faithfulness: (1) the
integrand channel stores, per backward coordinate c, the pair (Z_{c.}, U_c) in R^d (+)_2 L^2(nu)
(it is stated only in the Dpi/Epi entry); (2) admissibility is stated as unconditional L^2
orthogonality of each Delta M^c to every increment I_i U of an F_i-measurable L^2 integrand, plus
E[Delta M | F_i] = 0, which is equivalent to Definition 3.3's conditional identities for the Levy
increment step (I_i commutes with multiplication by indicators of F_i-sets; density and the
isometry give the converse); the review should say so.
