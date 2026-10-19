### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Dpi, B:def:Epi, B:discussion, B:eq:Dpi, B:eq:intro-epi, B:eq:intro-equiv, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:lawbridge, B:prop:pert, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec:deepsolver, B:ssec:matched, B:ssec:rank, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel: Dissertation.CoupledFBSDEJ.HVecCand.Z
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 3315643ba24f586541b26bb45924c220 (pl-fp-v1:f98b689e52ec63f0b2ee5a298fe12567456165ef195ea888c6588fa5d8581add)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:38Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:41Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecCand.Z (locked before any Lean).

The projection giving the Brownian integrand component Z^ = (Z^_i)_{i=0..N-1},
Z^_i in R^{m x d} with the Frobenius norm (or a Hilbert space instantiable by it, e.g. linear maps
R^d -> R^m with the Hilbert-Schmidt norm, or (Fin d -> R^m) with the l^2 product norm), random,
F_{t_i}-adapted, square-integrable. Values at i >= N ignored. The norm used for Z in Dpi must be
the Frobenius norm (an operator norm instead would be unfaithful for d > 1 and m > 1).
If the Lean's Z channel is the combined martingale integrand (Z, U) in a Hilbert sum
R^{m x d} (+) L^2(nu;R^m), the projection is faithful iff that sum carries the l^2 (Hilbert) norm
|Z|_F^2 + ||U||^2_{L^2(nu)} and the driver increment of the combined integrand is
Z Delta W_i + int U dNtilde_i.
Comparison (verdict recorded 2026-10-19T03:40:21Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecCand.Z: projection
Z : Fin m -> Fin N -> Omega -> H, steps 0..N-1, F_i-measurable, MemLp 2. At the Levy drivers
H = R^d (+)_2 L^2(nu) and Z c i = (row c of Z_i, coordinate c of U_i): the combined integrand
anticipated by the reading; the WithLp 2 product carries the l^2 norm so
sum_c ||Z c i||^2 = |Z_i|_F^2 + ||U_i||^2_{L^2(nu;R^m)} (Frobenius, not operator norm), and the
driver of the combined integrand is z.Delta W_i + int u dNtilde_i (HGridDrivers.incr at the Levy
step). zuAt / integrandCoordEquiv reassemble (Z_i, U_i) in R^{m x d} (+)_2 L^2(nu;R^m).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) The Brownian integrand Z_i in R^{m x d} and the jump integrand U_i in L^2(nu;R^m) are stored
together, per backward coordinate c, as (Z_{c.}, U_c) in R^d (+)_2 L^2(nu) (l^2 product norm), an
isometric re-coordinatisation (integrandCoordEquiv) of (Z_i, U_i) with Frobenius + L^2(nu) norm.
(2) Generic inner-product space H for abstract drivers; the paper's case is the Levy instance.
Disagreements with the author's review (shown 2026-10-19T03:40:29Z): none (the combined-integrand representation (Z_{c.}, U_c) in R^d (+)_2 L^2(nu) is recorded only in
the Dpi/Epi entry; it belongs in the review of this field as well).
