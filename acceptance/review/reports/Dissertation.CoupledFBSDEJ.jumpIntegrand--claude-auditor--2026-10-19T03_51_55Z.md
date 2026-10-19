### B:abstract, B:def:incr-adm, B:lem:kw, B:rem:finiteinf, B:sec3:kw-unique, B:sec8:lsmc-identities, B:sec:scheme, B:ssec:sine: Dissertation.CoupledFBSDEJ.jumpIntegrand
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash c675ca4c6fe27c17c5dec2213566e559 (pl-fp-v1:c2609cb1d6cf9212a43f8bb5b2ad9eb1035b80939a7373e841da3e9ddf0fec62)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:55Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:31Z):
# Reading (locked): def CoupledFBSDEJ.jumpIntegrand

Paper notion: "jump integrand" in the paper (§2.1: "state, value, Brownian integrand and jump
integrand X_t, Y_t, Z_t, U_t") is U: the L^2(nu;R^m)-valued integrand of the compensated Poisson
integral in the backward equation (continuous: U_t; discrete: U_i in L^2(Omega,F_{t_i};
L^2(nu;R^m))), measured in ||.||_{L^2(nu)}. In the forward equation the jump coefficient
h(s,Theta_s^-,e,mu_s^-) is the forward jump integrand. Alternatively, the name may denote the
integrand e |-> h(t,theta,e,mu) obtained from the L^2(nu;R^n)-valued coefficient via the
representative h(t,theta,mu)(e) = h(t,theta,e,mu) (§2.3).
Faithful Lean definition: an L^2(nu; R^k)-valued object (or a function of e whose L^2(nu)
class is the paper's element), with the L^2(nu) norm, mark space sigma-finite; if it is the
pointwise reading of the L^2(nu)-valued coefficient, the pointwise function must be a
representative (ae-equal) of the Lp element, jointly Borel in its arguments.
Comparison (verdict recorded 2026-10-19T03:47:34Z):
# Comparison: def CoupledFBSDEJ.jumpIntegrand (LevyL2GridDriversEnl.lean:49-60)

Lean: jumpIntegrand d nu : L^2(nu) ->_li LevyL2Integrand d nu = WithLp 2 (EuclideanSpace R (Fin d) x
L^2(nu)), u |-> (0, u); linear, norm-preserving (||(0,u)||_2 = ||u||).
Against my reading: I anticipated either the jump integrand U itself or the pointwise reading of the
L^2(nu)-valued coefficient. It is a third, closely related object: the embedding of a jump integrand
(mark profile u in L^2(nu)) into the joint one-step integrand space R^d x_2 L^2(nu) of the cell map
(z, u) |-> z . DeltaW + int u dNt (levyCellMap), with zero Brownian part. That is exactly how the paper's
int_E a DeltaNt_i (Definition 3.3, Lemma 3.4) sits inside the Brownian-Poisson increment: the
jump channel of the joint integrand. The L^2 product norm |z|^2 + ||u||^2_{L^2(nu)} is the
paper's channel norm; the embedding is an isometry, as it must be for the jump isometry
E|int a DeltaNt|^2 = tau ||a||^2 to follow from the joint one (levyCellMap_jumpIntegrand: the cell map
of (0,u) is the compensated integral of u). Scalar profiles; vector integrands componentwise.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:51:46Z): none
