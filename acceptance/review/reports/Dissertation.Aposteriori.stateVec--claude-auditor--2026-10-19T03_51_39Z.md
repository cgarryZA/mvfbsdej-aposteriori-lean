### B:abstract, B:def:Dc, B:def:Reg, B:discussion, B:eq:mvfbsdej, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:nodewise, B:rem:zfeedback, B:sec8:fine-reference, B:sec:contres, B:ssec:lqinv, B:thm:cont: Dissertation.Aposteriori.stateVec
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 0efd54d2363a02ffc93a28a56346c14c (pl-fp-v1:99a3d84fc71171862be605a2a9ec204e6c9fec3ea3c31a75487781682e1f762c)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:39Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:30Z):
# Reading (locked): def stateVec

Paper notion (best identification from the paper; the name is an implementation name): the tuple
viewed as a point of the Hilbert state space, §2.3: H := R^n x R^m x R^{m x d} x L^2(nu;R^m),
theta = (x,y,z,u), Theta_t = (X_t,Y_t,Z_t,U_t) (or the discrete Theta_i = (X_i,Y_i,Z_i,U_i)) with
law mu_t = Law(Theta_t) in P_2(H) -- the full-tuple law at which coefficients are evaluated and the
W_2 distances of Assumption 2.3 / Lemma 2.6 are measured. Alternatively, "stateVec" may be the
state X in R^n as a Euclidean vector.
Faithful Lean definition: if it packages the tuple into H, then H must carry the Hilbert product
norm |theta|^2 = |x|^2 + |y|^2 + |z|_F^2 + ||u||_{L^2(nu)}^2 (e.g. WithLp 2 products, Frobenius on
matrices). Lean's default product norm is the sup norm, and the default matrix norm (if any) is not
Frobenius; using them changes W_2 by bounded factors -- the Lipschitz/monotonicity assumptions
(with "there is L") would then be equivalent only up to constants, and identities like Lemma 2.6
W_2^2 <= E(sum of squares) still hold for the sup norm, but exact constants (e.g. in Remark 3.2,
Remark 6.6 effectivity identities) could change; a faithful definition should use the Hilbert norm.
The map must be measurable so that Law(Theta) is a Borel measure on H; L^2(nu;R^m) must be the Lp
space (classes), separable (nu sigma-finite, countably generated). If it is just the state vector
X_t in EuclideanSpace R (Fin n), it must be the genuine X component with the Euclidean norm.
Comparison (verdict recorded 2026-10-19T03:47:05Z):
# Comparison: def stateVec (Dissertation/Aposteriori/Channels.lean:49-51)

Lean: stateVec X t omega := WithLp.toLp 2 (i |-> X i t omega) : EuclideanSpace R (Fin n).
Against my reading: I allowed two identifications; it is the second -- the state X_t(omega) in R^n
as a Euclidean vector (also used for Y in R^m). The norm is the Euclidean norm (PiLp 2), the
paper's |.|. The full-tuple packaging into H is done elsewhere (tupleAt / nodeState), not here.
Matches.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:51:32Z): none
