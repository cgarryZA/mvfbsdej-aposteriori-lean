### B:abstract, B:def:Dc, B:def:Reg, B:discussion, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:zfeedback, B:sec8:fine-reference, B:thm:cont: Dissertation.Aposteriori.zMat
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 99d0b85bedb5d9539874e43f091a6c78 (pl-fp-v1:d5de979f11a0dacc7c499e452c6e0df29b65e123769b06c073b6ce1a51e1736c)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:39Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:31Z):
# Reading (locked): def zMat

Paper notion (implementation name): Z as an m x d matrix: §2.1 "Z_t in R^{m x d}" with the Frobenius
norm |.|_F (Assumptions 2.3-2.5, D_pi, R(tau)); Z DeltaW_i is the matrix-vector product. The name
suggests a conversion of a Z represented in some other type (e.g. a vector in EuclideanSpace R
(Fin m x Fin d), or a function Fin m -> EuclideanSpace R (Fin d), or a linear map R^d -> R^m) to a
Matrix (Fin m) (Fin d) R.
Faithful Lean definition: a bijective linear identification under which the representation's norm
equals the Frobenius norm |z|_F = (sum_{k,l} z_{kl}^2)^{1/2}, and the action on DeltaW is the
matrix-vector product. If the representation's norm is the operator norm or sup norm, it is NOT the
Frobenius norm, and the isometry E|Z DeltaW|^2 = tau E|Z|_F^2 would fail/change.
Comparison (verdict recorded 2026-10-19T03:47:05Z):
# Comparison: def zMat (Channels.lean:53-56)

Lean: zMat Z omega s := WithLp.toLp 2 (p |-> Z p.1 s omega p.2) : EuclideanSpace R (Fin m x Fin d).
Against my reading: a linear identification of Z_s(omega) in R^{m x d} whose norm is the Frobenius
norm: PiLp 2 over Fin m x Fin d gives ||z||^2 = sum_{k,j} z_{kj}^2 = |z|_F^2 (enorm_zMat_sq). Entry
(k,j) = row k, column j, consistent with rowsEquiv/integrandCoordEquiv used for the candidate's Z.
It is not a Matrix type and does not carry the action on DeltaW; that action is taken
coordinatewise elsewhere (sum_j Z_kj DeltaW^j), so no operator- or sup-norm confusion arises.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choice: the m x d matrix Z_s(omega) is the vector of its entries in
EuclideanSpace R (Fin m x Fin d) rather than a Matrix. The PiLp-2 norm of that vector is exactly the
Frobenius norm, and the (k, j) indexing agrees with rowsEquiv for the candidate's Z. The
matrix-vector action on DeltaW is taken coordinatewise elsewhere, so no operator-norm or sup-norm
reading enters.
Disagreements with the author's review (shown 2026-10-19T03:51:33Z): none
