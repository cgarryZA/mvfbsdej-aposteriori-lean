### B:abstract, B:discussion, B:eq:mvfbsdej, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:nodewise, B:rem:zfeedback, B:sec2:progressive, B:sec2:reps, B:sec8:fine-reference, B:sec:contres, B:ssec:lqinv, B:thm:cont: Dissertation.WellPosedness.System.tupleAt
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 0b900ec4a75a6b31755afe5c94aee280 (pl-fp-v1:2a7c18adf0bf6d8bba70ddaba8b58e0c6486f760f53be280b2a284ac6dd21d4b)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:31Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:32Z):
# Reading (locked): def WellPosedness.System.tupleAt

Paper notion: Theta_t := (X_t, Y_t, Z_t, U_t) in H = R^n x R^m x R^{m x d} x L^2(nu;R^m), §1/§2.1,
with law mu_t = Law(Theta_t) in P_2(H).
Faithful Lean definition: omega |-> (X_t(omega), Y_t(omega), Z_t(omega), U_t(omega)) as an element of
the Hilbert product H whose norm is the Hilbert (l^2) product norm (|x|^2+|y|^2+|z|_F^2+||u||^2)^{1/2}
(Lean's default Prod norm is the sup norm -- see the remark in the stateVec reading: W_2 would then
differ by bounded factors; a faithful H uses WithLp 2 or an equivalent Hilbert structure). Z at
time t is the representative Z_t (no left limit), U_t the L^2(nu) element.
Comparison (verdict recorded 2026-10-19T03:50:20Z):
# Comparison: def WellPosedness.System.tupleAt (Tuple.lean:239-246)

Lean: tupleAt nu X Y Z U s omega : TupleH nu n m d := (toLp (i |-> X i s omega), toLp (k |-> Y k s
omega), toLp (p |-> Z p.1 s omega p.2), uLift nu (e k |-> U k s omega e)); TupleH = Tuple of
EuclideanSpace (Fin n), EuclideanSpace (Fin m), EuclideanSpace (Fin m x Fin d) (Frobenius),
L^2(nu; EuclideanSpace (Fin m)).
Against my reading: Theta_s(omega) = (X_s, Y_s, Z_s, U_s) in H: matches as a point of
R^n x R^m x R^{m x d} x L^2(nu;R^m); Z_s unchanged (no left limit), U_s as the L^2(nu) class (0 when not
square integrable: a dt x dP-null set for U in H^2_N).
Norm: my reading flagged that Lean's product norm is the sup norm. TupleH indeed carries the
maximum of the channel norms (Tuple.lean docstring), not the Hilbert norm. But that norm belongs to
the type TupleH, not to tupleAt; the law of tupleAt (a measure) does not depend on it, L^2
membership/finite second moment is the same for the two equivalent norms (||theta|| <=
|toL2 theta| <= 2||theta||), and the paper's W_2 (Hilbert norm) is supplied separately as w2H via
toL2 (HilbertW2.lean), which is what the spec-level Assumption 2.3 uses (LipInteriorAt: w2H). The
channel norms used in the assumptions are taken channel by channel. So the max norm does not
enter the meaning of tupleAt.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) The tuple space is the product type TupleH, whose own norm is the
maximum of the channel norms. tupleAt only produces the point (X_s, Y_s, Z_s, U_s), and its law
does not depend on that norm. Finite second moment is the same under the equivalent Hilbert norm,
and the paper's W_2 for the Hilbert norm is provided separately (w2H through toL2) and is what the
Assumption 2.3 spec uses. (2) Z_s is the vector of its entries over Fin m x Fin d (the Frobenius
norm). (3) U_s is the L^2(nu;R^m) class uLift, junk 0 only on a dt x dP-null set for U in H^2_N.
Disagreements with the author's review (shown 2026-10-19T03:52:03Z): The author's review is empty: the marker at acceptance/review/definitions.md:176 carries no text,
so it records no reading. It should record that tupleAt is the point (X_s, Y_s, Z_s, U_s) of
TupleH, with Z_s as the vector of its entries (the Frobenius norm) and U_s as the L^2(nu;R^m) class
uLift (junk 0 only on a null set). It should also record that TupleH's own norm is the maximum of
the channel norms, not the paper's Hilbert norm. That does not affect tupleAt or the laws built
from it, because the paper's W_2 is supplied separately (w2H through toL2, used by the Assumption
2.3 spec), but a review must say so.
