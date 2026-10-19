### B:lem:freezing-error, B:subsec:fulllaw: Dissertation.WellPosedness.tupleNorm
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 61098158c3f1a41eecf2cb42633d0737 (pl-fp-v1:686fdf27b435acfefcbb289ff1e2aba5bed9029a89bfbce0f6b2843e1a9fbf42)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:56:56Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
Reading of def:Dissertation.WellPosedness.tupleNorm
Paper notion: |theta| for theta = (x, y, z, u) in the Hilbert product space
H = R^n x R^m x R^{m x d} x L2(nu;R^m) (used in the growth weight 1 + |theta| + W2(mu, delta_0)
of (6.3), Remark 6.5, Lemma B.1's ||Theta_s^-||_H). As a Hilbert product, the norm is
  |theta| = (|x|^2 + |y|^2 + |z|_F^2 + ||u||^2_{L2(nu)})^{1/2}.
A faithful Lean definition: this l2-combination (sqrt of the sum of squares) with Euclidean,
Frobenius and L2(nu) norms. An equivalent norm (e.g. sum or max of the component norms, which is
the default Lean product norm) changes |theta| by a factor in [1/2, 2] (four components); harmless
where it is only used up to constants, but it would change exact constants (e.g. in Remark 6.5's
C = max C_psi only if the modulus and the Hölder condition use different norms) and the meaning of
W2 on P2(H) if W2 is built on the same norm. The matrix norm must be Frobenius (not operator/sup).
Comparison (verdict recorded 2026-10-19T03:47:25Z):
Comparison: def:Dissertation.WellPosedness.tupleNorm (WellPosedness/Assumptions.lean:201-203)

Lean: tupleNorm θ = ‖θ.1‖ + ‖θ.2.1‖ + ‖θ.2.2.1‖ + ‖θ.2.2.2‖ on a product of four inner-product
spaces; for H = TupleH: |x| + |y| + |z|_F (Euclidean on Fin m × Fin d) + ‖u‖_{L²(ν)}.
Against my reading: I anticipated |θ| = the Hilbert norm of H (used in the growth weight of (6.3)).
The Lean declaration is a different paper notion, stated in its docstring: the sum of the four
channel norms "|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)}" on the right-hand side of Assumption 2.3. Its uses
confirm this role: every use is in a Lipschitz bound L (tupleNorm(Θ − Θ') + W₂) (StateLawLipschitz,
StateLawLipschitzAt, FreezingStep — the Lemma B.1 claim's closure —, the benchmark Lipschitz
proofs), while the growth weight of the time modulus uses ‖toL2 θ‖, the Hilbert norm, separately
(TimeModulus.lean:53). So the definition matches the paper's expression exactly where it is used;
the Hilbert-norm notion is carried by toL2, not by this declaration. Channel norms are the
paper's (Frobenius for Z, L²(ν) for U).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:56:51Z): none
