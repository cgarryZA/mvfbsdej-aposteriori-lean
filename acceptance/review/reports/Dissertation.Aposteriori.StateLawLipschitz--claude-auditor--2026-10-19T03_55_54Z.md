### B:subsec:fulllaw: Dissertation.Aposteriori.StateLawLipschitz
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash b3a3145ebd3b73f4bca96536e3d30e84 (pl-fp-v1:55051c35d0300e1d86f6744e24d1e4cb7ef8ada7741c70050af93c7f9b5a1f0a)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:55:54Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
Reading of def:Dissertation.Aposteriori.StateLawLipschitz
Paper notion: Assumption 2.3 in the state-law case: there is L >= 0 such that for dt-a.e. t in
[0,T] and every pair of diagonal inputs (Theta, Law(Theta)), (Theta', Law(Theta')) in D_t, a.s.
  |delta b| + |delta sigma|_F + ||delta h||_{L2(nu)} + |delta f|
      <= L (|delta X| + |delta Y| + |delta Z|_F + ||delta U||_{L2(nu)} + W2(rho, rho')),
where now the law arguments are the state laws rho = Law(X), rho' = Law(X') and W2 is on P2(R^n);
and the terminal condition |delta g_T| <= L(|delta X_T| + W2(Law X_T, Law X'_T)) for all
X_T, X'_T in L2(F_T; R^n).
A faithful Lean definition: the state-law analogue of the full-tuple Lipschitz assumption with the
interior condition holding for (a.e. / every node / every) t (whichever variant the Lean name
denotes; the paper's continuous version is dt-a.e., the discrete Convention 3.1 requires every
node), quantified over diagonal pairs (random tuples with their own state laws) or more strongly
over all points and laws (a pointwise "off-diagonal" Lipschitz bound |psi(t,theta,rho) -
psi(t,theta',rho')| <= L(|theta - theta'| + W2(rho, rho')) implies the diagonal one, and would be a
stronger hypothesis). The sum of the four norms on the left, the coefficient norms (Frobenius,
L2(nu)), and the L constant shared by interior and terminal parts. L >= 0.
Comparison (verdict recorded 2026-10-19T03:45:46Z):
Comparison: def:Dissertation.Aposteriori.StateLawLipschitz (Aposteriori/StateLaw.lean:157-179)

Lean: for a.e. t ∈ [0,T] (Lebesgue on Icc 0 T), for all Θ, Θ' : Ω → H strongly ℱ_t-measurable and
in L², a.s. |δb̃| + |δσ̃| + ‖δh̃‖ + |δf̃| ≤ L (tupleNorm(Θ − Θ') + W₂(Law X, Law X')), the coefficients
evaluated at (Θ, Law X), (Θ', Law X') with Law X = lawP2 P (Θ.1), W₂ = w2P on P₂(ℝⁿ) (Euclidean),
tupleNorm = |δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} (sum of the channel norms, as printed).
Against my reading: the interior inequality of Assumption 2.3 in the state-law case, dt-a.e., along
diagonal pairs (random F_t-measurable L² tuples with their own state laws), a.s., with the paper's
four coefficient norms (Euclidean, Frobenius via EuclideanSpace on Fin n × Fin d, L²(ν), Euclidean)
and the paper's RHS. ✓ The definition is the interior part only (its docstring says so); the
terminal condition is unchanged in the state-law case (g already takes P₂(ℝⁿ)) and is the separate
LipTerminal. L ≥ 0 is not a field, but a negative L makes the condition unsatisfiable for any
nontrivial H (take Θ' = Θ + c), so nothing is gained by omitting it. Not off-diagonal (no
arbitrary point/law pairs), as the paper's Assumption 2.3.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:55:49Z): none
