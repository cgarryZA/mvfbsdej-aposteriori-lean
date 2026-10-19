### B:rem:nodewise: Dissertation.PaperSpec.B.rem_nodewise_linear
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1c90e3fcd478135ef (pl-fp-v1:1841acbc9f03b659ab474dd81dea5447caff1d8287669676d8d1357787b70e9c)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:08Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:40Z):
# Reading: spec:Dissertation.PaperSpec.B.rem_nodewise_linear
Clause: "Remark 3.2: the linear replacement has the printed Lipschitz constant and exact interior
pairing, pointwise at every tuple and pair of laws."

Paper (body.tex:372, Remark 3.2): on the exceptional null time-set the nodewise representative is
  (b, sigma, h, f) := (-beta1 G^T y, -beta1 G^T z, -beta1 G^T u, beta2 G x), at each theta=(x,y,z,u) in H
(law-free, time-free). Claimed: linear and law-free; Lipschitz with constant
max{beta1 ||G||, beta2 ||G||}; meets the interior monotonicity inequality of Ass. 2.5 with equality.

Setting needed: dimensions n, m, d; H = R^n x R^m x R^{m x d} x L^2(nu;R^m) over a mark space
(E, nu) (sigma-finite; the claim is algebraic, any measure space works); G in R^{m x n}
(full rank is the standing Ass. 2.4 but not needed); beta1, beta2 >= 0 (standing Ass. 2.5;
needed for the Lipschitz constant as printed, since with beta<0 the constant would have to be
|beta| ||G||). ||G|| must be the Euclidean OPERATOR norm (Ass. 2.4); a Frobenius norm would give a
different (larger) constant. G^T is the transpose; G^T acts on z columnwise (R^{n x d}) and on u
pointwise in e (L^2(nu;R^n)).

What a faithful formal statement must contain (pointwise, every t if time is an argument):
For all theta=(x,y,z,u), theta'=(x',y',z',u') in H and all laws mu, mu' in P_2(H)
(any pair, as the replacement is law-free; equally any time t on the redefined set):
 (Lip) |db| + |dsigma|_F + ||dh||_{L2(nu)} + |df|
        <= max{beta1||G||, beta2||G||} * (|dx| + |dy| + |dz|_F + ||du||_{L2(nu)} + W2(mu,mu'))
   with db = b(t,theta,mu)-b(t,theta',mu') etc. (the W2 term may be present; it is >= 0, so a
   version without it is stronger and still fine). Norms: Euclidean on R^n, R^m; Frobenius on
   matrices; L^2(nu) norm on u, h.
 (Pair) <db, G^T dy> + <dsigma, G^T dz>_F + <-df, G dx> + int_E <dh(e), G^T du(e)> nu(de)
        = -beta1 (|G^T dy|^2 + |G^T dz|_F^2 + ||G^T du||^2_{L2(nu)}) - beta2 |G dx|^2
   (equality, pointwise, hence also in expectation along diagonal pairs).
Both conclusions for the linear replacement as written (exact signs and factors). Constants:
beta1, beta2, G are given data; the Lipschitz constant is the explicit max (no existential).
The statement is about the replacement map itself (or about coefficients redefined to it at a
time t in the redefined set, evaluated at that t). No other hypothesis (Lipschitz, integrability,
time-regularity of the original coefficients) should be needed or imposed.
Witness: hypotheses only beta1,beta2>=0 (and dimension/measure data) - trivially satisfiable;
e.g. beta1=beta2=1, G=1.
Paper claims this at the revision: yes (Remark 3.2, "These are linear and law-free, Lipschitz with
constant max{...}, and meet the interior monotonicity inequality ... with equality").
Comparison (verdict recorded 2026-10-19T03:38:45Z):
# Comparison: spec:Dissertation.PaperSpec.B.rem_nodewise_linear (Sec3Nodes.lean:77-90)
Item by item against my locked reading:
- Replacement map: `linearGenerator G β₁ β₂` (LinearGenerator.lean:74): b = -(β₁ • (GX G)† y),
  σ = -(β₁ • (GZ G)† z), h = -(β₁ • (GU G ν)† u), f = β₂ • GX G x, time- and law-free. By
  `adjoint_GX/adjoint_GZ/adjoint_GU` (Operators.lean) these adjoints are G^T acting on R^m,
  columnwise on R^{m×d} (Kronecker G^T ⊗ I_d), and markwise on L²(ν). Matches the printed
  (-β₁G^T y, -β₁G^T z, -β₁G^T u, β₂Gx). (The record also carries g = Gx; irrelevant here.)
- Quantifiers: ∀ mark space (E, ν) (any measure), n m d, G (any m×n matrix; full rank not
  required — broader, fine), β₁ β₂ t, 0 ≤ β₁ → 0 ≤ β₂ → ∀ θ θ' : TupleH, ∀ μ μ' : P2 TupleH.
  "pointwise at every tuple and pair of laws": yes. β₁,β₂ ≥ 0 as in my reading (standing Ass. 2.5).
- Lipschitz conclusion: ‖δb‖ + ‖δσ‖ + ‖δh‖ + ‖δf‖ ≤ max(β₁‖GX G‖, β₂‖GX G‖)·(‖δx‖+‖δy‖+‖δz‖+‖δu‖).
  Norms: EuclideanSpace (Euclidean), EuclideanSpace on Fin n × Fin d (Frobenius), Lp 2 ν (L²(ν)).
  ‖GX G‖ is the operator norm of x ↦ Gx between Euclidean spaces = ‖G‖ of Ass. 2.4 (not Frobenius).
  The W₂(μ,μ') term of the printed Ass. 2.3 form is absent on the right: the Lean bound is
  stronger and implies the printed one since W₂ ≥ 0.
- Pairing conclusion: `pairing27 G C t θ θ' μ μ'` (Spec/Assumptions.lean:165) is
  ⟨δb, Gᵀδy⟩ + ⟨δσ, GZ Gᵀ δz⟩ + ⟨-δf, Gδx⟩ + ∫ ⟨δh(e), Gᵀ δu(e)⟩ dν; equated to
  -β₁(‖Gᵀδy‖² + ‖GZ Gᵀ δz‖² + ‖GU Gᵀ ν δu‖²) - β₂‖Gδx‖². This is the printed (2.7) left side and
  right side with equality, pointwise (implies the expectation form). The ∫ over the a.e.
  representatives of the L² classes is representative-independent; the integrand is integrable
  (product of two L² functions), so no junk-value issue.
- Constants explicit; no existential; no extra hypothesis. True statement (I checked the algebra:
  |G^T v| ≤ ‖G‖|v| on each channel).
- Witness `rem_nodewise_linear_hypotheses : (0:ℝ) ≤ 1` — exhibits β = 1 satisfying the only
  hypotheses (β ≥ 0); adequate.
- Paper claims it: yes (Remark 3.2).
Representation choices (harmless): (1) W₂ term dropped from the right (stronger); (2) every t ∈ ℝ
and every pair of laws in P2(H) rather than diagonal pairs at a.e. t (stronger/broader in the
direction of the claim "pointwise at every tuple and pair of laws"); (3) arbitrary G and measure ν
(the full-rank and σ-finite standing hypotheses are not needed).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices, each harmless:
1. The Lipschitz bound omits the nonnegative W₂(μ,μ') term on the right-hand side: the Lean bound is
   stronger than the Ass. 2.3 form and implies it (law-free map).
2. The bound and the pairing identity are stated at every time t ∈ ℝ, every θ,θ' ∈ H and every pair
   of laws in P2(H), not only along diagonal inputs at a.e. t — exactly the "pointwise at every tuple
   and pair of laws" of the clause, and stronger than needed.
3. G is any m×n matrix and ν any measure (full rank and σ-finiteness are standing assumptions that
   the claim does not use); β₁, β₂ ≥ 0 are kept as hypotheses as in the standing setting.
‖G‖ is the operator norm ‖GX G‖, as printed.
Disagreements with the author's review (shown 2026-10-19T03:52:00Z): No substantive disagreement. One precision: the author calls the Lipschitz conjunct "the interior
bound of Assumption 2.3 with the printed constant"; the proposition's right-hand side omits the
W₂(μ, μ') term, so it is the (stronger) law-free Lipschitz bound, which implies the Assumption 2.3
form because W₂ ≥ 0. I record this, and the every-t / every-pair-of-laws / arbitrary-G-and-ν
generality, as representation choices (hence my "faithful with representation choices" rather
than "faithful"); none changes the meaning.
