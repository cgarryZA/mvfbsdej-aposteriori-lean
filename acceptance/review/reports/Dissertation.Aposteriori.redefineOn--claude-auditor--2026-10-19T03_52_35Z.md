### B:rem:nodewise: Dissertation.Aposteriori.redefineOn
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash e2dbd161d99045460dd7057ddb2c1581 (pl-fp-v1:de77a29f9c78eb4641bb9946a0ec787f0e9906ea87566b9753e4826977801e37)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:35Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
# Reading: def:Dissertation.Aposteriori.redefineOn
Paper notion (Remark 3.2, body.tex:381-391): "Without Assumption 6.3, we instead fix a nodewise
representative on the exceptional Lebesgue-null time-set by setting
(b,sigma,h,f) := (-beta1 G^T y, -beta1 G^T z, -beta1 G^T u, beta2 G x) at each theta=(x,y,z,u) in H."
redefineOn S c (with data G, beta1, beta2) must be the coefficient system that
  - for t in S and all theta, mu: b = -beta1 G^T y, sigma = -beta1 G^T z, h = -beta1 G^T u
    (as an element of L^2(nu;R^n): e |-> -beta1 G^T u(e)), f = beta2 G x  (law-free, time-free);
  - for t notin S: equals c (b, sigma, h, f unchanged);
  - the terminal datum g (and xi0 if part of the record) unchanged.
Signs and factors must be exactly as printed (b and sigma and h with -beta1 G^T, f with +beta2 G).
The set S is arbitrary in the definition (the remark uses a Lebesgue-null exceptional set; nullness
is a separate hypothesis where needed). The beta1, beta2, G must be the monotonicity constants and
coupling matrix of Ass. 2.4/2.5 (as parameters). Decidability of t in S: a classical if-then-else is
fine.
Comparison (verdict recorded 2026-10-19T03:40:12Z):
# Comparison: def:Dissertation.Aposteriori.redefineOn (LinearGenerator.lean:214-224)
Lean: for t ∈ S the interior coefficients are those of linearGenerator G β₁ β₂ (b = −β₁ Gᵀ y,
σ = −β₁ Gᵀ z columnwise, h = −β₁ Gᵀ u markwise, f = β₂ G x; checked in linearGenerator and via
adjoint_GX/GZ/GU), for t ∉ S those of C; g := C.g. Classical if-then-else on t ∈ S.
- Matches my reading point by point: printed signs and factors; law- and time-free on S; C off S;
  g unchanged; Coeffs carries no ξ₀; S arbitrary (nullness is a separate conjunct where used).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:52:30Z): none
