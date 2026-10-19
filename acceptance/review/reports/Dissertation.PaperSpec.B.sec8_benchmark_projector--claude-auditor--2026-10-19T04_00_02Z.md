### B:subsec:benchmark-protocol: Dissertation.PaperSpec.B.sec8_benchmark_projector
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1d332c7c401689026 (pl-fp-v1:b319b671b80c46a067f1e181a27239c387b1886df56fe8d58f7e5ed2fb3f4b61)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:18Z):
Reading for spec:Dissertation.PaperSpec.B.sec8_benchmark_projector (§8.1.1: the G+G projector
has norm at most one and every mean coupling factors through G). Source body.tex:1172-1185 and
App D.4 ("with ||G+G|| <= 1").

Setting: G ∈ R^{m×n} (full rank in the paper; all G broader, fine); G+ the Moore–Penrose
pseudoinverse; benchmark coefficients' mean-field terms: abar G+G E X (drift), cbar G E X
(generator), Gbar G E X (terminal datum), scalars abar, cbar, Gbar.
Conclusions:
 (a) ||G+ G|| <= 1 in the operator norm induced by the Euclidean norm on R^n
     (|G+G x| <= |x| for all x). The Frobenius norm would be false (= √rank), and an entrywise
     sup norm is a different, weaker statement.
 (b) every mean coupling factors through G: each of x ↦ abar G+G x, x ↦ cbar G x,
     x ↦ Gbar G x depends on x only through G x — e.g. there are maps φ with abar G+G x =
     φ_b(G x), cbar G x = φ_f(G x), Gbar G x = φ_g(G x) for all x ∈ R^n (G+G x = G+(G x)); or
     equivalently: G x = G x' implies all three mean terms coincide.
Quantifiers: all G (or full-rank G), all scalars, all x.
Comparison (verdict recorded 2026-10-19T03:49:04Z):
Comparison for spec:Dissertation.PaperSpec.B.sec8_benchmark_projector
(PaperSpec/B/AppDAdmissibility.lean:70-76).

Lean: ∀ n m (G : Matrix (Fin m) (Fin n) ℝ), with P := kerPerpProj G (orthogonal projection of
EuclideanSpace ℝ (Fin n) onto (ker G)^⊥, = G⁺G by sec8_benchmark_pinv):
  P ∘ P = P ∧ P* = P ∧ (∀ x, ‖P x‖ ≤ ‖x‖ ∧ G(P x) = G x) ∧ (∀ x y, G x = G y → P x = P y).
Against my reading:
- (a) ‖G⁺G‖ ≤ 1 in the operator norm induced by the Euclidean norm: ∀ x, ‖P x‖ ≤ ‖x‖ on EuclideanSpace
  (not Frobenius, not entrywise). ✔ (idempotence and self-adjointness also stated — the projector.)
- (b) mean couplings factor through G: the only nontrivial one is the drift's ā G⁺G E X; the
  conjunct G x = G y → P x = P y says G⁺G x is a function of G x, hence ā G⁺G E X is; the generator
  and terminal terms c̄ G E X, Ḡ G E X are functions of G E X by their form. G(Px) = Gx is the
  companion identity. ✔
- All G (contains the benchmark's full-rank G). No hypotheses; not vacuous.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:22Z): none
