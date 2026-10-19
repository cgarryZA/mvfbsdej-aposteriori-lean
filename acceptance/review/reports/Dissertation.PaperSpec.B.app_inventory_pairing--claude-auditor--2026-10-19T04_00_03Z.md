### B:app:inv-admiss: Dissertation.PaperSpec.B.app_inventory_pairing
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba153320cf01165ca13 (pl-fp-v1:d826069fd45b0c7f0d6ee51b8c01c71ce06aad85d91f81234c62d1c60ef400d0)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:03Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:20Z):
Reading for spec:Dissertation.PaperSpec.B.app_inventory_pairing (App D.2: exact cancellation of
both drift/adjoint cross terms and the remaining negative variance/mean decomposition, for the
scalar inventory model). Source appendices.tex:1056-1094.

Setting: scalar n = m = d = 1, G = 1; inventory coefficients b = -κx - abar m - y/R,
f = -κy - abar E[Y] + Q(x - m) + Qbar m (m = E X), constant σ0, h0; R ≠ 0 (R > 0); law-consistent
(diagonal) inputs, so δm = E δX =: x̄, δ(E Y) = E δY =: ȳ; δX, δY square-integrable real random
variables on a probability space.
Differences: δb = -κ δX - abar x̄ - δY/R, -δf = κ δY + abar ȳ - Q(δX - x̄) - Qbar x̄.
Conclusions:
 (a) κ-cancellation: E⟨-κ δX, δY⟩ + E⟨κ δY, δX⟩ = 0;
 (b) abar-cancellation: -abar x̄ ȳ + abar ȳ x̄ = 0 (adjoint structure);
 (c) the pairing identity
     E[δb δY + (-δf) δX] = -Q E|δX - x̄|^2 - (1/R) E|δY - ȳ|^2 - Qbar x̄^2 - (1/R) ȳ^2,
     i.e. negative centred-variance terms plus a negative-definite mean block (nonpositivity
     under Q, Qbar, R > 0 follows; may be stated too).
Quantifiers: all parameters κ, abar, Q, Qbar (real), R > 0 (or ≠ 0), all square-integrable
δX, δY (or all pairs of law-consistent tuples, with the differences computed from the
coefficients). The differences should be the model's coefficient differences along
law-consistent inputs (x̄ = E δX), not arbitrary scalars x̄, ȳ unrelated to δX, δY.
Comparison (verdict recorded 2026-10-19T03:58:08Z):
Comparison for spec:Dissertation.PaperSpec.B.app_inventory_pairing
(PaperSpec/B/AppDAdmissibility.lean:110-120).

Lean: ∀ probability space, ∀ x y ∈ L²(P) (x = δX, y = δY), ∀ κ ā R Q Q̄ : ℝ, with mx = E x, my = E y:
  E[(−κx − ā mx − y/R) y + (κy + ā my − Q(x − mx) − Q̄ mx) x]
    = −Q E(x − mx)² − R⁻¹ E(y − my)² − Q̄ mx² − R⁻¹ my².
Against my reading:
- Coefficient differences along law-consistent inputs: δb = −κδX − ā x̄ − δY/R and
  −δf = κδY + ā ȳ − Q(δX − x̄) − Q̄ x̄ with x̄ = E δX, ȳ = E δY — exactly the printed ones (G = 1, scalar,
  constant σ₀, h₀ so δσ = δh = 0). ✔
- (c) the pairing identity, exactly the printed right-hand side (centred variances and the mean
  block). ✔
- (a), (b) the two cancellations are not separate conjuncts, but the identity holds for all κ and ā
  with a right-hand side free of κ and ā, which is precisely the statement that both the κ cross
  terms and the ā drift/adjoint cross terms cancel exactly. ✔ Negativity for Q, Q̄, R > 0 is read off
  the right-hand side.
- Parameters: all real (R > 0 in the paper is an instance; R⁻¹ junk at R = 0 is consistent on both
  sides). Square integrability of δX, δY assumed. ✔
- Witness: N(0,1) identity is square integrable (hypotheses met). Not vacuous.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:24Z): none
