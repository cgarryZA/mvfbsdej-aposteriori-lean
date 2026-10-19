### B:lem:regvanish: Dissertation.PaperSpec.B.def_reg_projection
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba12828f5d4aab2c690 (pl-fp-v1:354af8094ab759c64fbc024a3b497bb5ca720582dc1da4ac38a642536cf66d61)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:57:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
Reading of spec:Dissertation.PaperSpec.B.def_reg_projection
Clause: "Definition 6.2: the conditional cell average is the unique adapted L2 minimiser".
Paper (body.tex 840-850): Z-check_i := tau^{-1} E_i[∫_{t_i}^{t_{i+1}} Z_s ds], U-check_i likewise;
"The latter two are the L2-optimal F_{t_i}-measurable approximations of Z and U on [t_i,t_{i+1}]."

A faithful formal statement must contain:
- Setting: a filtered probability space; a cell [t_i, t_{i+1}] with tau = t_{i+1} - t_i > 0;
  a process Z (jointly measurable in (s, omega), square-integrable on the cell:
  E ∫_{t_i}^{t_{i+1}} |Z_s|^2 ds < ∞), with values in R^{m x d} (Frobenius) or in L2(nu;R^m) (for U)
  — a general real Hilbert space covers both. (Predictability not needed for the projection fact.)
- Zc := tau^{-1} E[∫_{t_i}^{t_{i+1}} Z_s ds | F_{t_i}] (Bochner conditional expectation).
- Conclusion (minimiser): for every F_{t_i}-measurable square-integrable zeta,
  E ∫_{t_i}^{t_{i+1}} |Z_s - Zc|^2 ds <= E ∫_{t_i}^{t_{i+1}} |Z_s - zeta|^2 ds;
  (uniqueness): equality holds (or zeta is also a minimiser) only if zeta = Zc a.s.
  Equivalently the Pythagorean identity
  E∫|Z_s - zeta|^2 ds = E∫|Z_s - Zc|^2 ds + tau E|Zc - zeta|^2.
- "Adapted" = measurable w.r.t. F_{t_i} (the candidate class is F_{t_i}-measurable L2 variables).
  The clause names both "minimiser" and "unique"; dropping uniqueness would be narrower.
- Covering only real-valued Z (not matrix/L2(nu)-valued) would be narrower unless componentwise
  reduction is evident; covering a general Hilbert space is the right generality.
Comparison (verdict recorded 2026-10-19T03:47:47Z):
Comparison: spec:Dissertation.PaperSpec.B.def_reg_projection (PaperSpec/B/Sec6Projection.lean:29-43)

Lean: for every probability space, filtration ℱ, real Hilbert space H (complete), process
V : Ω → ℝ → H jointly strongly measurable with E ∫_a^b ‖V_t‖² dt < ∞, and a < b:
cellAvg ℱ P V a b = (b − a)⁻¹ E[∫_{[a,b]} V_s ds | ℱ_a] is ℱ_a-strongly measurable and in L², and for
every ℱ_a-(a.e.-strongly-)measurable A ∈ L²(Ω; H), with err(Z) = E ∫_a^b ‖Z − V_t‖² dt (in ℝ≥0∞):
(i) err A = (b − a) E‖A − cellAvg‖² + err(cellAvg) (Pythagoras); (ii) err(cellAvg) ≤ err A
(minimiser); (iii) err A = err(cellAvg) ↔ A = cellAvg a.s. (uniqueness).
Against my reading:
- Setting: a cell of positive length (a < b = t_i < t_{i+1}, τ = b − a) ✓; Z (or U) jointly
  measurable and square-integrable on the cell, no predictability needed ✓; a general real Hilbert
  space covers both ℝ^{m×d} with Frobenius and L²(ν; ℝᵐ) ✓.
- The cell average = τ⁻¹ E_i[∫_{t_i}^{t_{i+1}} Z_s ds] (closed vs half-open cell: Lebesgue-null
  difference) ✓.
- Minimiser over the F_{t_i}-measurable L² candidates, with uniqueness a.s., plus the Pythagorean
  identity ✓. err values in ℝ≥0∞, but err(A) < ∞ for L² A under the energy hypothesis, so the
  identity and the iff are meaningful.
- Witness: a zero process on a one-point space meets the hypotheses; adequate (the statement is
  universal over all processes, including the paper's Z and U).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:56:56Z): none
