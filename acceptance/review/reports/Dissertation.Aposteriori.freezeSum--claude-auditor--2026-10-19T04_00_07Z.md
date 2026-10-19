### B:lem:freezing-error: Dissertation.Aposteriori.freezeSum
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 8556418dace05b41d1a4942e51eda6c0 (pl-fp-v1:dfec2a97e7866f7925d26cbe1faf7358dbf50ffd1f5e3cc597a32e45afd8f5ae)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:07Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:44:28Z):
# Reading: def freezeSum (used by Lemma B.1)

Paper notion. The left side of (B.1) (B:eq:freezesum):
  sum_{i=0}^{N-1} int_{t_i}^{t_{i+1}} E[ |delta_i b(s)|^2 + |delta_i sigma(s)|_F^2
      + |delta_i f(s)|^2 + ||delta_i h(s,.)||_{L^2(nu)}^2 ] ds,
the integrated squared coefficient-freezing defects over the N cells of the uniform grid.
A faithful Lean definition: sum over i in 0..N-1 of the Lebesgue integral over [t_i, t_{i+1})
(open/closed endpoint irrelevant) of the expectation of freezeSq at (i,s). Edge cases that
matter: if the time integral or the expectation is a Bochner integral, a non-integrable
integrand gives 0 and the bound (B.1) becomes trivially true for exactly the bad cases; a
faithful definition is either ENNReal-valued (lintegral, so non-integrability gives top) or the
proposition must guarantee integrability. Values in [0, infinity]; t_i = i T/N.
Comparison (verdict recorded 2026-10-19T03:52:37Z):
# Comparison: freezeSum (Dissertation/Aposteriori/FreezingDefect.lean:196-203)

Lean: Σ_{i ∈ range N} ∫⁻_{s ∈ [t_i, t_{i+1}]} ∫⁻_ω freezeSq … i s ω dP ds, in ℝ≥0∞, t_i = i T/N.
Against my reading:
* sum over the N cells i = 0..N−1 ✓; each cell's time integral with the defect of THAT cell's
  node (index i passed to freezeSq) ✓; order ∫ ds E[·] exactly as printed ✓;
* lintegral (ℝ≥0∞): a non-integrable defect gives ⊤, not 0, so the bound (B.1) cannot become
  trivially true through junk — the option my reading required ✓;
* closed cells [t_i, t_{i+1}] vs [t_i, t_{i+1}): differ by Lebesgue-null sets ✓;
* measurability: freezeSq is measurable in ω under (2.3) JointBorel (assumed wherever freezeSum
  is bounded, e.g. Lemma B.1's proposition), so the lintegral is the true expectation and not a
  lower integral.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:00:01Z): none
