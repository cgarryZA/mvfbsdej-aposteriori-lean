### B:app:wp, B:lem:contstep: Dissertation.CoupledFBSDEJ.HBwdPert.instSub
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ddbfb6e580d730bf3fcb81ea4d3bef96 (pl-fp-v1:2b5c3b7a0a5724131fb87b00447265b59d9e8388db720109d847c4c39ed9b31f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:46:52Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:33:35Z):
READING (locked before Lean) -- def:Dissertation.CoupledFBSDEJ.HBwdPert.instSub
Paper notion: the difference s^1 - s^2 of two sources (Lemma A.2 proof: "the perturbation
data are s^1 - s^2"), restricted to the backward half: componentwise, pointwise in omega:
  (p - q).phi_i(omega) = p.phi_i(omega) - q.phi_i(omega),
  (p - q).zeta(omega)  = p.zeta(omega)  - q.zeta(omega).
A faithful Sub instance: exactly this componentwise subtraction (no swapped order, no
rescaling).
Comparison (verdict recorded 2026-10-19T03:45:40Z):
COMPARISON -- def:Dissertation.CoupledFBSDEJ.HBwdPert.instSub (HGridVectorSources.lean:115)
Lean: (P - Q).φ i = P.φ i - Q.φ i, (P - Q).ζ = P.ζ - Q.ζ (pointwise in ω), the proof fields from
MemLp.sub / StronglyMeasurable.sub. Exactly the componentwise pointwise difference of the reading,
in the right order (P minus Q), no rescaling. Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:45:50Z): none
