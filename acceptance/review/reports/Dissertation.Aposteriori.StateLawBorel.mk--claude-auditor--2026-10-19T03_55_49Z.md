### B:subsec:fulllaw: Dissertation.Aposteriori.StateLawBorel.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash f53408fb78eb6bed0000000000000000 (pl-fp-v1:5519f7e7ea103d66027e3df4427932089fbde557c03a341d2e45303b4451113d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:55:49Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:40Z):
Reading of def:Dissertation.Aposteriori.StateLawBorel.mk
This is the constructor of the structure StateLawBorel (unit 16). Paper notion: same as unit 16:
the joint Borel measurability of the state-law coefficients. A faithful constructor takes exactly
the measurability fields of unit 16 (one per coefficient, b, sigma, h, f, g, possibly h with mark)
and nothing else; its meaning is that of the structure. (Reviewed together with unit 16.)
Comparison (verdict recorded 2026-10-19T03:45:11Z):
Comparison: def:Dissertation.Aposteriori.StateLawBorel.mk (constructor, StateLawTransfer.lean:82-86)

The constructor takes exactly the five measurability fields of StateLawBorel (b̃, σ̃, h̃, f̃ on
[0,T] × H × P2W(ℝⁿ), g on ℝⁿ × P2W(ℝⁿ), each w.r.t. the Borel σ-algebras of the product
topologies) and nothing else; its meaning is that of the structure, reviewed as faithful.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:55:43Z): none
