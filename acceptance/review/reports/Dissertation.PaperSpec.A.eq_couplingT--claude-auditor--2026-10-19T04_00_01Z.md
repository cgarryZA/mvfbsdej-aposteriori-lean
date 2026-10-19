### B:lem:law: Dissertation.PaperSpec.A.eq_couplingT
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1b0b3c75b14edd5d3 (pl-fp-v1:1a693cb2c3538754b4113a944316473dbc55b8b812343163a2d2c5be76e92385)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:18Z):
Reading for def:Dissertation.PaperSpec.A.eq_couplingT (claim B:lem:law).

Paper notion: the companion paper's terminal coupling display (eq:couplingT), restated by
paper B as the second bound of Lemma 2.6 ("likewise W_2(ρ, ρ')^2 <= E|δX_T|^2 for the induced
terminal laws"): for X_T, X'_T ∈ L^2(Ω, F_T; R^n) with ρ = Law X_T, ρ' = Law X'_T,
   W_2(ρ, ρ')^2 <= E|X_T - X'_T|^2,
W_2 on P_2(R^n) with the Euclidean norm. As a Lean definition (Prop-valued statement form) it
must express exactly this inequality for the two terminal random variables, with Euclidean
norm on R^n (EuclideanSpace, not Lean's sup norm on Fin n → R), laws as pushforwards, RHS the
expected squared Euclidean distance.
Comparison (verdict recorded 2026-10-19T03:45:25Z):
Comparison for def:Dissertation.PaperSpec.A.eq_couplingT (PaperSpec/A/Sec2.lean:65-71).

Lean: ∀ Ω P (probability) n (X X' : Ω → EuclideanSpace ℝ (Fin n)), MemLp X 2 P → MemLp X' 2 P →
  w2P (lawP2 P X) (lawP2 P X')² ≤ ∫ ‖X ω − X' ω‖² dP.
Against my reading: the terminal coupling bound W₂(ρ, ρ')² ≤ E|X_T − X'_T|² with ρ, ρ' the image laws
(lawP2 = P.map for MemLp), W₂ = w2P, the Wasserstein distance for the norm of EuclideanSpace ℝ (Fin n)
(the Euclidean norm, not the sup norm of Fin n → ℝ), RHS the expected squared Euclidean distance.
Universally quantified; the paper's F_T-measurable instance is a specialisation. Exactly the reading.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:21Z): none
