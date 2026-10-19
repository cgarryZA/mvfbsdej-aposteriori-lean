### B:lem:law: Dissertation.PaperSpec.A.eq_coupling
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba17af7c36ae6c33114 (pl-fp-v1:c06c57a8182b802f4febab5ebac000d011c3ca6dba4ea3d8ef4bffca45217da2)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:17Z):
Reading for def:Dissertation.PaperSpec.A.eq_coupling (claim B:lem:law).

Paper notion: the companion paper's display (eq:coupling), the synchronous-realisation law
coupling that paper B restates as the first bound of Lemma 2.6: for diagonal inputs
(Θ, Law Θ), (Θ', Law Θ') with Θ, Θ' square-integrable H-valued random variables on the same
probability space,
   W_2(Law Θ, Law Θ')^2 <= E|Θ - Θ'|_H^2 = E[|δX|^2 + |δY|^2 + |δZ|_F^2 + ||δU||^2_{L^2(ν)}].
(Equivalently its ingredient: Law(Θ, Θ') is a coupling of (μ, μ') whose transport cost is
E|Θ - Θ'|_H^2.) As a Lean definition (a Prop-valued statement form, parameterised by the two
random tuples / the probability space) it must express exactly this: the W_2 of P_2(H) for the
ℓ^2-product Hilbert norm (Frobenius on matrices, L^2(ν) on U, not Lean's product sup norm), the
laws of the tuples themselves, the RHS the sum of the four channel second moments (or E of the
H-norm squared). Junk edge cases: laws as Measure.map of an a.e.-measurable map; integrability
of the RHS.
Comparison (verdict recorded 2026-10-19T03:45:17Z):
Comparison for def:Dissertation.PaperSpec.A.eq_coupling (PaperSpec/A/Sec2.lean:54-63).

Lean (Prop-valued statement form of the companion paper's (2.8)): for every probability space,
σ-finite countably generated mark space (E, ν), n, m, d and square-integrable Θ, Θ' : Ω → TupleH ν n m d,
  w2H(lawP2 P Θ, lawP2 P Θ')² ≤ E[‖δX‖² + ‖δY‖² + ‖δZ‖² + ‖δU‖²].
Against my reading: synchronous-coupling bound for the tuple law; W₂ is w2H, the Wasserstein
distance of the images under toL2, i.e. for the Hilbert ℓ²-product norm of H (HilbertW2.lean:141-145)
— not the max norm of the product type; Frobenius norm on the Z channel (EuclideanSpace (Fin m × Fin d));
L²(ν) norm on U (Lp element); laws are genuine image measures for MemLp tuples (lawP2_law);
RHS the sum of the four channel second moments, integrable under MemLp. Exactly the reading;
universally quantified over the probability space (the paper's diagonal-input version is an instance).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:21Z): none
