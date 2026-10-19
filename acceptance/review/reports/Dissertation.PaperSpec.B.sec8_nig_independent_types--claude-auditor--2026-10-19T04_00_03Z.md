### B:ssec:nigmark: Dissertation.PaperSpec.B.sec8_nig_independent_types
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba164e61a167d13d876 (pl-fp-v1:a6949714909a44cfc972910752e4b213b3922bcf7ee27e55e4919fc7e0aea05b)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:03Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:20Z):
Reading for spec:Dissertation.PaperSpec.B.sec8_nig_independent_types (§8.1.6: the joint cell law
across disjoint mark types is the product of the one-type laws). Source body.tex:1488-1493.

Paper: "Because the mark types are disjoint, their Lévy exponents add and their cell increments
are sampled independently. Each type's cell increment therefore has the NIG(α,0,0,δτ) law ...
the pairs (V, ξ) are independent across types."
Setting: E = {1..J} × (R\{0}), ν = Σ_j δ_j ⊗ ν_0; the cell increment vector
I = (I_1, ..., I_J), I_j = (L^2-limit of) ∫_{cell × {j} × (R\{0})} e Ñ(ds, dk, de).
Conclusion: Law(I_1, ..., I_J) = ⊗_{j=1}^J Law(I_j), each factor the one-type law
(NIG(α,0,0,δτ)); equivalently, at the level the paper argues it: the J-variate Lévy exponent of
ν with feature map (k,e) ↦ e·1_k equals the sum of the one-type exponents, so the joint
characteristic function factorises: E exp(i⟨u, I⟩) = Π_j exp(τ ∫(cos(u_j e) - 1) ν_0(de)) for all
u ∈ R^J, which identifies the joint law as the product (by uniqueness of characteristic
functions). A faithful formal statement must make a nontrivial link between the J-type
model (the measure ν on the type-mark space, or the PRM increments) and the product law — e.g.
"the infinitely divisible law with Lévy measure pushed forward from ν is the product of the
one-type laws" or the factorisation of the characteristic function; a statement that merely
asserts that a product measure has independent coordinates / product marginals (true by
construction, saying nothing about ν) would be mismatched (not the paper's claim). Quantifiers:
all u ∈ R^J, J >= 1, α, δ > 0, τ > 0.
Comparison (verdict recorded 2026-10-19T03:55:46Z):
Comparison for spec:Dissertation.PaperSpec.B.sec8_nig_independent_types
(PaperSpec/B/Sec8NIGProcess.lean:45-58).

Lean: ∀ α δ > 0, ∀ J, with ν := count(Fin J) ⊗ ν₀ (ν₀ = nigMeasure α δ): ν is σ-finite, and for every
probability space and every Poisson random measure N of intensity dt ⊗ ν, every cell (a, b] with
0 ≤ a < b: the type increments L_j := compensatedProfile N (q_j) a b, q_j(k, e) = 1_{k=j} e (the L²(P)
limit of compensated step integrals of simple profiles converging to q_j in L²(ν)), satisfy
  iIndepFun L P  ∧  ∀ j, Law(L_j) = Law(√V ξ) under IG(δ(b−a)) ⊗ N(0,1).
Against my reading:
- The link is made at the level of the PRM itself (not a tautology about product measures): the
  actual compensated integrals of the disjoint type features over a cell are mutually independent,
  and each has the one-type law, the NIG(α,0,0,δτ) variance mixture with τ = b − a. Mutual
  independence plus these marginals is exactly "the joint cell law is the product of the one-type
  laws". ✔
- The type increments are the L² limits of compensated truncated integrals, as the paper defines the
  jump integral under ∫|e| dν₀ = ∞. ✔ (compensatedProfile's junk value 0 cannot satisfy the stated
  marginal law, so the statement is about the genuine limits.)
- All α, δ > 0 (paper δ = α), all J (paper J = 4), all cells (a,b] ⊂ [0,∞). ✔
- Witness sec8_nig_process_hypotheses: such PRMs exist for ν = count ⊗ nigMeasure 1 1 (every J), so the
  universally quantified N is not vacuous.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:24Z): none
