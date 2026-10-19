### B:lem:law: Dissertation.PaperSpec.B.lem_law
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1d352ea3823cc7998 (pl-fp-v1:6c07f83883d01d957de80126528e1eac2eae2d3f0d4d95ed840ce7aff3e49e1f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:17Z):
Reading for spec:Dissertation.PaperSpec.B.lem_law (Lemma 2.6, both tuple and terminal bounds).
Source body.tex:310-321, with Def 2.1 (diagonal input), §2.3 (H, P_2(H)), Ass 2.3 (W_2).

Setting: standing basis (Ω, F, (F_t), P); H := R^n × R^m × R^{m×d} × L^2(ν; R^m), a Hilbert
product space with |θ|^2 = |x|^2 + |y|^2 + |z|_F^2 + ||u||^2_{L^2(ν)} (ℓ^2 product norm,
Frobenius on matrices); ν σ-finite, countably generated (L^2(ν) separable). W_2 the
2-Wasserstein distance on P_2(H) (cost |θ - θ'|_H^2) and on P_2(R^n).
Hypotheses: t ∈ [0,T]; (Θ, μ), (Θ', μ') ∈ D_t, i.e. Θ, Θ' ∈ L^2(Ω, F_t; H) and μ = Law(Θ),
μ' = Law(Θ'). Terminal part: X_T, X'_T ∈ L^2(Ω, F_T; R^n), ρ = Law X_T, ρ' = Law X'_T.
Conclusions (both):
  (1) W_2(μ, μ')^2 <= E[|δX|^2 + |δY|^2 + |δZ|_F^2 + ||δU||^2_{L^2(ν)}],  δ = Θ - Θ';
  (2) W_2(ρ, ρ')^2 <= E|X_T - X'_T|^2.
Quantifiers: for all t, all pairs (no constants). The F_t-measurability is not used; a
statement for arbitrary square-integrable random variables on any probability space is broader
and gives the printed claim by instantiation. Edge cases a faithful Lean must get right: the
W_2 must be the Wasserstein distance for the Hilbert (ℓ^2-sum) norm on H — a W_2 built from
Lean's default sup norm on a product type is a different (smaller) distance and would make (1)
weaker than printed; Frobenius norm on Z; L^2(ν) norm on U (an Lp element or equivalent); laws
as pushforward probability measures; W_2 as a real (or extended) value with W_2 = inf over
couplings of (E cost)^{1/2}; both conclusions present; RHS as a genuine expectation of an
integrable quantity (square-integrability assumed).
Comparison (verdict recorded 2026-10-19T03:45:04Z):
Comparison for spec:Dissertation.PaperSpec.B.lem_law (PaperSpec/B/Sec2.lean:34-36).

Lean: lem_law := PaperSpec.A.eq_coupling ∧ PaperSpec.A.eq_couplingT (PaperSpec/A/Sec2.lean:58-71):
 eq_coupling: ∀ Ω P (probability) E ν [σ-finite, E countably generated] n m d (Θ Θ' : Ω → TupleH ν n m d),
   MemLp Θ 2 P → MemLp Θ' 2 P →
   w2H (lawP2 P Θ) (lawP2 P Θ')² ≤ ∫ (‖δX‖² + ‖δY‖² + ‖δZ‖² + ‖δU‖²) dP;
 eq_couplingT: ∀ Ω P n (X X' : Ω → EuclideanSpace ℝ (Fin n)), MemLp X 2 P → MemLp X' 2 P →
   w2P (lawP2 P X) (lawP2 P X')² ≤ ∫ ‖X − X'‖² dP.
Item by item:
- W₂ on P₂(H): w2H = w2 of the images under toL2 : Tuple → WithLp 2 (… WithLp 2 …), i.e. the
  Wasserstein distance for the Hilbert norm (|x|²+|y|²+|z|²_F+‖u‖²)^{1/2} — not the max norm the
  product type carries (the danger my reading flagged is avoided). w2 = sqrt(inf over couplings
  (measures with the given marginals) of ∫‖p.1 − p.2‖²). ✔
- Channels: δX, δY in EuclideanSpace (Euclidean), δZ in EuclideanSpace (Fin m × Fin d) (Frobenius),
  δU in Lp (EuclideanSpace (Fin m)) 2 ν (the L²(ν) norm). ✔ RHS = E[|δX|²+|δY|²+|δZ|²_F+‖δU‖²]. ✔
- Laws: lawP2 P Θ = P.map Θ for MemLp Θ (genuine image laws). ✔
- Terminal: Euclidean W₂ on P₂(R^n) and E|X_T − X'_T|². ✔ Both conclusions present. ✔
- Hypotheses: only square integrability; the F_t-measurability of D_t is dropped and the statement
  is for every probability space, mark space and dimensions — broader than the printed lemma
  (which is on the standing basis at a time t); the printed claim is the instance Ω = standing
  basis, Θ, Θ' ∈ L²(Ω, F_t; H) (their laws being the μ, μ' of the diagonal pairs), and X_T, X'_T ∈
  L²(Ω, F_T; R^n). The extra generality is harmless (the lemma's proof uses no measurability).
- Hypotheses are satisfiable (e.g. Θ = Θ' = 0), so no vacuity; no witness is needed for a
  universally quantified statement of this kind.
Verdict: broader (instantiation as above).
Witness: —
Verdict: broader — Broader than printed: the Lean drops the F_t- (resp. F_T-) measurability of the diagonal inputs and
quantifies over every probability space, σ-finite countably generated mark space and all n, m, d.
Instantiation giving Lemma 2.6: take Ω, P the standing basis, ν the model's Lévy measure, and
Θ, Θ' ∈ L²(Ω, F_t; H) — then (Θ, lawP2 P Θ), (Θ', lawP2 P Θ') are the diagonal pairs (μ = Law Θ),
and eq_coupling is the tuple bound with the Hilbert-norm W₂; take X_T, X'_T ∈ L²(Ω, F_T; R^n) in
eq_couplingT for the terminal bound with ρ = Law X_T, ρ' = Law X'_T.
Disagreements with the author's review (shown 2026-10-19T03:58:21Z): Minor (label only): the author calls the proposition faithful; I record it as broader, since
eq_coupling/eq_couplingT drop the F_t- (resp. F_T-) measurability of the diagonal inputs and
quantify over every probability space, mark space and dimension; the printed Lemma 2.6 is the
instance on the standing basis with Θ, Θ' ∈ L²(Ω, F_t; H). On substance we agree: the W₂ is the
Hilbert-norm one (w2H via toL2), and both bounds are present.
