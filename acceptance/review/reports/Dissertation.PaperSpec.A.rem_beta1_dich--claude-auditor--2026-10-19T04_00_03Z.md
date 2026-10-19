### B:sec2:rsz-reduction: Dissertation.PaperSpec.A.rem_beta1_dich
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1312ac03d25ff8ea1 (pl-fp-v1:194396b1368cfda6448c8c3fd807f354f8a6daec03b9c6ac4edd605948aa96bc)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:03Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:19Z):
Reading for def:Dissertation.PaperSpec.A.rem_beta1_dich (claim B:sec2:rsz-reduction).

Paper notion: Remark 2.10 of the companion well-posedness paper, as paper B cites it: "On the
β1 > 0 branch, h must be U-dissipative. Models with additive jump coefficients h = h(t,x,e)
therefore use the G-injective branch m >= n, α, β2 > 0 [A, Remark 2.10]". As a Lean definition
(a Prop-valued statement form of that remark, parameterised by the model data
(coefficients b, σ, h, f, g, G, ν, constants α, β1, β2)), it must say:
 (i) the β1-dichotomy: under the interior monotonicity with β1 > 0, h is U-dissipative
     (inputs differing only in U give E∫⟨δh, G*δU⟩ dν <= -β1 E||G*δU||^2);
 (ii) for additive h (no dependence on y, z, u, law) and ν ≠ 0, monotonicity forces β1 = 0 and
     then the admissibility conditions give m >= n and α, β2 > 0.
(The name "beta1_dich" suggests the dichotomy β1 > 0 [U-dissipative h] versus β1 = 0 [additive
h allowed, G-injective branch].) Edge cases: ν ≠ 0 is needed for (ii); the monotonicity used
must be paper B's Ass 2.5 (jump-extended, over diagonal inputs, expectation form), the
"additive" notion must allow t, x, e dependence only; G full rank.
Comparison (verdict recorded 2026-10-19T03:54:47Z):
Comparison for def:Dissertation.PaperSpec.A.rem_beta1_dich (PaperSpec/A/Sec2Remarks.lean:49-76).

Lean (Prop-valued statement of the companion paper's Remark 2.10, the β₁ dichotomy): over the
enlarged usual-augmentation filtration of a Lévy driver with 𝒢₀ independent, n, m ≥ 1, T > 0, ν ≠ 0
(σ-finite, countably generated), G of full rank, any α, β₁, β₂ and coefficients C satisfying
Assumption25 (terminal and interior (2.7) monotonicity with integrable pairings, admissible
constants):
 (i) for a.e. t, all diagonal inputs (Θ, Law Θ), (Θ', Law Θ') ∈ 𝒟_t with δX = δY = δZ = 0:
     E ∫⟨δh(e), Gᵀ δU(e)⟩ ν(de) ≤ −β₁ E‖Gᵀ δU‖²_{L²(ν)} (GX Gᵀ = Gᵀ on ℝ^m, GU Gᵀ ν = Gᵀ mark-by-mark
     on L²(ν));
 (ii) if h depends only on (t, x) — independent of y, z, u and of the law — then β₁ = 0, n ≤ m, α > 0,
     β₂ > 0;
 (iii) if m < n then β₁ > 0 and h is not of that form.
Against my reading: (i) is U-dissipativity on the β₁ > 0 branch (stated for all β₁ ≥ 0, a direct
specialisation of (2.7)); (ii) is the additive-h consequence with the needed ν ≠ 0; (iii) the
contrapositive under the rank condition — the dichotomy the name refers to. The monotonicity used is
paper B's Ass 2.5 (jump-extended, expectation form over diagonal inputs) with its side conditions;
"additive" allows only (t, x) (and e through the L²(ν) value); G full rank. Edge cases: the
integrability of the pairings is an explicit field of Assumption25 (implicit in the paper's
expectations); U(e) is evaluated through a representative of the Lp class, inside a ν-integral, so
the choice does not matter.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:24Z): none
