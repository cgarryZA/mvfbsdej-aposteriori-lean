### B:sec2:rsz-reduction: Dissertation.PaperSpec.B.sec2_additive_branch
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1581c31ede68987d9 (pl-fp-v1:763d0b2f5239976ee91fde145058b93760de79f16504da581abf68b484de0b1f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:03Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:19Z):
Reading for spec:Dissertation.PaperSpec.B.sec2_additive_branch (¶ after Ass 2.5: on the β1 > 0
branch h is U-dissipative, and models with additive jump coefficients h(t,x,e) (ν nonzero) use
the G-injective branch m >= n, α, β2 > 0, as Remark 2.10 of the well-posedness paper states).
Source body.tex:303-308.

Setting: standing basis, Ass 2.4 (G full rank) and Ass 2.5 (interior/terminal G-monotonicity
with constants α, β1, β2 >= 0, α + β1 > 0, β1 + β2 > 0, β1 > 0 if m < n, α, β2 > 0 if m > n),
ν σ-finite.
Conclusions:
 (a) If Ass 2.5 holds with β1 > 0 then h is U-dissipative: for inputs that differ only in the
     U-component (δX = δY = δZ = 0, laws of the inputs themselves),
     E ∫_E ⟨δh(e), G*δU(e)⟩ ν(de) <= -β1 E||G*δU||^2_{L^2(ν)} (< 0 when G*δU ≠ 0) — the
     interior inequality specialised; "must be U-dissipative" = this specialisation.
 (b) If h is additive, h(t, θ, e, μ) = h̃(t, x, e) (independent of y, z, u and of the law), ν ≠ 0
     (so that L^2(ν) is nontrivial), G ≠ 0 / full rank with m, n >= 1, and Ass 2.5 holds with
     admissible constants (α, β1, β2), then β1 = 0, hence (by the side conditions) m >= n,
     α > 0 and β2 > 0 (the G-injective branch).
Quantifiers: for every model (coefficients) and constants satisfying the hypotheses. The
statement may be phrased via the companion paper's Remark 2.10 (PaperSpec.A.rem_beta1_dich) if
that definition says exactly (a)-(b). Narrowing to state-law models or to finite ν would be
narrower; dropping ν ≠ 0 would make (b) false (with ν = 0 any β1 works).
Comparison (verdict recorded 2026-10-19T03:54:23Z):
Comparison for spec:Dissertation.PaperSpec.B.sec2_additive_branch (PaperSpec/B/Sec2StateLaw.lean:68-71).

Lean: sec2_additive_branch := PaperSpec.A.rem_beta1_dich (PaperSpec/A/Sec2Remarks.lean:46-80):
∀ standing data (Ω, 𝒢₀ ⫫ driver, enlarged filtration enlJoint, σ-finite countably generated ν, n, m ≥ 1,
T > 0, ν ≠ 0, G of full rank, α β₁ β₂, coefficients C) with Assumption25 (terminal + interior (2.7) +
admissible Constants: α, β₁, β₂ ≥ 0, α+β₁ > 0, β₁+β₂ > 0, m<n → β₁>0, n<m → α,β₂>0):
 (1) for a.e. t and all diagonal inputs p, p' ∈ 𝒟_t with δX = δY = δZ = 0:
     E ∫⟨δh(e), Gᵀ δU(e)⟩ ν(de) ≤ −β₁ E‖Gᵀ δU‖²_{L²(ν)};
 (2) if h(t, θ, μ) depends only on (t, x) (θ.1 = θ'.1 ⇒ equal, for all laws), then β₁ = 0 ∧ n ≤ m ∧
     α > 0 ∧ β₂ > 0;
 (3) if m < n then β₁ > 0 and h is not of that form.
Against my reading:
- (a) U-dissipativity on the β₁ > 0 branch: (1), stated for every β₁ ≥ 0 (for β₁ > 0 it is strict
  dissipativity); inputs are law-consistent diagonal inputs differing only in U, Gᵀ acting on δU(e)
  and on the L²(ν) element. ✔
- (b) additive h(t, x, e) (no y, z, u or law dependence), ν ≠ 0 ⇒ G-injective branch m ≥ n with
  α, β₂ > 0 (and β₁ = 0): (2). ✔ The ν ≠ 0 hypothesis is present (needed). ✔
- (3) is a consequence of (2) and Constants.rank_lt, part of the cited Remark 2.10; not an extra claim.
- Setting: the paper's enlarged basis, Ass 2.4 (full rank) and Ass 2.5 (with the side conditions), as
  the paragraph presupposes. Assumption25 also asks the pairings to be integrable — implicit in the
  paper's "E[…] ≤ …".
- Witness Acceptance.A.rem_affine_hypotheses: Assumption 2.5 etc. hold for the affine example
  (β₁ = β₂ = α = 1, G = 1, ν = δ₀ ≠ 0) — the hypotheses are satisfiable at an intended model.
The paragraph after Ass 2.5 states exactly this at the revision. Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:23Z): none
