### B:ssec:sine: Dissertation.Aposteriori.brownianUnit
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 17a4c67e68e1d5078e2f0b6dedb4a50d (pl-fp-v1:08bc4171dc0000889c8afdd6a91bf487380ff89a8e60b3917319abe78db81805)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:53:54Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
# Reading: def:Dissertation.Aposteriori.brownianUnit
Paper notion: in the sine benchmark (body.tex:1323-1350) the forward equation is
X_{i+1} = X_i + sigma0 dW_i + h0 dNtilde_i with a scalar Brownian increment (d = 1), and the
characteristic factor phi = E[exp(i k (sigma0 dW_i + h0 dNtilde_i))]. "brownianUnit" must be the
device that places the scalar Brownian loading in the Lean's (possibly d-dimensional) setting: a
unit vector / unit direction of R^d (e.g. e_1, or the single basis vector when d = 1), so that the
diffusion coefficient sigma = sigma0 * (unit row) gives sigma dW = sigma0 dW^{(1)} with
E|sigma0 dW^{(1)}|^2 = sigma0^2 tau. Faithful iff it has Euclidean norm 1 (so the Brownian variance
is sigma0^2 tau, matching the characteristic exponent -sigma0^2 k^2/2) and is a fixed deterministic
direction. If d = 1, the unit is the scalar 1 (as a 1 x 1 matrix or the basis vector of
EuclideanSpace R (Fin 1)). A non-unit vector (norm != 1) would rescale sigma0 and change phi.
Comparison (verdict recorded 2026-10-19T03:51:53Z):
# Comparison: def:Dissertation.Aposteriori.brownianUnit (Def33.lean:78-80)
Lean: brownianUnit ν j := toLp 2 (EuclideanSpace.single j 1, 0) : LevyL2Integrand d ν
(ℝᵈ ⊕₂ L²(ν)), the integrand (e_j, 0).
- My reading: the device placing the scalar Brownian loading in the d-dimensional setting: a fixed
  unit direction of ℝᵈ (norm 1), so that its cell increment is ΔW^{(j)} with variance τ.
- The Lean is the deterministic integrand pair with Brownian part the unit basis vector e_j
  (Euclidean norm 1) and jump part 0; its cell map levyCellMap D s t (e_j, 0) =
  W^j_t − W^j_s + ∫∫ 0 dÑ = ΔW^{(j)}. With d = 1, j = 0 it is the scalar Brownian increment of the
  sine benchmark (used as ΔWᵢ in sineCellRem and as the (1, 0) direction in sineZbar). Matches.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:53:45Z): none
