### B:conv:nodewise, B:ssec:nonlinear-mean: Dissertation.WellPosedness.System.Coeffs.addMeanDriver
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 08036fbeb2c74604d20e9a1b126d3633 (pl-fp-v1:51d0e3208c987dd6569abb4f93b5607b2a3894c5135b71210cbbc0989ee9948b)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:54:32Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:40Z):
Reading of def:Dissertation.WellPosedness.System.Coeffs.addMeanDriver
Paper notion: the operation "add nonlinear mean dependence to the driver" used in §8.2.2: from a
coefficient set (b, sigma, h, f, g) form (b, sigma, h, f + phi(m(mu)), g), where phi is a real
function of the state mean m(mu) = mean of the X-marginal of the law (in the scalar case, or a
vector-valued function of the mean in R^n with values in R^m in general). The other four
coefficients are unchanged; the added term depends only on the law (not on t or the point theta,
though a t-dependence would be a generalisation).
A faithful Lean definition: Coeffs.addMeanDriver c phi with f' (t, theta, mu) = c.f t theta mu +
phi (mean of X-marginal of mu) (or phi applied to the law), b, sigma, h, g untouched. If the Lean
coefficient record carries extra data (measurability proofs etc.) those must be carried over.
Comparison (verdict recorded 2026-10-19T03:41:07Z):
Comparison: def:Dissertation.WellPosedness.System.Coeffs.addMeanDriver (Aposteriori/BenchmarkMean.lean:49-59)

Lean: C.addMeanDriver φ has b, σ, h, g of C and f t θ μ = C.f t θ μ + φ((tupleMean μ).1), with
φ : ℝⁿ → ℝᵐ and (tupleMean μ).1 the X-channel of the Bochner mean ∫ θ μ(dθ) of the law on H.
Against my reading: exactly "add a driver term in the state mean, everything else unchanged";
the added term depends only on the law, through m_X(μ) = E[X] on the diagonal (tupleMean_lawP2).
Coeffs carries no measurability data, so nothing else needs carrying. Junk: tupleMean is the
Bochner integral of the identity; for μ ∈ P₂(H) with L²(ν) separable (countably generated, σ-finite
marks — the paper's setting, where the repository's theorems use it) it is the genuine mean.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:54:14Z): none
