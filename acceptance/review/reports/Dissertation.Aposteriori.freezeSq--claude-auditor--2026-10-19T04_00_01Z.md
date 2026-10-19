### B:lem:freezing-error: Dissertation.Aposteriori.freezeSq
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 147bbd9b3be0bee2d21912654dd37348 (pl-fp-v1:e46c0b5e8c3a4847ed32f61e032a8310cae7e314e2a10dd4330b7caca8491925)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:44:28Z):
# Reading: def freezeSq (used by Lemma B.1)

Paper notion. The integrand of (B.1) (B:eq:freezesum): for s in [t_i, t_{i+1}), the squared
coefficient-freezing defect
  |delta_i b(s)|^2 + |delta_i sigma(s)|_F^2 + |delta_i f(s)|^2 + ||delta_i h(s,.)||_{L^2(nu)}^2,
with delta_i psi(s) = psi(s, Theta_s, mu_s) - psi(t_i, smTheta_i, smmu_i) for psi in {b,sigma,f},
delta_i h(s,e) = h(s, Theta_s^-, e, mu_s^-) - h(t_i, smTheta_i, e, smmu_i);
Theta_s = (X_s, Y_s, Z_s, U_s), mu_s = Law(Theta_s); Theta_s^- = (X_{s-}, Y_{s-}, Z_s, U_s),
mu_s^- = Law(Theta_s^-); smTheta_i the sampled tuple, smmu_i its law.
(Either the omega-wise quantity, or its expectation E[...] at fixed (i,s); the name "Sq" suggests
the pointwise squared sum, possibly already in expectation.)
A faithful Lean definition must: use the current time s in the first evaluation and the node t_i
in the second; the actual law of the time-s tuple (resp. of the predictable tuple for h); the
sampled tuple and its law at the node; Frobenius norm for sigma; L^2(nu) norm for h; the cell
index i such that s is in cell i (or i given explicitly with s in [t_i,t_{i+1})). Replacing
Theta_s^- by Theta_s in the h-defect is harmless after ds x dP integration (X_{s-} = X_s a.e.),
but changes the integrand pointwise; Law(Theta_s^-) vs Law(Theta_s) can differ only on a
Lebesgue-null set of s (countably many fixed jump times have probability... for Poisson jumps
P(DeltaX_s != 0) = 0 for each fixed s, so mu_s^- = mu_s for every s in fact).
Comparison (verdict recorded 2026-10-19T03:52:23Z):
# Comparison: freezeSq (Dissertation/Aposteriori/FreezingDefect.lean:173-194)

Lean: the ω-wise ℝ≥0∞-valued quantity, for a cell index i and a time s,
  ‖b(s, Θ_s(ω), Law Θ_s) − b(t_i, Θ̌_i(ω), Law Θ̌_i)‖ₑ² + (same for σ) + (same for f)
  + ‖h(s, Θ⁻_s(ω), Law Θ⁻_s) − h(t_i, Θ̌_i(ω), Law Θ̌_i)‖ₑ²,
Θ_s = `tupleAt ν X Y Z U s` = (X_s, Y_s, Z_s, U_s) ∈ H, Θ⁻_s = `tupleAt` of
(leftLimProc X, leftLimProc Y, Z, U) = (X_{s−}, Y_{s−}, Z_s, U_s), Θ̌_i = `sampledTuple`,
t_i = gridPt T N i, laws via `lawP2`.

Against my reading:
* current time s in the first evaluation and the node t_i in the second ✓;
* b, σ, f at (Θ_s, μ_s) and h at the predictable tuple (Θ⁻_s, μ⁻_s) — exactly as printed ✓ (no
  replacement of Θ⁻ by Θ);
* sampled tuple and ITS law at the node ✓; full-tuple laws on H ✓;
* norms: Euclidean for b, f; EuclideanSpace on Fin n × Fin d (Frobenius) for σ; L²(ν; ℝⁿ) for h ✓;
* the ω-wise version (the expectation is taken in freezeSum) — one of the two options in my
  reading ✓; ℝ≥0∞-valued ✓.
Edge cases: (a) `lawP2` is Dirac 0 when Θ_s is not square integrable — only on a Lebesgue-null
set of s for a solution in 𝒮, invisible in freezeSum's ds-integral; (b) `uLift` gives 0 for a
fibre e ↦ U_s(ω,e) not in L²(ν) — a ds⊗dP-null set; (c) `Function.leftLim` returns a junk value
where the left limit does not exist — a P-null set (X, Y have left limits a.s.), and at s = 0
(a single time). None of these is reachable in any ds⊗dP-integrated use. The index i is free
(s is not forced into cell i); freezeSum pairs i with its cell.
Verdict: faithful with representation choices (ENNReal-valued pointwise form; junk values on
null sets).
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the ω-wise squared defect in ℝ≥0∞ (extended norms), the expectation
and time integral being taken in freezeSum; (2) junk values only on null sets — lawP2 = Dirac 0
for a non-square-integrable time-s tuple (a Lebesgue-null set of s for a solution in 𝒮),
uLift = 0 for a non-L²(ν) fibre of U (ds⊗dP-null), Function.leftLim junk where X or Y lacks a
left limit (P-null) — invisible after ds⊗dP integration, the only way the paper uses the
quantity; (3) the cell index i is a free argument, paired with its cell [t_i, t_{i+1}] in
freezeSum. Harmless.
Disagreements with the author's review (shown 2026-10-19T03:59:53Z): No disagreement on the meaning. Omission: the author's entry does not record the junk values of
the pointwise defect — lawP2 is Dirac 0 at times s where Θ_s (or Θ⁻_s) is not square integrable,
uLift is 0 on a non-L²(ν) fibre of U, Function.leftLim is arbitrary where a left limit fails —
nor that they are confined to ds⊗dP-null sets for a solution in 𝒮, hence invisible in freezeSum,
the only use. Worth one sentence in the review.
