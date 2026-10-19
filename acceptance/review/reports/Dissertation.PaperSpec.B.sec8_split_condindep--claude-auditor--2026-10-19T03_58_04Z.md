### B:rem:lawplugin, B:sec:deepsolver: Dissertation.PaperSpec.B.sec8_split_condindep
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1b6c7aee9aca040e3 (pl-fp-v1:7d6dd873346f61b7ba3533bc6bd2673bb3450dc2d5049f16a81bbbcff46e971e)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:58:04Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
Reading of spec:Dissertation.PaperSpec.B.sec8_split_condindep
Clause: "conditional on the trained parameters and the frozen pilot-law input, the scoring
trajectories, and so their residual vectors, are independent".
Paper (§8.2 split-sample scoring, Remark C.3): trained parameters (random, from training), a pilot
batch A estimates the mean-field statistics -> frozen pilot-law input rho^A; a fresh scoring batch
B with independent driving noise and initial samples; each scoring trajectory is a measurable
function of (parameters, rho^A, its own noise/initial sample), propagated with the frozen
statistics, residuals likewise. Claim: conditional on (parameters, rho^A), the scoring
trajectories (hence residual vectors, being measurable functions of them and of the conditioning
variables) are (mutually) independent.

A faithful formal statement must contain:
- Setting: a probability space; conditioning variables P (parameters) and R (pilot law) — random
  elements; per-path noise xi_1, ..., xi_K (each including driving noise and initial sample),
  mutually independent and jointly independent of (P, R) ("fresh batch with independent driving
  noise and initial samples").
- Trajectories T_k = F(P, R, xi_k) and residual vectors V_k = H(P, R, xi_k) (or G(P, R, T_k)) with
  F, H measurable.
- Conclusion: (T_k)_k are conditionally independent given sigma(P, R) (Mathlib's
  ProbabilityTheory.iCondIndep / CondIndepFun), and so are (V_k)_k.
- Hypothesis must be independence of the fresh batch from (P, R); assuming the conditional
  independence itself would be circular. Requiring identical distribution of xi_k is extra but
  harmless if it is not needed (would be narrower if required).
Comparison (verdict recorded 2026-10-19T03:51:07Z):
Comparison: spec:Dissertation.PaperSpec.B.sec8_split_condindep (PaperSpec/B/Sec8Split.lean:102-119)

Lean: for every probability space, measurable θ : Ω → Θs, scoring paths S_1..S_B : Ω → Ξ mutually
independent (iIndepFun) and jointly independent of θ (IndepFun θ (S_r)_r), and measurable Φ, the
residual vectors R_r = Φ(θ, S_r) satisfy, for every finite set s of paths and measurable A_r,
P[⋂_{r∈s} {R_r ∈ A_r} | σ(θ)] = ∏_{r∈s} P[R_r ∈ A_r | σ(θ)] a.s. (conditional independence given θ).
Against my reading:
- Conditioning variables: the paper conditions on (trained parameters, frozen pilot law ρ^A). The
  Lean conditions on an arbitrary θ independent of the scoring batch. With θ := (trained
  parameters, ρ^A) (a measurable random element; the fresh batch B is independent of it by
  construction) the Lean gives exactly the printed claim. The docstring's suggested θ (all training
  and pilot randomness) would condition on a finer σ-algebra, but the statement is universal in θ,
  so the printed instance is covered. ✓
- Hypotheses: independence of the fresh paths from each other and from the conditioning variables
  (not the conditional independence itself — no circularity) ✓; measurability ✓. No identical
  distribution required ✓.
- Conclusion: conditional independence of the residual vectors in the standard product form for all
  finite subfamilies; with Φ the trajectory map it gives the trajectories' conditional independence
  ("the scoring trajectories, and so their residual vectors") ✓.
- Witness: a Gaussian product space meets the hypotheses.
Verdict: broader (any conditioning variable independent of the scoring paths; the printed claim is
θ = (trained parameters, pilot law)).
Witness: —
Verdict: broader — The statement conditions on an arbitrary measurable θ that is independent of the scoring paths,
with residual vectors Φ(θ, S_r) for any measurable Φ. The printed claim is the instance
θ = (trained parameters, frozen pilot-law input ρ^A), S_r = the r-th fresh scoring path's driving
noise and initial sample (independent of each other and of θ), Φ = the residual-vector (or
trajectory) map of the frozen solver.
Disagreements with the author's review (shown 2026-10-19T03:57:50Z): I disagree with the author's justification of the conditioning, though not with the conclusion
that the statement covers the printed claim.
- The author reads θ as "the training and pilot randomness", with the trained parameters and ϱ^A
  functions of θ, and argues "conditioning on θ is at least as fine". That does not give the
  printed claim: conditional independence given a finer σ-algebra does not in general imply
  conditional independence given a coarser one (σ(parameters, ϱ^A) ⊆ σ(θ)). With that instance the
  proposition states something other than the printed sentence.
- The correct link is the instantiation θ := (trained parameters, ϱ^A) itself: the statement is
  universal in θ, the fresh scoring batch is independent of the training and pilot randomness and
  hence of this θ, and each trajectory/residual vector is a measurable function Φ of
  (parameters, ϱ^A, the path's own noise). With this θ the conclusion is exactly "conditional on the
  trained parameters and the frozen pilot-law input, the residual vectors are independent".
- Hence I record "broader" (any conditioning variable independent of the scoring paths), with that
  instantiation as the printed claim, rather than "faithful with a representation choice".
