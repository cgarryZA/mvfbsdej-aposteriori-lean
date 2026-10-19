### B:rem:cont-rate, B:rem:zfeedback, B:abstract, B:discussion: Dissertation.PaperSpec.B.rem_cont_rate
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1a1d5920c7b21059b (pl-fp-v1:2610ff42a7fff0ebe312edeeeeb9ab071445c46cf32b2aad8c996fd30372ee1f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:01:39Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:37Z):
# Reading: rem_cont_rate (Remark 6.8, body.tex:945; also Remark 6.9, abstract, §10)

Printed claim. If in addition (to Thm 6.7's hypotheses) omega(tau) = O(tau^{1/2}) and
Reg(tau) = O(tau) as tau decreases to 0, then (6.4) becomes
  (c E_pi - C tau)_+ <= D_c <= C (E_pi + tau),
with c from Thm 6.7 and a possibly larger C. (Holder-1/2 coefficients give the first condition.)
Clause: first-order remainder when the two moduli have the printed rates.

A faithful formal statement:
* Thm 6.7's setting and hypotheses (standing basis, sigma-finite nu, Ass 2.2-2.5, 6.4) with the
  continuous solution Theta;
* additional hypotheses: omega(tau) = O(tau^{1/2}) as tau -> 0+ (exists K, tau_1 > 0 with
  omega(tau) <= K tau^{1/2} for 0 < tau < tau_1 -- or along the grid taus T/N), and
  Reg(tau) = O(tau) along the grids (exists K', N_1 with Reg(T/N) <= K' T/N for N >= N_1);
  big-O as tau -> 0 only (not for all tau).
* conclusion: exists c > 0, C < infinity, tau_0 > 0 such that for every N with 0 < T/N < tau_0
  and every candidate apTheta in S_pi:
  (c E_pi - C tau)_+ <= D_c <= C (E_pi + tau).
  "with c from Theorem 6.7": the same c; since Thm 6.7's c is existential, "exists c" is the
  faithful content (a version stating "for every (c, C, tau_0) valid for Thm 6.7 there is C'"
  is also faithful/broader).
* Hypothesis order: the O-constants are hypotheses given before; c, C, tau_0 are chosen after
  the model and the rate hypotheses, before N and the candidate.
* Narrower if: the rates are assumed for all tau (not just tau -> 0), or extra hypotheses.
* Non-vacuity: the rate hypotheses must be satisfiable together with the rest (e.g. the linear
  benchmark: omega = 0, Reg = O(tau) by Prop 8.2).
Comparison (verdict recorded 2026-10-19T03:58:27Z):
# Comparison: rem_cont_rate (Dissertation/PaperSpec/B/Sec6.lean:108-157)

Lean: ∃ τ₀, c, K (functions as in thm_cont) and ∃ Kr (a function of the same data, the moment
constant and the two rate constants), chosen first; for every model and solution as in Thm 6.7:
(A) the two-sided estimate of Thm 6.7 with τ₀, c, K (τ₀ > 0, 0 < c ≤ K < ⊤, for T/N < τ₀ and every
candidate), and (B) for all Kω, KR ≥ 0, if eventually in N, ω(T/N) ≤ Kω (T/N)^{1/2} and
Reg(T/N) ≤ KR · T/N, then c ≤ Kr' < ⊤ and, eventually in N, for every candidate Θ ∈ 𝒮_π,
(c E_π − Kr' τ)_+ ≤ D_c ≤ Kr' (E_π + τ), τ = T/N.

Against my reading:
* setting and hypotheses: those of Thm 6.7 (Ass 2.2-2.5, 6.4, standing basis, σ-finite ν,
  solution in 𝒮) ✓;
* additional hypotheses: ω(τ) = O(τ^{1/2}) and Reg(τ) = O(τ) as τ ↓ 0, stated along the grids
  τ = T/N, N → ∞ (∀ᶠ N in atTop) ✓. For Reg this is the only meaning (Reg is defined on grids).
  For ω, the grid form is equivalent to the printed one: ω is nondecreasing in τ, so for
  τ ∈ [T/(N+1), T/N], ω(τ) ≤ ω(T/N) ≤ Kω (T/N)^{1/2} ≤ √2 Kω τ^{1/2}. Big-O only as τ → 0, not
  for all τ ✓;
* conclusion: (6.5) with remainder τ ✓; "with c from Theorem 6.7": the SAME c as in conjunct (A),
  i.e. the statement literally ties c to Thm 6.7's constant (stronger than a bare ∃ c) ✓; "a
  possibly larger C": Kr' ≥ c, may depend on the rate constants ✓;
* "for τ small": eventually in N (∃ N₀, ∀ N ≥ N₀ ⇔ ∃ τ₀', ∀ τ = T/N < τ₀'), with the threshold
  chosen before the candidate ✓; the threshold may depend on where the O-bounds start, as it must;
* candidates: all of 𝒮_π; E_π, D_c as in thm_cont (junk branches unreachable under the
  hypotheses) ✓.
Non-vacuity: the outer hypotheses are witnessed by sec6_hypotheses (base benchmark); the rate
hypotheses of (B) hold at that instance (ω ≡ 0 for the time-independent benchmark,
coeffTimeRegular_bench; Reg = O(τ) by Prop 8.2, `prop_benchreg_moduli`, which has a proof in the
acceptance layer), so (B) is not vacuous.
Claimed at this revision: Remark 6.8 (and its uses in Remark 6.9, abstract, §10) ✓.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the rate hypotheses and the conclusion are stated along the uniform
grids τ = T/N with N → ∞ (∀ᶠ N in atTop); for Reg this is its only meaning, and for ω the grid
form is equivalent to ω(τ) = O(τ^{1/2}) as τ ↓ 0 because ω is nondecreasing (factor √2);
"for all sufficiently small τ" is "eventually in N", with the threshold before the candidate;
(2) constants as existential functions (τ₀, c, K of the structural data and the moment constant,
Kr additionally of the rate constants), quantified before everything; c is literally the c of the
restated Thm 6.7 conjunct, matching "with c from Theorem 6.7"; (3) ℝ≥0∞ truncated subtraction for
the positive part, coordinatewise candidates. Harmless.
Disagreements with the author's review (shown 2026-10-19T04:01:26Z): No disagreement with the verdict. Two small omissions in the review:
1. It reads "ω(τ) = O(τ^{1/2}) as τ ↓ 0" as a bound along the grids τ = T/N without saying why
   nothing is lost: ω is nondecreasing in τ, so the grid bound gives ω(τ) ≤ √2 K_ω τ^{1/2} for all
   small τ, i.e. the two forms are equivalent (Reg is only defined on grids).
2. The witness sec6_hypotheses covers the outer hypotheses (those of Thm 6.7) only; the rate
   hypotheses of the implication are not witnessed in the review. They do hold at the same
   instance (ω ≡ 0 for the time-independent benchmark; Reg = O(τ) by prop_benchreg_moduli, which
   has a proof), so the implication is not vacuous, but the review should say so.
