### B:ssec:sine: LevyStochCalc.Poisson.levyCharIntegrand
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash edbdcb89d293b0e94f883db36e7cce30 (pl-fp-v1:f0db19dccad36d6bfe4df490f2b982f7372ee9ef7860335c76d92f72ac1449f6)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:55:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
# Reading: def:LevyStochCalc.Poisson.levyCharIntegrand
Paper notion (used for the sine benchmark's characteristic factor, body.tex:1342-1345): the
Levy-Khintchine integrand of a compensated Poisson integral: for u in R and a jump size h,
  e^{i u h} - 1 - i u h,
so that E exp(i u int_{(s,t]} int_E h(e) Nt(dr, de)) = exp((t - s) int_E (e^{i u h(e)} - 1 - i u h(e)) nu(de))
for deterministic h (h in L^1 cap L^2 (nu), or bounded with nu finite). A faithful
levyCharIntegrand is this complex-valued function of (u, h(e)) (possibly as a function of e for a
given h: e |-> e^{i u h(e)} - 1 - i u h(e)). Edge cases: the "-1" and "-i u h" terms must both be
present (compensated measure; without -i u h it is the uncompensated integrand, appropriate for
N, not Nt); sign of the exponent (i u h, the characteristic function convention E e^{i u X}).
Comparison (verdict recorded 2026-10-19T03:51:54Z):
# Comparison: def:LevyStochCalc.Poisson.levyCharIntegrand (ProfileCharacter.lean:53-55)
Lean: levyCharIntegrand u x = exp(i·(u x)) − 1 − i·(u x) ∈ ℂ.
- My reading: e^{iuh} − 1 − iuh, with both the −1 and the −iuh (compensated) terms, exponent sign
  +i (characteristic-function convention). Matches exactly.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:54:56Z): none
