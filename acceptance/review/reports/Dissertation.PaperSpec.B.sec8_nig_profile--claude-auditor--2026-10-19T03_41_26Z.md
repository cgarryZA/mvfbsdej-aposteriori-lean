### B:ssec:nigmark: Dissertation.PaperSpec.B.sec8_nig_profile
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba159e324301ef3883a (pl-fp-v1:4a5ba36a5b8181f9335ccfa661c0b04a6fc667c11b98a9118a8efa1943cb5032)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:26Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:28:31Z):
Reading of spec:Dissertation.PaperSpec.B.sec8_nig_profile (clause: "The printed four-type
coefficient vector has norm one and zero fourth coordinate").

Paper (body.tex §8.1.6, B:ssec:nigmark, ~l.1490): J = \nigTypesVal = 4 mark types (figs/aposteriori_nigmark.tex
sets \nigTypesVal = 4). Typewise profile chi_NIG(j,e) = a_j e with
  (a_1,a_2,a_3,a_4) = (1, 0.7, 0.4, 0)/sqrt(1.65).
"The fourth type has zero driving coefficient and provides the off-profile perturbation
direction." The normalisation by sqrt(1.65) is so that sum a_j^2 = (1+0.49+0.16+0)/1.65 = 1,
i.e. with <q_j,q_k>_{L2(nu)} = delta_jk (delta = alpha normalisation, int e^2 nu0 = 1),
||chi_NIG||_{L2(nu)}^2 = sum_j a_j^2 = 1.

What a faithful statement must contain:
- The vector a in R^4 (indexed by Fin 4 or 1..4) with entries exactly
  1/sqrt(1.65), 0.7/sqrt(1.65), 0.4/sqrt(1.65), 0 (decimals as exact rationals 7/10, 2/5,
  33/20 are fine). The entries must be the printed ones; not a vector chosen to satisfy the
  conclusion.
- Conclusion 1: the Euclidean (l^2) norm is one: sum_j a_j^2 = 1 (or ||a||_2 = 1 in
  EuclideanSpace). Pitfall: the default norm on Fin 4 -> R in Mathlib is the sup norm; a
  sup-norm statement would be ||a||_inf = 1/sqrt(1.65) != 1 and is NOT the paper's notion.
  An alternative faithful form is the L2(nu) norm of the profile chi_NIG being 1 given the
  orthonormality of q_j (that would be broader/different in setting; the clause name speaks of
  the coefficient vector, so the vector statement is the direct reading).
- Conclusion 2: the fourth coordinate (a_4, index 3 in Fin 4) equals 0.
- No hypotheses (closed arithmetic fact). Both conjuncts required.
- Whether claimed by the paper: the zero fourth coefficient is stated in words; norm one is
  implicit in the printed normalisation by sqrt(1.65) (1+0.49+0.16 = 1.65). It is an
  arithmetic fact about the printed vector, legitimately a clause of the claim.
Comparison (verdict recorded 2026-10-19T03:31:47Z):
Comparison for spec:Dissertation.PaperSpec.B.sec8_nig_profile
(Dissertation/PaperSpec/B/Sec8NIG.lean:106-109).

Lean: let a : Fin 4 -> R := fun j => ![1, 0.7, 0.4, 0] j / Real.sqrt 1.65;
      (sum_j a j ^ 2) = 1 /\ a 3 = 0.

Item by item against my reading:
- Vector: entries exactly the printed (1, 0.7, 0.4, 0)/sqrt(1.65); the decimals elaborate as
  exact real scientific literals (7/10, 2/5, 33/20), so no rounding. Indexing Fin 4 with
  a 0 = a_1, ..., a 3 = a_4. Matches.
- Norm one: stated as the sum of squares = 1, i.e. the Euclidean squared norm, not the
  Mathlib sup norm on Fin 4 -> R (the pitfall in my reading is avoided). Equivalent to
  ||a||_2 = 1. Matches.
- Fourth coordinate zero: a 3 = 0 (0 / sqrt 1.65 = 0). Matches.
- No hypotheses; closed arithmetic proposition; no witness needed. True:
  (1 + 0.49 + 0.16 + 0)/1.65 = 1 since sqrt(1.65)^2 = 1.65.
- Claimed by the paper: "The fourth type has zero driving coefficient" is stated; the norm
  one is the evident purpose of the printed normalisation by sqrt(1.65), and in context gives
  ||chi_NIG||_{L2(nu)} = 1 through the orthonormal q_j (stated separately in sec8_nig_types).
  The clause is an arithmetic fact about the printed vector; not mismatched.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:41:20Z): none
