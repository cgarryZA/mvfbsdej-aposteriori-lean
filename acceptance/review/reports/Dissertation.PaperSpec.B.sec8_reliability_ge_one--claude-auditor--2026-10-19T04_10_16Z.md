### B:sec8:Mmode, B:discussion: Dissertation.PaperSpec.B.sec8_reliability_ge_one
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1c9a9ac18dc363742 (pl-fp-v1:2cd2a888251404fdd4e8da80b400ce3002ab4dfab186be39de1585fa0508009d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:10:16Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:42Z):
Reading (locked before any Lean): sec8_reliability_ge_one — body.tex:1218-1222.

Claim: no reliability constant C in (4.6) can be smaller than 1: if D_pi <= C E_pi for every
candidate Theta^ in S_pi (on a given grid, against the exact solution), then C >= 1. Reason: an
M-only perturbation (Theta^ = Theta^pi except M^ = M^pi + M with M a nonzero admissible process,
e.g. ((DeltaW^1)^2 - tau) e_1) gives D_pi = E_pi = E|M_N|^2 > 0.
Faithful statement: for the affine (linear) benchmark — or more broadly any model in the standing
setting — any grid N >= 1, any exact solution Theta^pi: for all C, (for all Theta^ in S_pi,
D_pi <= C E_pi) implies C >= 1. Requires d >= 1, m >= 1 so a nonzero admissible M exists on the
standing basis. The universal quantification over candidates must range over all S_pi (with
admissible M^), and the setting must provide a nonzero admissible martingale (standing
filtration).
Comparison (verdict recorded 2026-10-19T04:01:01Z):
Comparison: sec8_reliability_ge_one (Sec8MMode.lean:60-72).
- Setting: standing basis with d >= 1 (needed for a nonzero admissible martingale), n, m >= 1,
  T > 0, N >= 1, ANY coefficients C and any exact discrete solution Theta^pi (IsScheme + Follows C);
  the initial datum is X^pi_0.
- Conclusion: for every K, if D_pi(Theta, Theta^pi) <= K E_pi(Theta) for EVERY candidate Theta in
  S_pi, then K >= 1 — "no reliability constant C can be smaller than 1".
- Broader than the printed context ("every benchmark with an affine exact solution"): it holds for
  every model, since an M-only perturbation gives D_pi = E_pi > 0 regardless of M^pi. Instantiation:
  the linear benchmark (witness sec8_Mmode_hypotheses). Since the printed claim is a direct instance
  and the generalisation is the same argument, I record it as faithful (the paper's "affine" is the
  setting of the sentence, not a restriction the claim relies on).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:09:57Z): Verdict agreed (faithful; broader in the model, the printed claim an instance). One correction to
the review's manuscript citation: the quoted Discussion sentence ("E_pi <= eps does not by itself
certify D_pi <= eps; tolerance-based certification requires a calibrated reliability constant",
cited at body.tex:2224-2225) does not occur in the manuscript at ef0fbc02 (no "certify" or
"calibrated reliability" anywhere in body.tex/appendices.tex; lines 2209-2234 are the Discussion's
theoretical limitations and future work). The B:discussion clause attached here should be checked
against the actual text at this revision; the §8.1.1 sentence alone supports the proposition.
