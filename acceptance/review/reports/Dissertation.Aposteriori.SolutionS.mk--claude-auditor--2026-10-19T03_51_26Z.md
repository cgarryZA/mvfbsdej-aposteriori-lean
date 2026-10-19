### B:abstract, B:discussion, B:eq:mvfbsdej, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:nodewise, B:rem:zfeedback, B:sec8:fine-reference, B:sec:contres, B:ssec:lqinv, B:thm:cont: Dissertation.Aposteriori.SolutionS.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9b9e5993bebb8d880000000000000000 (pl-fp-v1:24dc60480c5cbaf4093b25c3b83e36de857f5cfb3ca7798b4f93763454d9838a)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:26Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:30Z):
# Reading (locked): def SolutionS.mk

Constructor of SolutionS: the paper's square-integrable solution Theta in S of (1.1) (see the
SolutionS reading: X,Y in S^2 cadlag adapted, Z in H^2_W, U in H^2_N predictable, forward and
backward equations of (1.1) for all t in [0,T] a.s. on the enlarged standing basis, coefficients
at the full-tuple law, h at the predictable tuple Theta_s^-).
A faithful constructor takes exactly the fields of SolutionS and nothing else; its verdict follows
SolutionS.
Comparison (verdict recorded 2026-10-19T03:43:20Z):
# Comparison: def SolutionS.mk (Preamble.lean:54-58)

Constructor: PaperWeakSolution D F hFW hFN T C xi0 X Y Z U gamma -> (sup_{t in [0,T]} E||X_t||^2 <
top) -> (sup_{t in [0,T]} E||Y_t||^2 < top) -> SolutionS ... . Exactly the parent structure plus the
two S^2 fields; no extra or missing field. Meaning is that of SolutionS (see that comparison).
Verdict: faithful with representation choices (as SolutionS).
Witness: —
Verdict: faithful with representation choices — The constructor carries exactly SolutionS's data: a PaperWeakSolution and the two bounds
sup_{t<=T} E|X_t|^2, sup_{t<=T} E|Y_t|^2 < inf. The representation choices are SolutionS's:
coordinate encoding, cadlag as right-continuous paths with a.s. left limits, the coefficient-process
measurability and finite-energy fields with the representative gamma of h at the predictable tuple,
and the filtration as a parameter.
Disagreements with the author's review (shown 2026-10-19T03:51:09Z): Same omission as for SolutionS. The review does not note that the PaperWeakSolution argument
includes the PaperAdmissible fields (coefficient-process measurability and finite energy, and the
representative gamma of h at the predictable tuple). These are conditions beyond the paper's
definition of a solution, implied only under its standing assumptions. Otherwise no disagreement.
