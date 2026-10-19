### B:abstract, B:discussion, B:eq:mvfbsdej, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:nodewise, B:rem:zfeedback, B:sec8:fine-reference, B:sec:contres, B:ssec:lqinv, B:thm:cont: Dissertation.WellPosedness.System.PaperWeakTuple.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash bd25e780ca59bc0f0000000000000000 (pl-fp-v1:2e16d092ddd972625c820689988ebc7fdde3adefbc42e684ba22109d4a200f39)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:30Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:31Z):
# Reading (locked): def WellPosedness.System.PaperWeakTuple.mk

Constructor of PaperWeakTuple (the tuple data (X,Y,Z,U) with values in R^n, R^m, R^{m x d},
L^2(nu;R^m)). A faithful constructor takes exactly the fields of PaperWeakTuple; verdict follows it.
Comparison (verdict recorded 2026-10-19T03:50:20Z):
# Comparison: def WellPosedness.System.PaperWeakTuple.mk (PaperWeakSolution.lean:75-80)

The constructor takes exactly the fourteen fields of PaperWeakTuple (X/Y adapted, right-continuous,
a.s. left limits, finite energy; Z/U predictable, vanishing off [0,T], finite energy) and returns
PaperWeakTuple F P nu T X Y Z U. No extra or missing field; meaning is the structure's.
Verdict: faithful with representation choices (as PaperWeakTuple).
Witness: —
Verdict: faithful with representation choices — The constructor carries exactly PaperWeakTuple's fields. The choices are the structure's:
coordinate encoding with U as a marked-predictable fibre function, cadlag as right-continuous paths
with a.s. left limits, conditions only on [0,T], and Z and U vanishing off [0,T].
Disagreements with the author's review (shown 2026-10-19T03:52:03Z): The author's review is empty: the marker at acceptance/review/definitions.md:223 carries no text,
so it records no reading. A constructor review should at least state that the constructor carries
exactly PaperWeakTuple's fields. Those fields encode the companion's H^2_weak with cadlag as
right-continuous paths plus a.s. left limits, and Z and U vanishing off [0,T].
