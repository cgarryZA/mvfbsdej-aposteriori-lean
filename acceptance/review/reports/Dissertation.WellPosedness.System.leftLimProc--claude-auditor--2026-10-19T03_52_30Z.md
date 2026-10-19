### B:abstract, B:discussion, B:eq:mvfbsdej, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:nodewise, B:rem:zfeedback, B:sec2:reps, B:sec8:fine-reference, B:sec:contres, B:ssec:lqinv, B:thm:cont: Dissertation.WellPosedness.System.leftLimProc
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9171262935c3b1fde4f555261cd0b9ba (pl-fp-v1:1ced7da3bb4fe58d54863ca0fec5bfa9cab6026e5d201d8f57d2308534ad8454)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:30Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:32Z):
# Reading (locked): def WellPosedness.System.leftLimProc

Paper notion: Theta_s^- := (X_{s-}, Y_{s-}, Z_s, U_s) (§2.1), the predictable tuple, or the left-limit
process V_{s-} = lim_{r up s} V_r of a cadlag process (X or Y).
Faithful Lean definition: (s,omega) |-> the left limit of the path r |-> V_r(omega) at s (for s > 0),
with a convention at s = 0 (V_{0-} := V_0 typical); for a cadlag path the left limit exists; Lean's
Function.leftLim returns the limit along r < s when it exists and some junk value otherwise --
acceptable only where paths are cadlag (a.s.). If it builds the tuple, Z and U must be used
UNCHANGED (not left limits), as in the paper.
Comparison (verdict recorded 2026-10-19T03:50:20Z):
# Comparison: def WellPosedness.System.leftLimProc (LawFlow.lean:78-80)

Lean: leftLimProc X i s omega := Function.leftLim (r |-> X i r omega) s; Mathlib's leftLim returns the
limit along r < s when it exists (and the left neighbourhood is nontrivial), and f s otherwise.
Against my reading: V_{s-} = lim_{r up s} V_r for a cadlag path; junk only where the limit fails.
Matches: on paths of a tuple of the class (a.s. left limits on (0,T]) it is the left limit for every
s in (0,T]. At s = 0 the value depends on X for r < 0 (unconstrained by PaperWeakTuple), so
X_{0-} may differ from the convention X_0 -- s = 0 is a single (Lebesgue-null) time, and
leftLimProc enters only jump_rep, an a.e.-in-s identity, so harmless. It is applied to the X and Y
families only; Z and U enter the predictable tuple unchanged (tupleAt (leftLimProc X) (leftLimProc
Y) Z U), as in the paper.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) Mathlib's Function.leftLim returns the left limit where it exists and
f s otherwise. Under the class's a.s. left limits on (0,T] this is X_{s-} for every s in (0,T]
outside a P-null set. (2) At s = 0 the value depends on the unconstrained values of X for r < 0,
not on the convention X_{0-} = X_0. That is a single Lebesgue-null time, and leftLimProc is used
only inside the dt-a.e. identity jump_rep, so it is harmless. Z and U are not left-limited, as
printed.
Disagreements with the author's review (shown 2026-10-19T03:52:03Z): The author's review is empty: the marker at acceptance/review/definitions.md:177 carries no text,
so it records no reading. It should record that leftLimProc is Mathlib's Function.leftLim of each
path: the left limit where it exists, and the value X_s otherwise. With the class's a.s. left
limits on (0,T] it is X_{s-} there. At s = 0 the value depends on X for r < 0, which PaperWeakTuple
leaves unconstrained, not on the convention X_{0-} = X_0; this is harmless because it is a null
time and the function is used only in the dt-a.e. identity jump_rep. It is applied to X and Y
only, with Z and U unchanged, as printed.
