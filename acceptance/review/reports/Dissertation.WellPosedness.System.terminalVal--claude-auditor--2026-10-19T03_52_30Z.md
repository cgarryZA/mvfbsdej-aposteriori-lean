### B:abstract, B:discussion, B:eq:mvfbsdej, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:nodewise, B:rem:zfeedback, B:sec8:fine-reference, B:sec:contres, B:ssec:lqinv, B:thm:cont: Dissertation.WellPosedness.System.terminalVal
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 553a1e2dd57f8bc4ed26c8f55d7a65f7 (pl-fp-v1:4ceefac89a87e5648d705976585881b1e1045892dff5958e37e6e3f192639e06)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:30Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:32Z):
# Reading (locked): def WellPosedness.System.terminalVal

Paper notion: the terminal value g(X_T, Law(X_T)) in R^m of the backward equation (1.1), with
Law(X_T) in P_2(R^n) the law of the state at T (the terminal datum depends only on the state law,
§2.3: g : R^n x P_2(R^n) -> R^m).
Faithful Lean definition: omega |-> g(X_T(omega), Law(X_T)) with Law(X_T) the pushforward of P under
X_T (a probability measure on R^n). Must use T (the horizon) and the state-law (not the full
tuple law).
Comparison (verdict recorded 2026-10-19T03:50:20Z):
# Comparison: def WellPosedness.System.terminalVal (Solves.lean:116-118)

Lean: terminalVal P T C X k omega := C.g (toLp (i |-> X i T omega)) (lawP2 P (omega' |-> toLp (i |->
X i T omega'))) k.
Against my reading: coordinate k of g(X_T(omega), Law(X_T)) with the STATE law on R^n
(P2 (EuclideanSpace R (Fin n))) at the horizon T. Matches. lawP2 is the Dirac mass at 0 when X_T is
not square integrable: for a solution in S, X_T in L^2 (sup_t E|X_t|^2 < inf at t = T; for the
weak class also, by the forward equation), so the junk case does not arise where it is used.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) Coordinate k of g, with X_T as a Euclidean vector. (2) The state law
is lawP2 P X_T, the pushforward, but the Dirac mass at 0 when X_T is not in L^2. For a solution in
S (or in the weak class, through the forward equation) X_T is in L^2, so the junk case is never
reached. The terminal datum depends on the state law only, as printed (g : R^n x P_2(R^n) -> R^m).
Disagreements with the author's review (shown 2026-10-19T03:52:03Z): The author's review is empty: the marker at acceptance/review/definitions.md:189 carries no text,
so it records no reading. It should record that terminalVal is coordinate k of g(X_T, Law X_T),
with the state law on R^n. lawP2 is the Dirac 0 junk when X_T is not in L^2, a case that does not
arise for solutions in S (or in H^2_weak, through the forward equation).
