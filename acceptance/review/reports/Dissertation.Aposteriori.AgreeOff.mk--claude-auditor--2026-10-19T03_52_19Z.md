### B:rem:nodewise: Dissertation.Aposteriori.AgreeOff.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 7e2cdc35fa0061e60000000000000000 (pl-fp-v1:4c32dc76ec6baa79631b1f2934d666566e33b3d4f9189c77f1101fbc15ebfd6c)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:19Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:40Z):
# Reading: def:Dissertation.Aposteriori.AgreeOff.mk
This is the constructor of the structure AgreeOff (see reading of AgreeOff). Paper notion: the
same - "c' agrees with c off the time set S" (Remark 3.2: a different choice on the exceptional
null set gives the same continuous-time model). A faithful constructor takes exactly the fields of
AgreeOff: for each interior coefficient psi in {b, sigma, h, f}, agreement at every t notin S, every
theta in H and every mu in P_2(H); agreement of the terminal datum g (and of xi0 if the record
carries it); and nothing more and nothing less. Its meaning is that of AgreeOff; it is faithful
iff AgreeOff is (the field types must be the agreement statements above, not weaker ones such as
a.e.-in-t agreement or agreement only along diagonal inputs).
Comparison (verdict recorded 2026-10-19T03:39:01Z):
# Comparison: def:Dissertation.Aposteriori.AgreeOff.mk
The constructor's arguments are exactly the five fields of AgreeOff: for ψ ∈ {b, σ, h, f},
∀ t ∉ S, ∀ θ : TupleH, ∀ μ : P2 TupleH, C'.ψ t θ μ = C.ψ t θ μ, and C'.g = C.g; nothing weaker
(no a.e.-in-t, no diagonal restriction) and nothing extra. It means what AgreeOff means, which
matches my reading.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:52:13Z): none
