### B:sec2:progressive: Dissertation.WellPosedness.System.CrossEval.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 73ff8f763f31638d0000000000000000 (pl-fp-v1:a9e38a11a2ebb4e99a381bf0a736a29d629d986554a47da74887044bbfdbbc02)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:53:32Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
# Reading: def:Dissertation.WellPosedness.System.CrossEval.mk
Constructor of the structure CrossEval (see its reading): its fields must be exactly those of the
paper's cross evaluation datum - a tuple process (X, Y, Z, U) and a deterministic law flow
t |-> mu_t in P_2(H) (Borel), or the evaluated coefficient processes; no weaker or stronger
fields than those the paper's notion requires. Its meaning is CrossEval's: faithful iff
CrossEval is.
Comparison (verdict recorded 2026-10-19T03:48:54Z):
# Comparison: def:Dissertation.WellPosedness.System.CrossEval.mk
The constructor's arguments are exactly CrossEval's fields: the a.e.-s, a.s., ν-a.e. representation
of h(s, Θ_s, ·, Law Θ_s) by γ, and joint + (marked) progressive measurability of the drift,
diffusion, jump and driver processes. Its meaning is CrossEval's, with the same representation
choices (see CrossEval).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. CrossEval is a Prop (the measurability (2.5) of C's evaluations along a given tuple), not a data
   bundle; the evaluated processes are driftProc/diffusionProc/driverProc, exact evaluations with 0
   off [0,T].
2. The law argument is the tuple's actual law at each time (D_t diagonal), the paper's convention;
   lawP2's Dirac 0 appears only at times where the slice is not square integrable.
3. The jump coefficient is represented by a jointly measurable, marked-progressive γ equal to
   h(s, Θ_s, ·, Law Θ_s) in L²(ν) for a.e. s, a.s. (the Fubini-isometry representative), instead of
   a predictable evaluation at Θ⁻; same L²(dt⊗dP⊗ν) class for the paper's tuples.
4. Joint measurability is asserted in addition to progressive measurability (redundant).
Disagreements with the author's review (shown 2026-10-19T03:53:27Z): No disagreement with the description. Additions the review should carry: μ_s is the tuple's actual
law lawP2 P Θ_s (Dirac 0 where Θ_s is not square integrable), not CWP Lemma A.1's Borel
representative; and the jump part (a marked-progressive representative at Θ_s, μ_s) is weaker than
CWP (2.5)'s predictability at (Θ_{s−}, μ⁻_s), harmless because both give the same
L²(dt⊗dP⊗ν) integrand for the paper's tuples and the predictable form is stated separately.
