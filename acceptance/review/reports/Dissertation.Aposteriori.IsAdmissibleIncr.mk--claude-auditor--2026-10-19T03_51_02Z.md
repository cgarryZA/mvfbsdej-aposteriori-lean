### B:abstract, B:lem:kw, B:rem:finiteinf, B:sec3:kw-unique, B:sec:scheme: Dissertation.Aposteriori.IsAdmissibleIncr.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 450f89e1adcdcd3e0000000000000000 (pl-fp-v1:fa38b7ecf30b20d8130688b51be3b39ca3f55d39fddd98b887a5593b244ab323)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:29Z):
# Reading (locked): def IsAdmissibleIncr.mk

The constructor of the structure/predicate IsAdmissibleIncr (Definition 3.3's admissible
increment). Paper notion: same as IsAdmissibleIncr (Definition 3.3): an increment DeltaM in
L^2(Omega,F_{t_{i+1}};R^m) with E_i[DeltaM]=0, E_i[DeltaM DeltaW_i^T]=0 and
E_i[DeltaM (int a DeltaNt_i)^T]=0 for every square-integrable F_{t_i}-measurable L^2(nu)-integrand a.

What a faithful Lean constructor must be: its arguments are exactly the fields of IsAdmissibleIncr
(each of the conditions above, with the same quantifiers), no extra field and no missing field;
its type is the predicate itself. Its faithfulness is that of the structure: it introduces no
meaning of its own. Verdict should coincide with IsAdmissibleIncr's (a constructor of a faithful
structure is faithful).
Comparison (verdict recorded 2026-10-19T03:38:43Z):
# Comparison: def IsAdmissibleIncr.mk (Def33.lean:187-191)

The constructor's type takes exactly the three fields of IsAdmissibleIncr (conditional mean zero
given F_{t_i}; conditional orthogonality to each Brownian coordinate increment DeltaW_i^j; conditional
orthogonality to gridJump i a for every square-integrable F_{t_i}-strongly-measurable a : Omega ->
L^2(nu)) and returns IsAdmissibleIncr D hG0 hind0 htau i DeltaM. No extra or missing field. (The
pretty printer omits the sigma-algebra annotation on StronglyMeasurable a; the source has
StronglyMeasurable[enlJoint G0 D hG0 (gridNode tau i)] a.) Its meaning is the structure's; the
representation choices are those recorded for IsAdmissibleIncr (scalar DeltaM per component; scalar
test profiles; L^2/F_{t_{i+1}} domain condition supplied by users).
Verdict: faithful with representation choices (as IsAdmissibleIncr).
Witness: —
Verdict: faithful with representation choices — The constructor carries exactly IsAdmissibleIncr's three fields. The choices are the structure's:
a scalar DeltaM applied per component, scalar test profiles a : Omega -> L^2(nu), and the domain
condition DeltaM in L^2(Omega,F_{t_{i+1}}) supplied by users such as IsKWDecomp. Outside that
domain the junk condExp would make the fields vacuous.
Disagreements with the author's review (shown 2026-10-19T03:50:48Z): As for IsAdmissibleIncr. The author's review does not note that the constructor, like the
structure, has no field for DeltaM in L^2(Omega, F_{t_{i+1}}). Outside that domain Lean's junk
condExp = 0 makes the fields vacuous, so the paper's notion is matched only together with the
MemLp and measurability conditions that users such as IsKWDecomp supply. Otherwise no
disagreement.
