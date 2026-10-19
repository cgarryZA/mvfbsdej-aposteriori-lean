### B:abstract, B:lem:kw, B:rem:finiteinf, B:sec3:kw-unique: Dissertation.Aposteriori.IsKWDecomp.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 4002070fd92ee0ec0000000000000000 (pl-fp-v1:d067767be02f4423c27cd9429501715df40cdfffd7b5444bfa9bd1254e2ad53f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:29Z):
# Reading (locked): def IsKWDecomp.mk

Constructor of IsKWDecomp. Paper notion: the KW decomposition of Lemma 3.4: R = Z DeltaW_i +
int U DeltaNt_i + DeltaM with Z in L^2(F_{t_i};R^{m x d}), U in L^2(F_{t_i};L^2(nu;R^m)) and DeltaM
in L^2(F_{t_{i+1}};R^m) admissible (Definition 3.3).
A faithful constructor takes exactly the fields of IsKWDecomp (measurability/integrability of Z, U,
admissibility of DeltaM, and the decomposition identity) and adds no meaning; its verdict follows
that of IsKWDecomp.
Comparison (verdict recorded 2026-10-19T03:39:07Z):
# Comparison: def IsKWDecomp.mk (Lemma34.lean:121-124)

Constructor type: MemLp Z 2 P -> StronglyMeasurable[F_{t_i}] Z -> (memLp_U) -> (measurable_U :
StronglyMeasurable[F_{t_i}] U) -> MemLp DeltaM 2 P -> StronglyMeasurable[F_{t_{i+1}}] DeltaM ->
IsAdmissibleIncr i DeltaM -> (R =ae sum_j Z_j DeltaW^j + gridJump i U + DeltaM) -> IsKWDecomp i R Z U
DeltaM. (The printer drops the sigma-algebra annotations; the source has them.) Exactly the fields
of IsKWDecomp, no extra/missing field. Its meaning is that of IsKWDecomp (per-component
decomposition, representative-level measurability).
Verdict: faithful with representation choices (as IsKWDecomp).
Witness: —
Verdict: faithful with representation choices — The constructor carries exactly IsKWDecomp's fields. The choices are the structure's: the
decomposition is per component (scalar R, row Z in R^d, scalar-profile U, scalar DeltaM), and
measurability is asked of the given representatives. Both are harmless for the a.e. identities of
Lemma 3.4.
Disagreements with the author's review (shown 2026-10-19T03:50:48Z): none
