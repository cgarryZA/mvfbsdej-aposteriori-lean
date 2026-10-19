### B:abstract, B:lem:kw, B:rem:finiteinf, B:sec3:kw-unique: Dissertation.Aposteriori.IsKWDecomp
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 86241fb8a107ba010000000000000000 (pl-fp-v1:b18416bd49a35514a684e90d9229bc74f5cd5f4ec8699350a4d44f0926b06316)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:29Z):
# Reading (locked): def IsKWDecomp

Paper notion: Lemma 3.4 (B:lem:kw) and §3 after (3.2) (B:sec3:kw-unique). For a step i and
R in L^2(Omega,F_{t_{i+1}};R^m) with E_i[R]=0, a Kunita-Watanabe decomposition is a triple
(Z, U, DeltaM) with
  * Z in L^2(Omega, F_{t_i}; R^{m x d})  (F_{t_i}-measurable, square-integrable, Frobenius norm),
  * U in L^2(Omega, F_{t_i}; L^2(nu; R^m))  (F_{t_i}-measurable L^2(nu)-valued, Bochner L^2),
  * DeltaM in L^2(Omega, F_{t_{i+1}}; R^m) admissible (Definition 3.3: E_i[DeltaM]=0,
    E_i[DeltaM DeltaW_i^T]=0, E_i[DeltaM (int a DeltaNt_i)^T]=0 for every square-integrable
    F_{t_i}-measurable L^2(nu)-integrand a),
  * R = Z DeltaW_i + int_E U(e) DeltaNt_i(de) + DeltaM  (a.s. / as elements of L^2).
The hypothesis E_i[R]=0 is a hypothesis of the lemma, not necessarily part of the predicate (it
follows from the decomposition anyway).

What a faithful Lean definition must be: a predicate IsKWDecomp(i, R, Z, U, DeltaM) consisting of
(a) the membership/measurability of Z and U at F_{t_i} with square integrability, (b) DeltaM
admissible at step i in the sense of Definition 3.3 (including F_{t_{i+1}}-measurability and L^2),
(c) the equality R = Z DeltaW_i + int U DeltaNt_i + DeltaM a.e. (or in L^2). The products
Z DeltaW_i must be the matrix-vector product with the genuine Brownian increment over
(t_i,t_{i+1}], and int U DeltaNt_i the compensated Poisson integral of the random F_{t_i}
integrand over the same cell (L^2-isometric extension). The explicit characterisations
(Z = tau^{-1}E_i[R DeltaW_i^T] and the weak identity for U) are consequences, not part of the
decomposition notion; including them as extra fields would be harmless only if they are implied.
Uniqueness is the lemma's conclusion, not part of the definition.
Comparison (verdict recorded 2026-10-19T03:39:07Z):
# Comparison: def IsKWDecomp (Dissertation/Aposteriori/Lemma34.lean:121-134)

Lean: structure IsKWDecomp (i : Fin n) (R : Omega -> R) (Z : Omega -> EuclideanSpace R (Fin d))
  (U : Omega -> L^2(nu)) (DeltaM : Omega -> R) : Prop with fields
  memLp_Z, measurable_Z (StronglyMeasurable[F_{t_i}]); memLp_U, measurable_U (StronglyMeasurable
  [F_{t_i}]); memLp_DeltaM, measurable_DeltaM (StronglyMeasurable[F_{t_{i+1}}]);
  admissible : IsAdmissibleIncr i DeltaM;
  ae_eq : R =ae sum_j Z_j DeltaW_i^j + gridJump i U + DeltaM.
F = enlJoint (enlarged, usual augmentation), t_i = i tau.

Against my reading:
* Z in L^2(Omega,F_{t_i};R^{m x d}): here one row Z in L^2(Omega,F_{t_i};R^d) for a scalar R; the
  matrix-vector product Z DeltaW_i becomes sum_j Z_j DeltaW_i^j. The vector R in R^m decomposes iff
  each component does, with Z's rows, U's components and DeltaM's components; the Lemma 3.4 spec
  applies IsKWDecomp per component c : Fin m. Representation choice, harmless (the Frobenius norm
  of the matrix is the l2 sum of the rows' Euclidean norms).
* U in L^2(Omega,F_{t_i};L^2(nu;R^m)): scalar U : Omega -> L^2(nu) per component, MemLp 2 and
  F_{t_i}-strongly measurable. Matches (Bochner L^2 of an L^2(nu)-valued variable).
* DeltaM in L^2(Omega,F_{t_{i+1}};R^m) admissible: MemLp 2, F_{t_{i+1}}-strongly measurable and
  IsAdmissibleIncr. Matches, and supplies the domain condition that IsAdmissibleIncr itself lacks.
* Decomposition identity: a.s. equality with the genuine Brownian increments and the genuine
  compensated-Poisson integral of the random F_{t_i} integrand over the cell (gridJump). Matches.
* Measurability is asked of the given functions (StronglyMeasurable[m], not AE): a choice of
  representative; every L^2(F_{t_i}) class has such a representative and all conclusions are a.e.,
  so harmless. (F_{t_i} is augmented, so even a.e. versions are available.)
* E_i[R] = 0 not part of the predicate (it is the lemma's hypothesis and follows from the
  decomposition). Explicit formulas and uniqueness not part of the definition. As in my reading.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) The decomposition is per component. R is scalar, Z is one row in R^d,
U is a scalar L^2(nu)-valued variable, DeltaM is scalar, and Z DeltaW_i is sum_j Z_j DeltaW_i^j.
The R^m-valued decomposition of Lemma 3.4 holds iff it holds for every component, and the spec
lem_kw applies IsKWDecomp for each c : Fin m. (2) Measurability is asked of the given
representative functions (StronglyMeasurable w.r.t. F_{t_i} or F_{t_{i+1}}) rather than of a.e.
classes. Every L^2 class has such a representative and all identities are a.e., so this is
harmless. (3) The grid is t_i = i tau with tau > 0 free.
Disagreements with the author's review (shown 2026-10-19T03:50:48Z): none. A minor addition only: the measurability fields ask for StronglyMeasurable representatives
(of Z, U, DeltaM w.r.t. F_{t_i} and F_{t_{i+1}}), not for a.e. classes. That is harmless because
every class has such a representative and the identities are a.e. The author's "Z in L^2(F_{t_i};
R^d)" notation glosses over it.
