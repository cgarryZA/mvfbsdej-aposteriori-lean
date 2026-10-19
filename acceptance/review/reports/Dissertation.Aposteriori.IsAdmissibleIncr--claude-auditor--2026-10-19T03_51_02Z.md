### B:abstract, B:lem:kw, B:rem:finiteinf, B:sec3:kw-unique, B:sec:scheme: Dissertation.Aposteriori.IsAdmissibleIncr
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 58d7444b5c5e20bf0000000000000000 (pl-fp-v1:a19bc42a0d73afc11daae01aca81e739ad4083701c569621d1b4c07117303140)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:29Z):
# Reading (locked): def IsAdmissibleIncr

Paper notion: Definition 3.3 (B:def:incr-adm), body.tex ~410-433; used in Lemma 3.4 ("Delta M in
L^2(Omega,F_{t_{i+1}};R^m) admissible") and in the paragraph after Lemma 3.4 (((DW^1)^2-tau)e_1 is
a nonzero admissible increment).

The notion (for a single step i, a one-step increment DeltaM):
* DeltaM in L^2(Omega, F_{t_{i+1}}; R^m) (square-integrable, F_{t_{i+1}}-measurable, a.e. class).
* E_i[DeltaM] = 0 a.s.  (E_i = conditional expectation given F_{t_i}).
* E_i[DeltaM DeltaW_i^T] = 0 a.s. (an m x d matrix identity), DeltaW_i = W_{t_{i+1}} - W_{t_i}.
* For every square-integrable F_{t_i}-measurable L^2(nu)-integrand a (of compatible dimension, i.e.
  a in L^2(Omega, F_{t_i}; L^2(nu; R^k))), E_i[DeltaM (int_E a DeltaNt_i)^T] = 0 a.s., where
  int_E a DeltaNt_i is the compensated Poisson integral over (t_i,t_{i+1}] x E (random F_{t_i}
  integrand: defined by L^2-isometric extension).
* Filtration: the standing (F_t) = usual augmentation of sigma(F_0, W, N) (enlarged basis).

What a faithful Lean definition must be:
* A predicate on (step i / times t_i < t_{i+1}, DeltaM) with the three conditional identities, or an
  equivalent formulation: unconditional orthogonality E<DeltaM, xi> = 0 for every bounded (or L^2)
  F_{t_i}-measurable xi; E<DeltaM, A DeltaW_i> = 0 for all F_{t_i}-measurable (bounded or L^2) A
  in R^{m x d}; E<DeltaM, int_E a DeltaNt_i> = 0 for every a in L^2(Omega,F_{t_i};L^2(nu;R^m)).
  These are equivalent to the conditional ones because the test classes are closed under
  multiplication by bounded F_{t_i} scalars/matrices (as the appendix's own proof uses).
  Restricting to vector a in L^2(nu;R^m) paired with <.,.> is equivalent to the matrix identity
  (take a = b e_k).
* Must include measurability w.r.t. F_{t_{i+1}} and square-integrability (or be stated on
  elements of the L^2 space of F_{t_{i+1}}-measurable classes).
* Must quantify over ALL F_{t_i}-measurable square-integrable test integrands, not a restricted
  family (e.g. deterministic a only would be weaker -- only conditional-mean-zero against deterministic
  integrands, which does not give the conditional identity). Restricting tests to a subspace (e.g.
  V_J) would only be faithful where the paper itself restricts (the covariance-completed case).
* DeltaW_i and int a DeltaNt_i must be the genuine increments of the standing Brownian motion and
  compensated Poisson measure over the grid cell.
* Junk risks: conditional expectation in Lean is 0 for non-integrable functions -- integrability of
  DeltaM * DeltaW_i must be ensured (it follows from L^2 of both); a definition by condExp = 0
  without integrability would be weaker. Any a.e. vs everywhere: identities a.s. is correct.
Comparison (verdict recorded 2026-10-19T03:38:43Z):
# Comparison: def IsAdmissibleIncr (Dissertation/Aposteriori/Def33.lean:187-198)

Lean: structure IsAdmissibleIncr (i : Fin n) (DeltaM : Omega -> R) : Prop with fields
  condExp_eq_zero      : P[DeltaM | F_{t_i}] =ae 0
  condExp_mul_gridDW   : forall j : Fin d, P[DeltaM * DeltaW_i^j | F_{t_i}] =ae 0
  condExp_mul_gridJump : forall a : Omega -> L^2(nu), MemLp a 2 P, StronglyMeasurable[F_{t_i}] a ->
                         P[DeltaM * gridJump i a | F_{t_i}] =ae 0
where F = enlJoint G0 D hG0 = usual augmentation (right-continuous version + P-null sets) of
t |-> D.filtration t ⊔ G0 (Enlarged/Filtration.lean:81), with G0 independent of the driver
(hind0), t_i = gridNode tau i = i*tau, tau > 0;
gridDW D tau i j = W^j_{t_{i+1}} - W^j_{t_i} (Def33.lean);
gridJump i a = (step_i.restrict jumpIntegrand).I (a as F_{t_i}-measurable L^2 element), i.e. the
continuous linear extension of sum 1_{B_k} u_k |-> sum 1_{B_k} * (compensated integral of u_k over
(t_i,t_{i+1}]) (LevyL2GridDriversEnl.lean; levyCellMap; LevyStochCalc compensatedProfile = the L^2
limit of compensated simple step integrals, valid for sigma-finite nu, nu(E)=inf allowed);
gridJump_indicator_ae_eq confirms the value on 1_s u.

Against my reading:
* Three conditional identities of Definition 3.3: present, a.s., conditioning on F_{t_i} of the
  enlarged, augmented standing filtration. Matches.
* DeltaW_i: the genuine increment of the standing d-dim Brownian motion, coordinatewise. Matches.
* Test integrands: every square-integrable F_{t_i}-measurable a : Omega -> L^2(nu) (scalar
  profiles). Matches; scalar a is equivalent to the matrix identity with vector a (components).
* Jump integral over the cell: genuine compensated-Poisson L^2 integral (isometric extension), no
  junk at nu(E)=inf. Matches.
* DeltaM scalar (R-valued): the paper's DeltaM is R^m-valued; the matrix identities hold iff they
  hold for every component, and the implementation applies the predicate componentwise (Lemma 3.4's
  spec quantifies over c : Fin m). Representation choice, harmless.
* Missing from the predicate: DeltaM in L^2(Omega,F_{t_{i+1}};R^m). The paper defines admissibility
  for "an adapted square-integrable process"/an L^2(F_{t_{i+1}}) increment, so these are the
  domain of the notion, not one of its identities. In Lean, for a DeltaM outside that domain
  (non-integrable, or not a.e.-strongly measurable) the conditional expectations are the junk value
  0, so the predicate can hold vacuously. Users that need the paper's notion must add MemLp and
  F_{t_{i+1}}-measurability separately; IsKWDecomp does (memLp_DeltaM, measurable_DeltaM), and
  isAdmissibleIncr_iff etc. assume MemLp. As a definition this is a representation choice (the
  predicate agrees with the paper's on the paper's domain), provided every statement using it on
  arbitrary DeltaM also states L^2 + measurability; for the one spec that applies it to a specific
  increment ((DeltaW^j)^2 - tau, sec3_orthogonal_witness) that increment is in the domain.
* tau = T/N vs free tau > 0 with grid i*tau: equivalent (T = N tau).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) DeltaM is scalar; the paper's R^m-valued identities are equivalent to
the componentwise ones, and the implementation applies the predicate per component c : Fin m. (2)
The test integrands are scalar a : Omega -> L^2(nu), square-integrable and strongly
F_{t_i}-measurable; vector-valued test integrands reduce to these by components. (3) The domain
condition DeltaM in L^2(Omega,F_{t_{i+1}}) is not a field. On that domain the predicate is the
paper's, and outside it the junk condExp = 0 can make it vacuously true. So it is harmless only
because its users (IsKWDecomp: memLp_DeltaM, measurable_DeltaM; isAdmissibleIncr_iff: MemLp) add the
domain condition. (4) The grid is t_i = i tau with tau > 0 free, the same as tau = T/N.
Disagreements with the author's review (shown 2026-10-19T03:50:48Z): One omission in the author's review. It does not say that IsAdmissibleIncr leaves out the domain
condition of Definition 3.3, which defines admissibility only for square-integrable adapted
processes (DeltaM in L^2(Omega, F_{t_{i+1}})). The predicate has no MemLp or measurability field,
and Lean's condExp is 0 for a non-integrable function. So for a DeltaM outside L^2 (for example a
non-measurable one) all three fields can hold vacuously. The definition agrees with the paper only
because its users add the domain condition: IsKWDecomp has memLp_DeltaM and measurable_DeltaM,
isAdmissibleIncr_iff assumes MemLp, and the one spec that applies it to an explicit increment
(sec3_orthogonal_witness) uses an increment in the domain. The review should record this as a
representation choice with that caveat. I agree on the rest: the three conditional identities, the
enlarged filtration, the genuine cell increments, and the per-coordinate reading.
