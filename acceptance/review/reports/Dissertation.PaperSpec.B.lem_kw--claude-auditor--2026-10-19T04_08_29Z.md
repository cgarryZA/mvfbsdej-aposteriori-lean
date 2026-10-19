### B:lem:kw, B:rem:finiteinf, B:abstract: Dissertation.PaperSpec.B.lem_kw
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1864015f1a58d3582 (pl-fp-v1:09f196dea48e9959b62535a2cfe80f2cf70a4fe33a2c5c2e076bb4bd94ae14c5)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:08:29Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:41Z):
Reading (locked before any Lean): lem_kw — Lemma 3.4 (body.tex:458-478; proof App. A.2).

Statement: on the standing basis (sigma-finite nu, countably generated E; the filtration with
the F_0 enlargement), for every grid cell i and every R in L^2(Omega, F_{t_{i+1}}; R^m) with
E_i[R] = 0 a.s.:
 Existence: there are Z in L^2(Omega, F_{t_i}; R^{m x d}), U in L^2(Omega, F_{t_i}; L^2(nu; R^m))
 and DeltaM in L^2(Omega, F_{t_{i+1}}; R^m) admissible (E_i[DeltaM] = 0, E_i[DeltaM DeltaW_i^T]
 = 0, E_i[DeltaM (int a dN~_i)^T] = 0 for every square-integrable F_{t_i}-measurable a) with
 R = Z DeltaW_i + int_E U dN~_i + DeltaM a.s.;
 Uniqueness: any two such decompositions agree (Z a.s., U in L^2(Omega; L^2(nu)), DeltaM a.s.);
 Brownian formula: Z = tau^{-1} E_i[R DeltaW_i^T] a.s.;
 Weak jump formula: for every square-integrable F_{t_i}-measurable test integrand a,
 E_i[<R, int a dN~_i>] = tau int_E <U(e), a(e)> nu(de) a.s.
All four parts. The jump integral must be the genuine compensated-Poisson integral of random
F_{t_i}-measurable L^2(nu)-integrands (infinite activity allowed). "Under Definition 3.3" — the
identities of Def. 3.3 on the standing basis. Narrower if: only finite nu, only a restricted
class of R, only deterministic integrands, or a filtration other than the standing one. A
version on an abstract driver satisfying Def. 3.3 identities would be broader (fine with
the standing basis as instance).
Comparison (verdict recorded 2026-10-19T03:55:32Z):
Comparison: lem_kw (Sec3Projection.lean:30-61).
- Setting: standing basis, sigma-finite countably generated nu, tau > 0, cell i (tau arbitrary
  positive: broader than T/N).
- R : Fin m -> Omega -> R, each coordinate in L^2, F_{t_{i+1}}-strongly measurable, E_i[R_c] = 0.
- Existence: Z (rows in R^d), U (coordinates in L^2(nu)), DeltaM with IsKWDecomp for every coordinate
  (Z, U F_{t_i}-measurable L^2, DeltaM F_{t_{i+1}}-measurable L^2 admissible, R = Z DeltaW + int U dN~
  + DeltaM a.s.) — the vector decomposition coordinatewise.
- Uniqueness: any other decomposition agrees a.s. in Z, U, DeltaM.
- Brownian formula: Z_cj = tau^{-1} E_i[R_c DeltaW^j] a.s.
- Weak jump formula: E_i[R_c int a dN~_i] = tau int U_c a dnu a.s., for every square-integrable
  F_{t_i}-measurable random a : Omega -> L^2(nu) (genuine compensated integral; infinite activity
  allowed). The vector identity E_i<R, int a dN~> = tau int <U, a> dnu is the coordinatewise one
  summed (and conversely by taking a with one nonzero coordinate).
- Extra: U is the unique F_{t_i}-measurable L^2 field satisfying the weak identity (the paper's
  "characterised weakly"); stronger, consistent.
- Clauses B:rem:finiteinf, B:abstract (sigma-finite nu suffices for Lemma 3.4): covered since nu is
  only assumed sigma-finite.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:08:16Z): none
