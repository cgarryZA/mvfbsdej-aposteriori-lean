### B:def:incr-adm: Dissertation.PaperSpec.B.def_incr_identities
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba19dc8457242ac57c6 (pl-fp-v1:4233fa86ada1a7b0a24c89a8274726b6f3781d101bdb0aa389952fe1f4925cdf)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:07:07Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:40Z):
Reading (locked before any Lean): def_incr_identities — Definition 3.3, first display
(body.tex:410-427).

Claim: on the standing basis (W d-dim BM; N Poisson random measure on [0,T] x E, intensity
dt nu(de), nu sigma-finite on a countably generated mark space, independent of W; filtration = usual
augmentation of sigma(W, N) v F_0 with F_0 independent), for each i = 0..N-1, with DeltaW_i =
W_{t_{i+1}} - W_{t_i}, DeltaN~_i(de) = N~((t_i,t_{i+1}], de), E_i = E[. | F_{t_i}], and for all
square-integrable F_{t_i}-measurable L^2(nu)-valued (random) integrands a, a' of compatible
dimensions, almost surely:
  (1) E_i[DeltaW_i] = 0; (2) E_i[int_E a dN~_i] = 0; (3) E_i[DeltaW_i (int a dN~_i)^T] = 0;
  (4) E_i[DeltaW_i DeltaW_i^T] = tau I_d; (5) E_i[(int a dN~_i)(int a' dN~_i)^T] = tau int a a'^T dnu.
Here int_E a dN~_i for a random F_{t_i}-measurable a is the compensated-Poisson stochastic integral
of the predictable integrand a 1_{(t_i, t_{i+1}]} (L^2 limit, valid when a in L^2(nu) but not
L^1(nu), i.e. infinite activity allowed).
Faithful statement: all five, for random integrands, with conditional expectation w.r.t. the
actual standing F_{t_i}, for every grid and every i, sigma-finite nu. Narrower if only
deterministic/simple a, only finite nu, only unconditional identities, or a filtration other than
the standing one (e.g. without the F_0 enlargement). The dimension of a (R^m-valued for some m,
or scalar) can be represented componentwise.
Comparison (verdict recorded 2026-10-19T03:51:01Z):
Comparison: def_incr_identities (Sec3Increments.lean:36-67).
- Setting: standing basis (LevyDriver, independent G0, enlJoint = usual augmentation of the joint
  filtration v G0), sigma-finite countably generated nu, grid t_i = i T/N with tau = T/N > 0, every
  i < N.
- The five identities, a.s., with E_i = condExp w.r.t. enlJoint at t_i:
  (1) E_i[DeltaW^j] = 0 for each coordinate j; (2) E_i[int a dN~_i] = 0; (3) E_i[DeltaW^j int a
  dN~_i] = 0; (4) E_i[DeltaW^j DeltaW^k] = tau delta_jk; (5) E_i[int a dN~ int a' dN~] = tau
  int a a' dnu — for all RANDOM a, a' : Omega -> L^2(nu) square-integrable and strongly
  F_{t_i}-measurable. gridJump is the genuine compensated integral of the predictable integrand
  a 1_(t_i, t_{i+1}] (L^2 extension of 1_B int u dN~; gridJump_indicator_ae_eq), valid for
  sigma-finite nu / infinite activity.
- Vector-valued a, a' of "compatible dimensions" are handled coordinatewise (scalar L^2(nu)
  profiles), which is equivalent for the matrix identities.
- Witness unneeded beyond the setting (LevyDriver.exists).
Verdict: faithful (scalar coordinatewise form of the matrix identities is the only representation
choice, and it is an exact equivalence; I record it as faithful).
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:06:50Z): none
