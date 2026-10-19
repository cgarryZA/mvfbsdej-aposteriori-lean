### B:ass:offdiag, B:conv:nodewise, B:rem:fulllaw-dissipation, B:ssec:fulllaw-setup: Dissertation.Aposteriori.markIntegral
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 1c33f283069e517ef354a63a87746899 (pl-fp-v1:3ff97cbd9c10fc022babca396229fa9865b43304e4ab1a9f67ea2d0dd008c661)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:53Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:57Z):
Reading for def:Dissertation.Aposteriori.markIntegral

Paper notion: the mark integral int_E u(e) nu(de) of a jump integrand u in L^2(nu; R) (scalar),
appearing in the full-tuple statistic lU E int_E U_t dnu (§8.1.2) and in the U-row of the 4x4
dissipation matrix (Remark D.3: factors nu(E) "arise from the L^2(nu) pairing in the U-channel").
A faithful Lean definition: for u an element of L^2(nu) (a.e.-class), the Bochner integral
int u dnu (well defined on classes). For nu finite (here nu(E)=1, single mark) L^2(nu) is
contained in L^1(nu) so this is a genuine, continuous linear functional with
|int u dnu| <= sqrt(nu(E)) ||u||_{L^2(nu)}. For sigma-finite infinite nu and u not in L^1,
Lean's integral returns the junk value 0, which does not match a paper notion -- but the paper
uses the mark integral only for the finite single-mark benchmark, so the junk is harmless there
provided the consumers assume nu finite. Vector-valued version (R^m) would integrate
componentwise. Must not be: evaluation of u at a point, an integral against a different
measure, or the L^2-norm.
Comparison (verdict recorded 2026-10-19T03:36:30Z):
Comparison for def:Dissertation.Aposteriori.markIntegral
(Lean: Dissertation/Aposteriori/BenchmarkFullTuple.lean:92-103)

Lean: for nu a finite measure ([IsFiniteMeasure nu]) and F a real Hilbert space, the continuous
linear map Lp F 2 nu ->L[R] F, u |-> int e, u e dnu (Bochner integral of a representative;
well defined on classes since the integral is a.e.-invariant), with norm bound
sqrt(nu(E)) (norm_integral_Lp_le).
Against the reading: exactly the mark integral int_E u dnu on L^2(nu). Finiteness of nu is a
typeclass precondition, so L^2(nu) is inside L^1(nu) (used in map_add': memLp 2 ->
integrable) and the Bochner integral never falls on its junk value 0 for non-integrable u; the
sigma-finite infinite case, where the paper never uses a mark integral, is excluded by the type.
The paper's single-mark benchmark (nu(E)=1) is an instance. Vector-valued F covers the
componentwise integral. Not a point evaluation, not a norm. OK.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:43:47Z): none
