### B:sec2:progressive: Dissertation.WellPosedness.Existence.ProgTuple
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash f8659178ce7276550000000000000000 (pl-fp-v1:14a7d6b126973b9cb38cbc32eee59eee92ff2a98f1c260fddbb4875ba112dc50)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:53:16Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
# Reading: def:Dissertation.WellPosedness.Existence.ProgTuple
Paper notion (B §2.4, body.tex:223: "All coefficient evaluations along D_t are progressively
measurable"; §2.1-2.3 solution class: X, Y cadlag adapted, Z, U predictable): a tuple process
Theta = (X, Y, Z, U) with values in H = R^n x R^m x R^{m x d} x L^2(nu;R^m) that is progressively
measurable w.r.t. the standing filtration (F_t): for every t, the restriction to [0,t] x Omega is
B([0,t]) (x) F_t-measurable (component by component, equivalently as an H-valued map since H is a
separable product). A faithful Lean ProgTuple must be the structure/predicate "each of the four
component processes X, Y, Z, U is progressively measurable w.r.t. the given filtration" (with the
L^2(nu;R^m)-valued component's Borel sigma-algebra of the L^2 norm topology). It should not demand
more (e.g. cadlag paths, square integrability, predictability) since the clause it serves is
"Borel maps send progressive tuples to progressive processes"; if it does carry integrability
fields, the proposition using it is narrower unless they are harmless for the conclusion.
Time domain: [0,T] or R_{>=0}; progressive measurability on R_{>=0} restricted to the horizon is
fine.
Comparison (verdict recorded 2026-10-19T03:48:54Z):
# Comparison: def:Dissertation.WellPosedness.Existence.ProgTuple (WPZero.lean:66-90)
Lean fields: X_adapted, X_rightCont (every ω, every t ∈ ℝ), Y_adapted, Y_rightCont; Z_meas (joint),
Z_prog (LevyStochCalc progressive), Z_sq (E∫_0^T |Z|² < ∞); U_meas (joint in ω, s, e), U_prog
(marked progressive), U_sq (E∫_0^T∫_E |U|² dν < ∞). Coordinates are real processes indexed by ℝ.
- My reading: "each component progressively measurable; should not demand more (càdlàg paths,
  square integrability, predictability); if it carries integrability fields, the proposition using
  it is narrower unless harmless".
- ProgTuple demands right-continuous adapted X, Y (which implies progressive) and finite energy
  of Z, U; it is narrower than "every progressive tuple". It is the regularity class of the tuples
  along which the paper evaluates coefficients: every tuple of CWP Lemma A.1's class (càdlàg
  adapted X, Y; predictable Z, U with E∫‖Θ‖² < ∞), hence every tuple of S, is a ProgTuple, and
  ProgTuple drops the integrability of X, Y, the left limits and the predictability of Z, U. It
  is used only as the domain of the universally quantified measurability conclusion CoeffRegular
  (proved from JointBorel), where the excluded progressive tuples are outside the paper's scope
  (see sec2_progressive). Harmless.
- The L²(ν)-channel is given as a jointly measurable function of (ω, s, e) (lifted to L²(ν) by
  uLift in tupleAt), the paper's Fubini-isometry representative (CWP eq. fubiniiso).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. "Progressive tuple" is the regularity class X, Y adapted with right-continuous paths; Z, U
   jointly measurable, progressively measurable (marked for U), of finite energy on [0,T]. It
   contains every tuple of CWP Lemma A.1's class (càdlàg adapted X, Y; predictable,
   time-integrated square-integrable Z, U), hence all of S, which is the scope of the claims that
   use it; progressive tuples it excludes (non-right-continuous X/Y, infinite-energy Z/U) are
   outside that scope.
2. Components are coordinatewise real processes indexed by ℝ; U is a jointly measurable function
   of (ω, s, e) read in L²(ν) through uLift — the paper's representative convention.
3. Joint measurability of Z and U is listed as a field (redundant with progressive measurability).
Disagreements with the author's review (shown 2026-10-19T03:53:08Z): No disagreement with the description. Addition: the review should say why this class is adequate
for the paper's "progressive tuples": it is narrower than all progressively measurable tuples
(it requires right-continuous X, Y and finite-energy Z, U) but contains every tuple of
CWP Lemma A.1's class (càdlàg adapted X, Y; predictable, time-integrated square-integrable Z, U),
hence all of S — the tuples along which the paper evaluates coefficients.
