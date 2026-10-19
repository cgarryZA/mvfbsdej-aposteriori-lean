### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:offdiag, B:conv:nodewise, B:cor:uniq, B:eq:intro-equiv, B:intro:equiv, B:lem:contstep, B:prop:pert, B:prop:wp-exist, B:rem:finiteinf, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:ssec:lqinv, B:ssec:nonlinear-mean, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:discrete, B:thm:rel, B:thm:wp: Dissertation.Aposteriori.Spec.Convention31.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 753bf09c966247fd0000000000000000 (pl-fp-v1:b84f6533ccb81ab98f2865e5703f8e9e62c380587164ce0fbcd1dd985c3cdbc7)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:58Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:18Z):
Reading of def:Dissertation.Aposteriori.Spec.Convention31.mk (constructor; its arguments are the fields of Convention31)
Paper notion: Convention 3.1 (B:conv:nodewise), "Coefficient representatives at grid nodes": the
Euler scheme evaluates the fixed pointwise Borel maps b, sigma, h, f at the nodes t_i = i tau
(tau = T/N); since the a.e.-t conditions of Ass 2.3 and 2.5 need not hold on the (null) grid, the
discrete results REQUIRE that the fixed representative satisfies "the relevant inequalities at
every grid node, with constants uniform in the grid".
The relevant inequalities are the INTERIOR ones (time-dependent): the interior Lipschitz bound of
Ass 2.3 (for all pairs (Theta,mu),(Theta',mu') in D_{t_i}, a.s.
|db|+|dsigma|_F+||dh||+|df| <= L(|dX|+|dY|+|dZ|_F+||dU||+W_2(mu,mu'))) and the interior
monotonicity inequality of Ass 2.5 (for all pairs in D_{t_i},
E[<db,G^T dY>+<dsigma,G^T dZ>_F+<-df,G dX>+int<dh(e),G^T dU(e)>nu(de)]
<= -beta1 E[|G^T dY|^2+|G^T dZ|_F^2+||G^T dU||^2] - beta2 E|G dX|^2).
The terminal conditions on g have no time variable and need nothing.
"Constants uniform in the grid": the same L, beta1, beta2 for every N (they are those of the
standing assumptions, or a hat-L chosen once as in Remark 3.2); the grid nodes are those of every
grid used (the theorem is for all tau < tau_0), so a faithful predicate either quantifies over all
N >= 1 and all nodes, or is parametrised by N with constants that are fixed outside the
quantifier over N in the propositions.
Nodes: the scheme uses t_i, i = 0..N-1 (Remark 3.2: "evaluated only at t_i <= t_{N-1} < T"), so
"every grid node" can be read as i < N; requiring also t_N = T is a slightly stronger hypothesis
(narrower in the propositions) but the paper's text "every grid node" literally allows it. The
filtration at the node: D_{t_i} uses F_{t_i}-measurable inputs (at t_0 = 0, F_0-measurable inputs
-- F_0 is the initial sigma-algebra, possibly trivial); requiring the inequality for inputs that
are only F-measurable would be a stronger (narrower) hypothesis at t_0.
Faithful Lean: a Prop / structure with these two nodewise interior conditions, using the same
constants as Ass 2.3/2.5 (or explicitly given ones), at t = i*T/N for the relevant i.
For the constructor: its arguments must be exactly the fields above; it adds nothing.
Comparison (verdict recorded 2026-10-19T03:41:15Z):
Unit: Convention31.mk, the constructor: arguments exactly the two fields (∀ i < N, LipInteriorAt at gridPt T N i; ∀ i < N, Mono27At at gridPt T N i). Same content as the structure:
Lean: structure Convention31 ℱ P T N G L β₁ β₂ C :=
  lipschitz : ∀ i < N, LipInteriorAt ℱ P (gridPt T N i) L C,
  monotone  : ∀ i < N, Mono27At ℱ P (gridPt T N i) G β₁ β₂ C,
with gridPt T N i = i * (T / N).
Against my reading:
- the relevant inequalities are the interior ones: interior Lipschitz bound of Ass 2.3 at a fixed
  time (LipInteriorAt: all pairs of D_t, a.s., four channel norms + Hilbert W₂) and interior (2.7)
  at a fixed time (Mono27At: all pairs of D_t, expectation, with integrability of the pairing) --
  yes; no terminal condition -- yes (g has no time).
- nodes t_i = iT/N, i < N, i.e. t_0..t_{N-1}, the nodes at which the scheme evaluates the
  coefficients (Remark 3.2: T does not arise) -- the reading I gave as the faithful one; not
  requiring t_N avoids the stronger reading.
- inputs at a node are F_{t_i}-measurable (diagonalInputs at ℱ (t_i)); at t_0 = 0 they are
  F_0-measurable, as in the paper -- yes (no strengthening to F-measurable inputs).
- uniformity in the grid: the predicate is for one N with the constants as parameters; the
  propositions quantify ∀ N with constants fixed before N (e.g. app_inventory_admissible:
  ∀ N, Convention31 ℱ P T N 1 L 0 (min Q Qbar) C; rem_joint_admiss likewise), which is the paper's
  "constants uniform in the grid".
- constants: parameters, not forced equal to those of Ass 2.3/2.5; the paper's Remark 3.2 allows
  an enlarged L̂ at the nodes, so leaving them free is the paper's latitude; each proposition fixes
  them.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. One grid per predicate (parameter N); "uniform in the grid" is realised by the propositions
   quantifying ∀ N with the constants chosen before N. Harmless provided each proposition does so
   (the ones I saw do: app_inventory_admissible, rem_joint_admiss).
2. Nodes i < N (t_0..t_{N-1}): the nodes where the scheme evaluates b, σ, h, f; the paper's
   Remark 3.2 says T does not arise. Not requiring the condition at T is the weaker, correct
   hypothesis.
3. The node constants (L, β₁, β₂, G) are parameters, not tied to those of Assumptions 2.3/2.5:
   the convention does not fix them, and Remark 3.2 replaces L by L̂ at the nodes; propositions
   pick them explicitly.
4. Mono27At requires the pairing to be integrable at each node pair: the paper's expectation
   presupposes it, and under the Lipschitz bound at the node with L² inputs it holds anyway.
Disagreements with the author's review (shown 2026-10-19T03:44:01Z): No disagreement on the verdict (the definition says what Convention 3.1 says, with i < N and
F_{t_i}-measurable inputs). One point of tension to record: the author's review says "the constants
at the nodes are theirs (L, and G, beta1, beta2)", i.e. those of Assumptions 2.3 and 2.5, while the
module docstring of Aposteriori/Spec/Convention31.lean says the node constants are "parameters of
Convention31, not tied to those of Assumptions 2.3 and 2.5". As a definition Convention31 only takes
them as parameters; which constants are passed is decided by each proposition (I checked
app_inventory_admissible and rem_joint_admiss, which pass the same constants as their
Assumption23/25 and quantify ∀ N after fixing them). The two texts should be made consistent; the
review's reading (one set of constants for the a.e. conditions and the nodes) is the one I would
expect each discrete proposition to follow.
