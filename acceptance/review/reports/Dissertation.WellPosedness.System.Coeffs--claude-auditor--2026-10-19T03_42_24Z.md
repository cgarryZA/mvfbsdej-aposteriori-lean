### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:integ, B:ass:lip, B:ass:mono, B:ass:offdiag, B:ass:reg, B:conv:nodewise, B:cor:uniq, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:mvfbsdej, B:eq:pbwd, B:eq:pfwd, B:eq:training-backward-bound, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:progressive, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:contres, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.System.Coeffs
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash fd49e3c7112f41550000000000000000 (pl-fp-v1:f3fdc81bc5c1853ac71563aa1d0b8a132fa576dd15014de49d59d610935378cd)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:24Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:52Z):
Reading for def:Dissertation.WellPosedness.System.Coeffs (locked before any Lean is seen)

Paper notion (body.tex §2.3, l.168-191): the five coefficients
   b : [0,T] x H x P_2(H) -> R^n,
   sigma : [0,T] x H x P_2(H) -> R^{n x d},
   h : [0,T] x H x P_2(H) -> L^2(nu; R^n), read through the representative
       h(t,theta,mu)(e) = h(t,theta,e,mu),
   f : [0,T] x H x P_2(H) -> R^m,
   g : R^n x P_2(R^n) -> R^m,
with H := R^n x R^m x R^{m x d} x L^2(nu; R^m) (Hilbert product; Frobenius norm on matrices,
L^2(nu) norm on the jump component), all DETERMINISTIC jointly Borel functions; randomness
enters only through inputs. The state-law case is recovered by restricting the law argument
to Law(X).

A faithful Lean structure "Coeffs" must have exactly these data:
- fields b, sigma, h, f with arguments (time, point of H, law on H) and g with arguments
  (point of R^n, law on R^n), deterministic (no omega argument);
- target types: R^n, n x d real matrices (with Frobenius norm when norms are taken),
  R^n-valued jump coefficient (either an L^2(nu;R^n) element, or a pointwise function of the
  mark e; the pointwise representative is the paper's own reading, and then L^2(nu)-membership
  of h(t,theta,.,mu) is a hypothesis/assumption, not part of the type), R^m, R^m;
- law argument: probability measures on H (P_2 restriction can be represented by allowing
  all measures/probability measures and imposing conditions only along diagonal inputs;
  that is a harmless broadening of the domain since only values at laws of L^2 tuples are
  used); the law argument of g a measure on R^n;
- time: R or [0,T] (values outside [0,T] irrelevant);
- joint Borel measurability may be a field or a separate hypothesis (Assumption-level);
  it is not part of the paper's type signature, so either is acceptable provided the
  propositions require it where the paper uses it.
Dimensions n, m, d and the mark space (E, nu) are parameters.
Comparison (verdict recorded 2026-10-19T03:41:12Z):
Comparison for def:Dissertation.WellPosedness.System.Coeffs (System/Coefficients.lean:73-87)

Lean structure Coeffs ν n m d with fields
  b : ℝ → TupleH → P2 TupleH → ℝⁿ,  σ : ℝ → TupleH → P2 TupleH → EuclideanSpace ℝ (Fin n × Fin d),
  h : ℝ → TupleH → P2 TupleH → L²(ν; ℝⁿ),  f : ℝ → TupleH → P2 TupleH → ℝᵐ,
  g : ℝⁿ → P2 ℝⁿ → ℝᵐ.

Against the reading:
- Exactly five deterministic data (no ω), with the paper's argument lists (time, point of H,
  law on H; and point of ℝⁿ, law on ℝⁿ for g). ✓ Targets: ℝⁿ ✓; ℝ^{n×d} as the Euclidean space
  on index pairs, whose norm is the Frobenius norm ✓; L²(ν;ℝⁿ) (forward dimension n) ✓; ℝᵐ ✓;
  ℝᵐ ✓.
- Law arguments: P2(TupleH) (probability measures with finite second moment) and P2(ℝⁿ): the
  paper's P_2(H) and P_2(ℝⁿ). The finite-second-moment set is the same under the max norm used
  on TupleH (equivalent to the Hilbert norm). ✓
- Time over ℝ (only [0,T] enters). ✓
- h is L²(ν)-valued (an a.e.-class), the paper's displayed type; the paper's pointwise reading
  h(t,θ,e,μ) is a representative of that class. ✓
- Joint Borel measurability is not a field; per the module docstring it is a condition of the
  solution predicate. The type is thus broader than "jointly Borel" coefficients; my reading
  accepted either placement provided propositions impose it where the paper uses it (a
  proposition-level check).
- The coefficient norms and W₂ are those of TupleH (max norm) — a choice of TupleH, reviewed
  there.
- No extra structural hypotheses (Lipschitz/monotonicity) baked in. ✓
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) time ranges over ℝ, of which only [0,T] enters; (2) ℝ^{n×d} is the
Euclidean space on Fin n × Fin d, whose norm is the Frobenius norm; (3) h takes values in the
a.e.-classes L²(ν;ℝⁿ), the paper's displayed type, its pointwise reading h(t,θ,e,μ) being a
representative; (4) joint Borel measurability is not a field — the docstring places it in the
solution predicate — so the type admits all maps of the right signature, and each proposition
must carry measurability where the paper uses it; (5) the law arguments are P2 of the max-norm
tuple space, the same set of laws as P_2(H).
Disagreements with the author's review (shown 2026-10-19T03:41:21Z): No substantive disagreement. The author's excerpt shown for this unit is empty (a marker
reference only), so it records no reading of its own to compare with. My review records the
following, which the shown excerpt does not: joint Borel measurability of the coefficients is not part of Coeffs (the module docstring places it in the solution predicate), so each proposition must carry it where the paper uses it; h is L²(ν;ℝⁿ)-class valued; time over ℝ; laws in P2 of the max-norm tuple space.
