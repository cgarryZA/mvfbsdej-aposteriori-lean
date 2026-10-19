### B:sec2:progressive: Dissertation.PaperSpec.B.sec2_progressive
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba11ac3211646c24c86 (pl-fp-v1:a93f786672a35ef8b16f87b17ef13f7ffd7da93c054561fdf7f61847be101fa1)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:55:09Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
# Reading: spec:Dissertation.PaperSpec.B.sec2_progressive
Clause: "§2: Borel coefficient maps send progressive tuples to progressive b, sigma and f processes."
Paper (body.tex:223, §2.4): "All coefficient evaluations along D_t are progressively measurable";
§2.3: b, sigma, f (and h, g) are deterministic jointly Borel maps of (t, theta, mu).
A faithful statement:
 Setting: a filtered probability space (standing basis, or any - broader and fine); H with Borel
 sigma-algebra; P_2(H) with Borel (W_2) sigma-algebra; values R^n, R^{n x d}, R^m with Borel.
 Hypotheses: b, sigma, f jointly Borel on [0,T] x H x P_2(H) (the standing regularity); a tuple
 process Theta = (X, Y, Z, U) progressively measurable w.r.t. (F_t); a Borel law flow
 mu: [0,T] -> P_2(H) (deterministic; need not be the law of Theta).
 Conclusion: each of (t, omega) |-> b(t, Theta_t(omega), mu_t), sigma(...), f(...) is progressively
 measurable on the horizon [0,T] (restriction to [0,t] x Omega is B[0,t] (x) F_t measurable for each
 t <= T).
 All three conclusions (b, sigma and f) must be present; h is the separate predictable clause.
 Also implied (and covered): at fixed t the evaluation psi(t, Theta_t, mu_t) is F_t-measurable.
 No further hypotheses (Lipschitz, integrability, law consistency) should be imposed; if imposed
 they make it narrower.
 Witness: coefficients jointly Borel (e.g. a linear benchmark) and a progressive tuple (constants).
Paper claims this at the revision: yes (§2.4).
Comparison (verdict recorded 2026-10-19T03:47:58Z):
# Comparison: spec:Dissertation.PaperSpec.B.sec2_progressive (Sec2Progressive.lean:30-36)
Lean: ∀ Ω, ℱ (ℝ-indexed filtration), P probability, (E, ν) σ-finite countably generated, n m d T,
C : Coeffs ν n m d, JointBorel T C → CoeffRegular ℱ P T C, where (WPZero.lean:98-102)
CoeffRegular = ∀ (X, Y, Z, U) coordinate processes, ProgTuple ℱ P ν T X Y Z U →
  ∃ γ, CrossEval ℱ P T C X Y Z U γ, and CrossEval (CrossEval.lean) asserts: the drift, diffusion
  and driver processes (s, ω) ↦ 1_{[0,T]}(s) ψ(s, Θ_s(ω), Law(Θ_s)) (driftProc etc., Solves.lean)
  are jointly measurable and progressively measurable (LevyStochCalc ProgressivelyMeasurable: for
  each t the time-truncated map is ℱ_t ⊗ Borel strongly measurable), and γ is a jointly measurable,
  marked-progressive representative of h(s, Θ_s, ·, Law Θ_s) in L²(ν) for a.e. s, a.s.
Item by item vs. my reading:
- Hypothesis "b, σ, f jointly Borel": JointBorel T C (Borel on Icc 0 T × H × P₂(H), P₂(H) with the
  Borel σ-algebra of the Hilbert-norm W₂). Matches (it also asks h, g Borel: standing).
- Conclusion "progressive b, σ, f processes": b_prog, σ_prog, f_prog of CrossEval, on [0,T] with 0
  outside. Matches; joint measurability and the jump representative γ are extra conclusions
  (stronger, harmless; the predictable-jump claim is the separate clause sec2_predictable_jump).
- Law argument: the tuple's own law at each time, lawP2 P Θ_s (the D_t diagonal convention:
  "evaluations along D_t"), not an arbitrary Borel flow as I allowed. This is the paper's case:
  B §2.2 and CWP (2.5) evaluate along the tuple's law flow μ_s (Borel representative of Law Θ_s,
  CWP Lemma A.1). The Lean uses the actual law at every s (Dirac 0 junk where Θ_s ∉ L², a null set
  of times for the tuples of the paper), which is a legitimate choice of the a.e.-unique
  representative once it is Borel — so the Lean conclusion yields the paper's.
- Tuple class: my reading asked for "progressively measurable tuples, no further hypotheses".
  ProgTuple (WPZero.lean:66-90) asks X, Y adapted with right-continuous paths (every ω, t), Z, U
  jointly measurable, progressive (marked for U) and of finite energy on [0,T]. It is narrower than
  "every progressive tuple" (a progressive tuple with a non-right-continuous X or with
  E∫|Z|² = ∞ is excluded). Resolution: the printed sentence (body.tex:223) evaluates along the
  model's tuples, whose law flows are the Borel flows of [CWP, Lemma A.1] (body.tex:155-160); the
  companion paper's (2.5) (CWP 02-model-assumptions.tex:120-130) is stated with those
  representatives, i.e. for tuples of Lemma A.1's class: X, Y càdlàg adapted, Z, U predictable,
  E∫(|X|²+|Y|²+|Z|²+‖U‖²) < ∞. Every such tuple (in particular every tuple of S) is a ProgTuple
  (càdlàg ⇒ right-continuous; predictable ⇒ progressive and jointly measurable; finite energy).
  So the Lean covers the printed scope, and is broader than it in X, Y (no integrability, no left
  limits) and Z, U (progressive instead of predictable). The excluded tuples are outside the
  printed claim's scope.
- Filtration/probability space: arbitrary (broader; fine).
- Witness sec4_hypotheses: exhibits JointBorel 1 C for the reported benchmark (the only hypothesis).
- The paper claims it at the revision: yes (§2.4, first half of the sentence).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. The tuple class is ProgTuple (X, Y adapted with right-continuous paths; Z, U jointly measurable,
   progressive — marked for U — and of finite energy on [0,T]) rather than "every progressively
   measurable tuple". It contains every tuple of the class on which the printed claim is made (the
   model's tuples, whose law flows are those of [CWP, Lemma A.1]: X, Y càdlàg adapted, Z, U
   predictable, time-integrated square integrable; in particular all of S). Progressive tuples it
   excludes (non-right-continuous X/Y, infinite-energy Z/U) lie outside that scope.
2. The law argument is the tuple's actual law lawP2 P Θ_s at every s (D_t diagonal), not the Borel
   representative of Lemma A.1; the Lean proves the evaluation along the actual flow progressive,
   so the actual flow serves as the representative and the paper's claim follows.
3. Processes are on ℝ with the [0,T] indicator; any ℝ-indexed filtration; the conclusion also
   gives joint measurability and a marked-progressive L²(ν)-representative of the jump coefficient
   (extra; the predictable jump clause is separate).
Disagreements with the author's review (shown 2026-10-19T03:55:02Z): Disagreement on one point of the correspondence. The author says the property is "stated for every
progressive tuple"; it is not: CoeffRegular quantifies over ProgTuple, which requires X, Y adapted
with right-continuous paths and Z, U of finite energy on [0,T] (besides progressive measurability),
so a progressively measurable tuple with a non-right-continuous X or Y, or with E∫|Z|² = ∞, is not
covered. I still judge the proposition adequate (verdict "faithful with representation choices"),
because the printed claim concerns the model's tuples, whose law flows are those of
[CWP, Lemma A.1] (B §2.2), i.e. X, Y càdlàg adapted and Z, U predictable with time-integrated
square integrability — all ProgTuples. The review should state this restriction and its
justification, and that the law argument is the actual law lawP2 P Θ_s rather than Lemma A.1's
Borel representative.
