### B:abstract, B:app:wp, B:cor:uniq, B:def:Dpi, B:def:incr-adm, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:eq:mvfbsdej, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:kw, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:prp-enlargement, B:sec2:rsz-reduction, B:sec3:kw-unique, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:contres, B:sec:deepsolver, B:sec:scheme, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: LevyStochCalc.Poisson.PoissonRandomMeasure
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 351b24f2cb8b3f890000000000000000 (pl-fp-v1:0fb613dcd4f42e6dccefe749bfbc81f2574c58d46c6abef9b66cb7ea4da3a8d4)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:27Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:55Z):
Reading for def:LevyStochCalc.Poisson.PoissonRandomMeasure (locked before any Lean is seen)

Paper notion (body.tex l.132-136): a Poisson random measure N(dt,de) on [0,T] x E with
intensity measure dt nu(de) (nu sigma-finite); compensated measure Ntilde = N - dt nu.
Standard definition: a random counting measure N(omega) on the product space such that
(i) for each measurable B, omega |-> N(omega)(B) is measurable (N u {inf}-valued);
(ii) for B with lambda(B) < infty, N(B) ~ Poisson(lambda(B)) (lambda = Leb (x) nu);
(iii) for pairwise disjoint measurable B_1..B_k, N(B_1),...,N(B_k) are independent;
(N(B) = infinity a.s. when lambda(B) = infinity follows from sigma-finiteness).

A faithful Lean structure must encode: a random measure N : Omega -> Measure (S) (each N(omega)
a genuine countably additive measure; integer/N-valued on sets, at least a.s.), with
intensity lambda (a parameter measure on S, here Leb (x) nu on time x E), satisfying (i)-(iii)
(Poisson marginals with mean lambda(B) on finite-intensity sets, and independence on
disjoint sets — mutual, for every finite family, not just pairwise). Variants: requiring
(ii) for all B (with Poisson(infinity) = delta_infty) is fine; requiring only (ii) on a
generating ring/semiring of sets is fine if combined with countable additivity. If the
Lean structure is generic in the intensity, the LevyDriver must instantiate it with
Leb (x) nu. Missing independence or missing measure property = broader (wrong).
Comparison (verdict recorded 2026-10-19T03:41:14Z):
Comparison for def:LevyStochCalc.Poisson.PoissonRandomMeasure (Poisson/RandomMeasure.lean:71-149)

Lean fields: N : Ω → Measure (ℝ × E) (each N ω a countably additive measure);
measurable_eval (ω ↦ N ω B measurable for measurable B); integer_valued (finite intensity ⇒
a.s. ℕ-valued); infinite_at_infinite_intensity (intensity ⊤ ⇒ a.s. ⊤); poisson_law (finite
intensity ⇒ Law N(B) = Poisson(λ(B))); independent_disjoint (every countable pairwise-disjoint
measurable family has mutually independent counts, iIndepFun); joint_past_future_independent
(σ(N(B) : B ⊆ (−∞,s] × E) ⊥ σ(N((s,t] × A)) for ν(A) < ∞). Intensity
λ = referenceIntensity ν = Leb|[0,∞) ⊗ ν, fixed (not generic).

Against the reading:
- (i) measurability ✓; (ii) Poisson marginals with mean λ(B) on finite-intensity sets ✓;
  (iii) mutual (not pairwise) independence on disjoint families, countable ones even ✓; the
  infinite-intensity convention ✓; N ω a genuine measure ✓. Intensity Leb ⊗ ν on time × E ✓
  (time ℝ with no mass on negative times; [0,T] obtained by restriction).
- joint_past_future_independent is implied by (ii)–(iii) (refine the past sets into atoms
  disjoint from (s,t] × A and use finite additivity of N ω), so it is a derived property that
  every PRM satisfies — it excludes none.
- Integer-valuedness is per set a.s., not simultaneous, and atomicity of N ω is not a field;
  the textbook "random counting measure" requirement is thus only partially encoded. This
  admits no other laws (all finite-dimensional distributions of counts are those of a PRM, and
  under countable generation of E a.s. integer-valuedness/atomicity is proved,
  Poisson/Atomic.lean); it only allows versions that misbehave on null sets — harmless for
  every distributional/L² use the paper makes.
- Existence: the library constructs one (exists_of_sigmaFinite), so the structure is not
  vacuous.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) N is a random measure on ℝ × E with intensity Leb|[0,∞) ⊗ ν (no mass
on negative times), the paper's [0,T] × E by restriction; (2) the counting-measure property is
encoded as a.s. ℕ-valuedness per finite-intensity set (plus a.s. ⊤ on infinite-intensity sets),
without simultaneous integer-valuedness or atomicity — this changes no joint law of counts and
only admits versions differing on null sets (atomicity is proved under countable generation of
E, the paper's setting); (3) independence is required for countable disjoint families, and the
past/future independence field is implied by it, so it excludes no PRM.
Disagreements with the author's review (shown 2026-10-19T03:41:23Z): No substantive disagreement. The author's excerpt shown for this unit is empty (a marker
reference only), so it records no reading of its own to compare with. My review records the
following, which the shown excerpt does not: integer-valuedness is per set a.s. and atomicity is not a field (no joint law is changed; atomicity is proved under countable generation); independence is required for countable disjoint families; the past/future field follows from those and excludes no PRM; the intensity Leb|[0,∞) ⊗ ν is fixed.
