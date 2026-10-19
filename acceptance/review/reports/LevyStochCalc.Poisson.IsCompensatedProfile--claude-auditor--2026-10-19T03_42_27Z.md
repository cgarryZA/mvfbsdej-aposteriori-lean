### B:abstract, B:app:wp, B:cor:uniq, B:def:Dpi, B:def:incr-adm, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:kw, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec3:kw-unique, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:sec:scheme, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: LevyStochCalc.Poisson.IsCompensatedProfile
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9612c1f8e6218bbc03021679f3cc3e42 (pl-fp-v1:6e67ea537f1a470c56cde787922c73af98e103a2da2bb7ab663d97a9d9f15d8e)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:27Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:55Z):
Reading for def:LevyStochCalc.Poisson.IsCompensatedProfile (locked before any Lean is seen)

Paper notion: the compensated Poisson integral over a cell (Definition 3.3, §8.1.5-8.1.6):
for an F_{t_i}-measurable square-integrable L^2(nu)-integrand a, int_E a Delta Ntilde_i where
Delta Ntilde_i(de) = Ntilde((t_i,t_{i+1}], de) = N((t_i,t_{i+1}], de) - tau nu(de). For
a in L^1 cap L^2(nu) this is int a dN((t_i,t_{i+1}] x .) - tau int a dnu; for general
a in L^2(nu) it is the L^2(P) limit (e.g. of the truncations to {|e| > eta} or of simple
functions); the identities: E_i[int a dNtilde] = 0, E_i[(int a dNtilde)(int a' dNtilde)^T]
= tau int a a'^T dnu, Brownian-Poisson orthogonality. The name "compensated profile"
suggests a predicate on a map a |-> I(a) (from integrands/profiles in L^2(nu) to random
variables) saying I is the compensated Poisson integral of N over a time interval.

A faithful Lean predicate must characterise exactly the compensated integral: I(1_A) =
N((s,t] x A) - (t-s) nu(A) a.s. for nu(A) < infty (with N the given PRM), I linear and
L^2-continuous (isometry E|I(a)|^2 = (t-s)||a||^2), hence determined by N on all of L^2(nu).
If instead the predicate only requires second-moment identities (centred, isometry,
orthogonality) without tying I to N, it is a weaker "has the compensated-Poisson second
moments" notion — broader than the paper's standing Poisson basis (it admits, e.g., the
covariance-completed Gaussian increments of §8.1.5); whether that is acceptable depends on
the propositions (the paper's theorems use only Definition 3.3's identities, plus PRP for the
continuous-time results). Record exactly which identities are required, for which class of
integrands (deterministic vs F_{t_i}-measurable), and conditional vs unconditional.
Comparison (verdict recorded 2026-10-19T03:41:14Z):
Comparison for def:LevyStochCalc.Poisson.IsCompensatedProfile (Poisson/CompensatedProfile.lean:136-143)

Lean: IsCompensatedProfile N f a b J :⇔ J strongly measurable ∧ J ∈ L²(P) ∧ for every sequence
G_n of simple mark profiles (finite sums Σ c_k 1_{B_k}, B_k disjoint, ν(B_k) < ∞) with
‖G_n − f‖_{L²(ν)} → 0, ‖stepIntegral(G_n) − J‖_{L²(P)} → 0, where
stepIntegral(G) ω = Σ_k c_k (N ω ((a,b] × B_k) − (Leb|[0,∞) ⊗ ν)((a,b] × B_k)).

Against the reading (J = ∫_E f ΔÑ over the step (a,b], tied to N):
- Tied to the given PRM N: for f = 1_A, ν(A) < ∞, the constant sequence forces
  J = N((a,b] × A) − (b−a)ν(A) a.s. (0 ≤ a ≤ b) ✓. Linearity and the isometry
  E|J|² = (b−a)‖f‖² follow from the simple-profile isometry and the limit (the file and its
  siblings prove them: CompensatedProfileMoments/Linear) ✓; so for f ∈ L²(ν) the predicate
  determines J uniquely up to a null set (ae_eq_of_tendsto_stepIntegral) and it exists
  (isCompensatedProfile_compensatedProfile) ✓. It is the L² extension the paper describes
  ("the L² limit of the compensated integrals"), not a weaker "has the second moments" notion —
  the risk named in the reading is absent: the covariance-completed Gaussian increments do NOT
  satisfy it (they are not limits of N's step integrals).
- Integrands: deterministic profiles f : E → ℝ (scalar); vector and F_{t_i}-measurable
  integrands are built from it elsewhere — as the reading asked, recorded: deterministic,
  unconditional L² limit.
- Edge cases: (i) if f admits no simple L²(ν) approximants (f ∉ L²(ν)), the ∀ is vacuous and
  every strongly measurable J ∈ L²(P) qualifies — a junk case outside the paper's L²(ν)
  integrands; (ii) strong measurability of J (not just a.e.) selects a measurable version,
  always available; (iii) for a < 0 the compensator is computed with Leb|[0,∞), consistently
  with N living on [0,∞), so the step (a,b] means (0,b]; for b ≤ a the step is empty and J = 0.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the compensated integral ∫_{(a,b]×E} f dÑ of a deterministic scalar
profile is characterised per pair (f, J) as the strongly measurable L²(P) limit of the
compensated step integrals of every simple-profile sequence converging to f in L²(ν), which for
f ∈ L²(ν) exists and is unique up to a null set and agrees with N((a,b]×A) − (b−a)ν(A) at
indicators — the paper's L² extension; (2) for f with no simple L²(ν) approximants (outside the
paper's integrands) the condition is vacuous and admits any square-integrable J; (3) J is
required strongly measurable, a choice of version; (4) steps reaching below 0 are compensated
with Lebesgue on [0, ∞), consistent with N living on [0, ∞).
Disagreements with the author's review (shown 2026-10-19T03:41:23Z): One disagreement, about the junk value only. The author writes that the compensated integral is
"such a limit when one exists ..., and 0 otherwise". For a profile f with no sequence of simple
profiles converging to it in L²(ν) (f ∉ L²(ν)), the defining ∀ in IsCompensatedProfile holds
vacuously. Then every strongly measurable square-integrable J satisfies the predicate, so the
`∃ J` branch of compensatedProfile is taken and its value is an unspecified chosen J (the Lean
docstring correctly says "unspecified"), not 0. The `else 0` branch is essentially unreachable.
This is harmless because the definition is never used off L²(ν) profiles, which the author also
says. The author's entry also does not mention that J is required to be strongly measurable (a
choice of version), which is a trivial point. No disagreement on the L²(ν) case.
