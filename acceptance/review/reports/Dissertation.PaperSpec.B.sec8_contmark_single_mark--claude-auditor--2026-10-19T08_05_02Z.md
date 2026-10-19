### B:ssec:contmark: Dissertation.PaperSpec.B.sec8_contmark_single_mark
Pins: manuscript B None; project 6efd2a07b85a65093cd1b04064154b61a877b18a; hash ed839d34f480cba15917f3d8c4804e68 (pl-fp-v1:d961e1ac299827441d6bbd6e7fce4398402814ed930ceefc1ad0c523c256a744)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T08:05:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T07:41:48Z):
Reading (locked before any Lean is shown) -- spec:Dissertation.PaperSpec.B.sec8_contmark_single_mark

Paper passage: body.tex §8.1.4 (ssec:contmark), lines ~1376-1381: "Besides perturbing along chi,
we perturb along a basis direction orthogonal to it. Such an off-profile error changes the shape of
U_i(e) while leaving its component along the exact profile intact, so it is a pure mark-shape error
and cannot arise in a single-mark model."  "Single mark" = Table B:tab:setup, intensity nu(E)=1
(single mark): nu = nu(E) * delta_{e0}, one atom. Standing setting §2: (E, cal E, nu) sigma-finite,
countably generated; jump integrands U_i take values in L^2(nu; R^m) (scalar m = 1 in the
benchmarks of §8.1, where U_i(e) = A h0/(1+b1 A) chi(e)).

What a faithful formal statement must contain:
* Setting: a measurable mark space E (measurable singletons or at least {e0} measurable is
  harmless), a point e0 in E, an intensity c = nu(E) with 0 < c < infinity (the paper's single
  mark has c = 1; allowing any finite positive c is the clause's "nu = nu(E) delta_e0" and is
  fine, broader than c = 1 only harmlessly), nu = c * delta_{e0}.
* A profile chi : E -> R that is nonzero in L^2(nu), i.e. chi(e0) /= 0 (equivalently
  ||chi||_{L^2(nu)} > 0). It must be an arbitrary such profile (the paper's chi, or the exact
  profile of U_i, is any nonzero direction), not a specific one only.
* Conclusion (a): every jump integrand g in L^2(nu) (scalar; or R^m-valued with a vector
  coefficient) is a multiple of chi in L^2(nu): exists a with g = a * chi nu-a.e. (equality in
  L^2(nu), i.e. at e0 only).
* Conclusion (b): every g in L^2(nu) orthogonal to chi in L^2(nu) (int g chi dnu = 0) is zero in
  L^2(nu) (g = 0 nu-a.e., i.e. ||g||_{L^2(nu)} = 0, i.e. g(e0) = 0). This is the formal content of
  "an off-profile error cannot arise".
* Quantifiers: for all E, e0, c in (0,inf), chi with chi(e0) /= 0, for all g. Orthogonality and
  equality must be in L^2(nu) (nu-a.e.), not pointwise everywhere on E (pointwise everywhere would be
  false: g may be anything off e0).
* Stating it on the deterministic Hilbert space L^2(nu) (omega-wise for random integrands U_i) is an
  acceptable representation; a random-integrand version would hold omega-wise.
* Hypotheses must be satisfiable (e.g. E = Unit or any E, chi = 1, c = 1).
* Edge cases to check: c = 0 or c = infinity would make L^2(nu) trivial (statement vacuous or
  degenerate) - these must be excluded or harmless; Lean's 'dirac' requires MeasurableSpace;
  if "orthogonal" were taken with a 0^{-1}=0 or ENNReal junk the claim could trivialise.
* The paper does claim this (prose claim at this revision).
Comparison (verdict recorded 2026-10-19T07:49:25Z):
Comparison -- spec:Dissertation.PaperSpec.B.sec8_contmark_single_mark
(Lean: Dissertation/PaperSpec/B/Sec8SingleMark.lean:32-36; witness and proof
Dissertation/Acceptance/B/Sec8SingleMark.lean)

Reading item by item:
* Setting, arbitrary measurable mark space E, point e0: present (`{E : Type v} [MeasurableSpace E]
  (e₀ : E)`), no measurable-singleton hypothesis needed (the proof uses only that a strongly
  measurable representative's level set {x | g x = g e0} is measurable, which holds always).
* nu = c delta_{e0} with c = nu(E) finite: `c : ENNReal`, `c ≠ ⊤`, measure `c • Measure.dirac e₀`.
  c = 0 is allowed: then L^2(nu) = {0}, the hypothesis `χ ≠ 0` cannot hold, so that case is
  vacuously true - harmless (the paper's single mark has c = nu(E) = 1 > 0).
* Profile chi nonzero in L^2(nu): `χ : Lp ℝ 2 (c • dirac e₀)`, `χ ≠ 0` (an Lp class; nonzero class
  = chi(e0) /= 0 when c > 0). Arbitrary profile: yes.
* (a) every g in L^2(nu) is a multiple of chi, equality in L^2(nu): `∃ r : ℝ, g = r • χ` in Lp,
  i.e. nu-a.e. Matches.
* (b) every g orthogonal to chi in L^2(nu) is zero in L^2(nu): `inner ℝ δ χ = 0 → δ = 0`, with the
  Lp inner product int delta chi dnu. Matches; no junk values (Lp inner product of genuine L^2
  elements).
* Quantifiers: all universal, in the right order. Scalar real-valued integrands (m = 1, as in all
  benchmarks of §8.1 where U_i(e) = A h0/(1 + b1 A) chi(e)); the statement is on the deterministic
  space L^2(nu), applying omega-wise to the random integrand U_i(omega, .).
* Witness `sec8_contmark_single_mark_hypotheses`: c = 1 (not ⊤) and the profile
  indicatorConstLp {0} 1 on the dirac at 0 in R is nonzero - the paper's instance (unit single-mark
  intensity, constant profile). Hypotheses can be met.
* The clause is claimed at this revision (body.tex 1376-1381 and 1359-1360).
Nothing narrower; slightly broader only in allowing c = 0 (vacuous). Verdict: faithful with
representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices, each harmless:
1. L^2(nu) is Mathlib's `Lp ℝ 2 (c • Measure.dirac e₀)` (a.e.-classes): equality and zero are nu-a.e.,
   exactly the paper's equality in L^2(nu).
2. Scalar (real-valued) integrands: the benchmarks of §8.1 to which the sentence refers are scalar
   (m = 1); the R^m-valued case follows componentwise.
3. A deterministic statement on L^2(nu): the jump integrands U_i(omega) and errors are L^2(nu)
   elements omega-wise, so the statement applies pointwise in omega.
4. The mass is `c : ENNReal` with `c ≠ ⊤`; c = 0 makes `χ ≠ 0` unsatisfiable (vacuous case), and every
   finite positive mass, in particular the paper's nu(E) = 1, is covered.
Disagreements with the author's review (shown 2026-10-19T08:04:49Z): Disagreement on the label only. The author records "broader" (every measurable mark space, mark,
finite mass and nonzero profile), with the printed sentence as the instance at mass 1. I record
"faithful with representation choices": the printed sentence "cannot arise in a single-mark model"
is itself a statement about single-mark models in general (any mark, any finite intensity nu(E)),
not only about the benchmarks' nu(E) = 1, so quantifying over every mass and mark is the printed
generality rather than a broadening; the only extensions are the vacuous c = 0 case and the
arbitrary measurable mark space, both harmless. On the substance (correspondence, the c = 0 case,
the witness) I agree with the author.
