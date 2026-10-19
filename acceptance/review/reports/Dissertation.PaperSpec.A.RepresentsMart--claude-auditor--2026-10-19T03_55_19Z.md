### B:sec2:prp-enlargement: Dissertation.PaperSpec.A.RepresentsMart
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 596b7f79cacb7e809185e74555b5b132 (pl-fp-v1:e30de72ac8a27801bd31bf3c85307bcd5450f9be2a67574f3317fc8db9348677)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:55:19Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:40Z):
Reading of def:Dissertation.PaperSpec.A.RepresentsMart
Paper notion (used in §2.1, "Brownian–Poisson predictable representation property"): a
square-integrable martingale M is represented by a pair (Z, U) when
  M_t = M_0 + ∫_0^t Z_s dW_s + ∫_0^t ∫_E U_s(e) Ñ(ds, de)   a.s., for every t in [0,T]
(or at least at the terminal time, which for martingales is equivalent), with Z predictable,
E ∫_0^T |Z|^2 dt < ∞, U predictable (P ⊗ Ɛ-measurable), E ∫_0^T ∫_E |U|^2 nu(de) dt < ∞, the
integrals being the Itô and compensated-Poisson stochastic integrals.
A faithful Lean definition: a predicate RepresentsMart M Z U (relative to the filtration, W and
Ñ) stating the a.s. identity M_t = M_0 + (Itô integral of Z)_t + (compensated Poisson integral of
U)_t for all t in [0,T] (a.e. in omega), with Z, U in the right integrand classes (predictable
w.r.t. the relevant filtration, square-integrable). The M_0 term: for the enlarged filtration
M_0 is F_0-measurable, not a constant; a definition forcing M_0 = E M constant would be the
unenlarged PRP only. The stochastic integrals must be the genuine ones (library definitions), and
predictability must be w.r.t. the filtration in question (enlarged one for the enlarged PRP).
Comparison (verdict recorded 2026-10-19T03:44:07Z):
Comparison: def:Dissertation.PaperSpec.A.RepresentsMart (PaperSpec/A/Sec2Basics.lean:52-74)

Lean: RepresentsMart D h𝒢₀ hind₀ T M Z U :⇔ Z (each coordinate j < d) is predictable for
enlJoint 𝒢₀ D h𝒢₀, vanishes off [0,T] and has finite energy E∫_0^T |Z^j|² ds; U is marked-
predictable (P ⊗ ℰ-measurable on Ω × ℝ × E w.r.t. the enlarged filtration), vanishes off [0,T], has
finite marked energy E∫_0^T∫ U² dν ds; and ∀ t ∈ [0,T], M_t = M_0 + ∫_0^t Z dW + ∫_0^t∫ U dÑ a.s.,
with the library's multidimensional Itô integral (Σ_j ∫ Z^j dW^j) and compensated-Poisson integral
over the enlarged filtration.
Against my reading: the a.s. identity for every t ∈ [0,T] ✓; Z, U in the right classes
(predictable for the filtration in question — the enlarged one — and square-integrable) ✓; M_0 is
the process's own time-0 value (F_0-measurable, not forced constant) ✓; genuine library integrals ✓.
Representation choices: (i) real-valued M with Z ∈ ℝ^{1×d} and real U (vector martingales
componentwise, as the paper's m-dimensional use requires); (ii) Z, U required to vanish off
[0,T] — a normalisation: multiplying by the deterministic predictable 1_{[0,T]} changes no
integral over [0,t] ⊂ [0,T], so any representing pair yields one of this form; (iii) the time
index is ℝ (only [0,T] matters).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (i) M is real-valued, Z ∈ ℝ^{1×d}, U real marked: the m-dimensional case is componentwise.
(ii) Z and U are normalised to vanish off [0,T]; multiplying any representing pair by the
deterministic (hence predictable) indicator of [0,T] changes no integral over [0,t] ⊂ [0,T], so the
normalisation loses no representation. (iii) Time is indexed by ℝ; only [0,T] is used. The
integrability classes (predictable for the enlarged filtration, finite energies) and the a.s.
identity at every t ∈ [0,T] are the paper's.
Disagreements with the author's review (shown 2026-10-19T03:55:10Z): The author's review shown for this definition is empty (definitions.md:240 yields no text), so it
records none of the definition's content. My review records it as faithful with representation
choices: real-valued M with Z ∈ ℝ^{1×d} and real U (vector case componentwise); Z, U normalised to
vanish off [0,T] (harmless, multiplying by the deterministic predictable 1_{[0,T]}); predictability
and finite energies w.r.t. the enlarged filtration; the a.s. identity at every t ∈ [0,T] with the
library's Itô and compensated-Poisson integrals. No disagreement on the mathematics, only that the
author review gives nothing to compare.
