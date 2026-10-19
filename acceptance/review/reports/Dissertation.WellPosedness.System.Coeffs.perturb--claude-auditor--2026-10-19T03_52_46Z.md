### B:rem:nodewise: Dissertation.WellPosedness.System.Coeffs.perturb
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 4810e11e4c9f2ac6af25365b8feb2717 (pl-fp-v1:8c3ca7c34eaeb52b743765b5de1860c5cfb7200385a99437dc504a019a70d6b0)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:46Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
# Reading: def:Dissertation.WellPosedness.System.Coeffs.perturb
Paper notion (B, Remark 3.2): the coefficient modification "replace b at the single time T/2 by
b(T/2,theta,mu)+y|y|", i.e. an additive perturbation of a coefficient system by a given function.
(B §3.2 also uses perturbed schemes, but with per-step process data chi, gamma, eta, phi, zeta added
to the scheme, not to the coefficient maps; the remark is the use recorded for this unit.)
A faithful Coeffs.perturb (a general operation of the companion paper's coefficient record) must
produce the coefficient system whose components are the original ones plus the given perturbation
functions of the same type (t, theta, mu) -> value, component by component:
  b' = b + delta_b, sigma' = sigma + delta_sigma, h' = h + delta_h, f' = f + delta_f
(any subset; components with no perturbation unchanged), and g unchanged unless a terminal
perturbation is part of the operation. With the remark's data, only b is perturbed, by
1_{t=T/2} y|y|. Edge cases: the addition must be pointwise in (t, theta, mu) (for h, pointwise as
L^2(nu) elements); it must not alter time-free data silently; it must not rescale or re-sign.
Comparison (verdict recorded 2026-10-19T03:40:16Z):
# Comparison: def:Dissertation.WellPosedness.System.Coeffs.perturb (Robustness/Perturb.lean:56-62)
Lean: (C.perturb p).ψ t θ μ = C.ψ t θ μ + p.ψ t θ μ for ψ ∈ {b, σ, h, f}; g := C.g.
- My reading: additive, pointwise in (t, θ, μ), componentwise perturbation of the interior
  coefficients by functions of the same type; g unchanged; no rescaling. Matches. Perturbation
  data are packaged as a Coeffs record whose g is ignored; components with no perturbation are 0
  in p (as in yAbsYPerturbAt). For h the addition is in Lp (a.e. classes): the right notion.
- In the remark's use, p = yAbsYPerturbAt T gives b + 1_{t=T/2} y|y| with σ, h, f, g unchanged.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:52:35Z): The author's review shown for this definition (acceptance/review/definitions.md:227) is empty: it
records no reading of Coeffs.perturb, so there is nothing to agree or disagree with on the meaning.
My own reading: (C.perturb p) adds the interior coefficients of p to those of C pointwise in
(t, θ, μ) and keeps C's terminal function — the additive coefficient perturbation the paper uses
(Remark 3.2's b + 1_{t=T/2} y|y|; CWP Corollary 3.6). The missing review text should be supplied.
