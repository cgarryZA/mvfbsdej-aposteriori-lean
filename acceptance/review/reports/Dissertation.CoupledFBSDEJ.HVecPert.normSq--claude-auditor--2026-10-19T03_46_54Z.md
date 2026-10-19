### B:app:wp, B:lem:contstep: Dissertation.CoupledFBSDEJ.HVecPert.normSq
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 04d2c43cbdf4639d9a0254435e3a515d (pl-fp-v1:aea7e4ef7faa70c6a7c3e98b685c5d8f94fd9c57a5d3601014ab6e98bdcd1a20)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:46:54Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:33:37Z):
READING (locked before Lean) -- def:Dissertation.CoupledFBSDEJ.HVecPert.normSq
Paper notion: the squared source norm of App. A.3(iii),
  ||s||_src^2 = sum_{i=0}^{N-1} tau E[ |chi_i|^2 + |gamma_i|_F^2 + ||eta_i||_{L^2(nu)}^2
                + |phi_i|^2 ] + E|zeta|^2,
i.e. the perturbation norm P_pi of Section 3.2 plus E|zeta|^2 (Prop. 3.5's right-hand side
without the initial-datum term). |.| Euclidean, |.|_F Frobenius, ||.||_{L^2(nu)} the
L^2(nu;R^n) norm; tau = T/N. A faithful definition is exactly this sum (index range 0..N-1,
weight tau on the interior terms, no weight on zeta). Edge cases: if expectations are Bochner
integrals they read 0 for non-integrable data (junk), harmless only where sources are
square-integrable; if lintegrals (ENNReal) they are +infinity there. A version omitting
zeta, or omitting eta, or weighting differently, is not the paper's src norm.
Comparison (verdict recorded 2026-10-19T03:45:42Z):
COMPARISON -- def:Dissertation.CoupledFBSDEJ.HVecPert.normSq (HGridVectorStabilityPert.lean:91)
Lean: normSq := Σ_{i : Fin N} D.τ * pnode i, pnode i = pχ i + pγ i + pφ i (= E|χ_i|² +
E[|γ_i|²_F + ‖η_i‖²_{L²(ν)}] + E|φ_i|² at the Lévy drivers).
My reading took normSq to be the App. A.3 source norm ‖s‖²_src = 𝒫 + E|ζ|² and said a version
omitting ζ "is not the paper's src norm". The Lean definition is the perturbation norm 𝒫 of
Section 3.2 (body.tex, before Prop. 3.5): 𝒫 = Σ_{i=0}^{N-1} τ E[|χ_i|² + |γ_i|²_F + ‖η_i‖²_{L²(ν)}
+ |φ_i|²] -- exactly that, with weight τ = D.τ (= T/N at the paper's drivers), index range
0..N-1, the paper's norms. Its docstring names 𝒫, and every use in this claim adds the terminal
term separately: lem_contstep's bound (s' - s).pζ + (s' - s).normSq and app_wp_linear_base's
s.pζ + s.normSq are E|ζ|² + 𝒫 = ‖s‖²_src. So the definition is the paper's 𝒫, and the src norm is
normSq + pζ at the use sites. Edge cases: all expectations are Bochner integrals of integrable
functions (the records carry MemLp 2), so no junk value. Verdict: faithful (to 𝒫).
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:45:52Z): none
