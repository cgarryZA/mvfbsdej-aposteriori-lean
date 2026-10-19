### B:sec9:second-moments: Dissertation.PaperSpec.B.sec9_second_moments
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1bc8998ef7522cd77 (pl-fp-v1:49c4b0a66fac4f61b966b4590de8c6db6f7d4fa4d32363ba3b4b19b0da9bf553)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:57:35Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
Reading of spec:Dissertation.PaperSpec.B.sec9_second_moments
Clause: "through the isometry of Definition 3.3, the direct jump contributions to Epi and Dpi depend
only on the driver's second moments over the feature span".
Paper (§9.1.6, body.tex 1948-1952; cf. §8.1.5): the increment identities of Def. 3.3 include
E_i[∫ a dÑ_i] = 0 and E_i[(∫ a dÑ_i)(∫ a' dÑ_i)^T] = tau ∫ a a'^T dnu for F_{t_i}-measurable
L2(nu) integrands. For integrands in the feature span V_J, a driver (covariance-completed cutoff
increments, NIG increments) satisfying these identities on V_J gives the same direct jump
contributions to Epi (the ∫ h dÑ terms in C^X and ∫ U dÑ in C^Y) and Dpi.

A faithful formal statement must contain:
- Setting: a feature span V_J (finite-dim subspace of L2(nu)); jump drivers = random linear maps
  a |-> I(a) on V_J (per cell), F_{t_{i+1}}-measurable, satisfying the Def. 3.3 identities
  (conditional mean zero, conditional covariance tau <a, a'>_{L2(nu)}) for F_{t_i}-measurable
  V_J-valued integrands (and independence/orthogonality across cells, and with Brownian
  increments where needed).
- Conclusion: the direct jump contributions, i.e. second moments of the cumulative sums
  E|sum_{j<=i} I_j(a_j)|^2 (and the cross terms with the other per-step terms), equal
  sum_{j<=i} tau E||a_j||^2_{L2(nu)}: they depend only on (tau and) the second-moment
  (covariance) structure of the driver on V_J, so any two drivers with the same second moments
  give the same contributions. Dpi's jump contribution sum tau E||delta U||^2 does not involve the
  driver at all.
- A statement for a single cell and deterministic or F_{t_i}-measurable integrands is a
  reasonable reading; it must quantify over drivers (not fix the PRM), since the point is
  driver-independence given the second moments.
Comparison (verdict recorded 2026-10-19T03:49:54Z):
Comparison: spec:Dissertation.PaperSpec.B.sec9_second_moments (PaperSpec/B/Sec9SecondMoments.lean:34-47)

Lean: for every probability space, real Hilbert space H, N, and two grid drivers D, D' with the
same step τ and the same node filtration (each an isometric L² increment step per node:
‖I_i U‖² = τ‖U‖², values ℱ_{i+1}-measurable and orthogonal to L²(ℱ_i) — the Def. 3.3 isometry and
centring on the integrand space H), and adapted L² integrands U, V (U' = U as L² classes):
(a) ⟨I_i U_i, I_i V_i⟩ = τ⟨U_i, V_i⟩ (cross second moments); (b) for every set s of steps,
‖Σ_{i∈s} I_i U_i‖² = τ Σ_{i∈s} ‖U_i‖² and the D'-sum has the same second moment as the D-sum.
Against my reading:
- Drivers quantified abstractly, characterised only by their second-moment (isometry) and centring
  properties on the integrand space; taking H = the feature span V_J (or ℝᵈ ⊕₂ V_J) is "over the
  feature span" ✓. Not tied to the PRM — the point is driver-independence ✓.
- The direct jump contributions to Eπ are the second moments of the cumulative jump sums
  Σ_{j≤i} ∫ a_j dÑ_j in C^X, C^Y: (b) with s an initial segment gives τ Σ E‖a_j‖² — depending only on
  τ and the integrands, hence equal for any two admissible drivers ✓. (a) gives the cross terms.
- Dπ's jump term Σ τ E‖δU_i‖² involves no driver; not restated (nothing to prove).
- Representation choices: the comparison of two drivers is made on one probability space and node
  filtration with the same integrands — the natural way to compare "the same integrands"; since
  (b) holds for each driver on its own space, nothing is lost for drivers on different spaces.
- Witness: a Lévy grid driver with τ = 1 exists.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (i) "A driver with the required second moments over the feature span" is an abstract grid driver
(HGridDrivers) whose increment steps are isometric (‖I_i U‖² = τ‖U‖²), centred and ℱ_{i+1}-measurable
on the integrand space H; H = V_J (or ℝᵈ ⊕₂ V_J) is the feature-span instance. (ii) The invariance is
stated for two drivers on one probability space and node filtration with the same integrands; the
energy identity holds for each driver separately, so drivers on different spaces are covered by
it. (iii) The Dπ jump term is driver-free and is not restated.
Disagreements with the author's review (shown 2026-10-19T03:57:28Z): No disagreement on the verdict. I record it as "faithful with representation choices" rather than
plain "faithful", listing what the author leaves implicit: "over the feature span" is represented
by the integrand space H (= V_J, or ℝᵈ ⊕₂ V_J) of abstract isometric grid drivers; the comparison of
two drivers is made on one probability space and node filtration with the same integrands
(drivers on different spaces are covered by the per-driver energy identity); and the Dπ jump term
is driver-free and not restated. Also, "the contributions of the integrands to Dπ are energies of
sums of increments" is not quite right: Dπ's U-term Σ τ E‖δU_i‖² involves no increments at all.
