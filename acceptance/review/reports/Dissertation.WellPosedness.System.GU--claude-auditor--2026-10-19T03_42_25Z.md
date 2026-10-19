### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:G, B:ass:mono, B:ass:offdiag, B:conv:nodewise, B:cor:uniq, B:discussion, B:eq:intro-equiv, B:intro:equiv, B:lem:contstep, B:prop:benchreg, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:riccati-ref, B:sec:contres, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.System.GU
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash af77e6209c5a6f02054d4dc4b9937972 (pl-fp-v1:7fbae66b03e0a3b98254d5a483c261dc7d3c025fb0d226e846db3292c562cc2a)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:25Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:53Z):
Reading for def:Dissertation.WellPosedness.System.GU (locked before any Lean is seen)

Paper notion (Assumption 2.4 "Coupling matrix", body.tex l.282-293, and Assumption 2.5):
G in R^{m x n} full rank, G^T its Euclidean adjoint in R^{n x m}. The jump-integrand pairing
uses G^T delta U: for U in L^2(nu; R^m), (G^T U)(e) = G^T U(e) in R^n, an element of
L^2(nu; R^n), with ||G^T U||_{L^2(nu)}^2 = int |G^T U(e)|^2 nu(de), and the inequality
||U||^2 <= c_G ||G^T U||^2 when G^T is injective. The monotonicity term is
int <delta h(e), G^T delta U(e)> nu(de).

A faithful Lean "GU" (G acting on the U-component) must be the map
L^2(nu; R^m) -> L^2(nu; R^n), U |-> (e |-> G^T U(e)) (pointwise application of the
transpose, as a continuous linear map on Lp, e.g. ContinuousLinearMap.compLp of the linear
map of G^T), well-defined on a.e.-classes. Using G instead of G^T here would be wrong
(dimension mismatch unless m = n, and wrong operator even when m = n unless G symmetric).
Possibly GU is the operator for the whole tuple; then it must match the above on U.
Comparison (verdict recorded 2026-10-19T03:41:12Z):
Comparison for def:Dissertation.WellPosedness.System.GU (System/Operators.lean:174-176)

Lean: GU G ν := (GX G).compLpL 2 ν : L²(ν;ℝⁿ) →L[ℝ] L²(ν;ℝᵐ), u ↦ (e ↦ G u(e)) (coeFn_GU).

Against the reading: the reading expected the paper's Gᵀ acting mark by mark on the jump
integrand U ∈ L²(ν;ℝᵐ), U ↦ (e ↦ Gᵀ U(e)) ∈ L²(ν;ℝⁿ), and said "using G instead of Gᵀ here
would be wrong ... possibly GU is the operator for the whole tuple; then it must match the above
on U". The Lean defines the operator in the other direction — G acting on L²(ν;ℝⁿ), the space of
the jump COEFFICIENT h — and obtains the paper's Gᵀ δU as its Hilbert adjoint:
adjoint_GU : (GU G ν)† = GU Gᵀ ν, coeFn_adjoint_GU : (GU G ν)† v = (e ↦ Gᵀ v(e)) ν-a.e.
Every use in Assumption 2.5 goes through the adjoint: interiorPairing has
⟨δh, (GU)† δU⟩_{L²(ν)} = ∫⟨δh(e), Gᵀ δU(e)⟩ν(de) ✓ and dissipation has ‖(GU)† δU‖² =
‖Gᵀ δU‖²_{L²(ν)} ✓; the coercivity |U|² ≤ c_G |GᵀU|² would likewise be stated through the
adjoint. So the definition is not "G on U" (which would indeed be wrong) but the coupling
operator on the jump channel whose adjoint is the paper's Gᵀ on U; with the uses taking the
adjoint, the paper's notion is recovered exactly. Pointwise action on a.e.-classes, continuous
linear on Lp. ✓
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choice: the coupling operator on the jump channel is defined as G acting mark by
mark on L²(ν;ℝⁿ) (the space of the jump coefficient h), and the paper's Gᵀ δU(e) on the jump
integrand is its Hilbert adjoint, (GU G ν)† = GU Gᵀ ν (adjoint_GU, coeFn_adjoint_GU). Harmless:
the monotonicity pairing ⟨δh, (GU)†δU⟩ = ∫⟨δh(e), GᵀδU(e)⟩ν(de) and the dissipation
‖(GU)†δU‖² = ‖GᵀδU‖² use the adjoint, which is exactly the paper's Gᵀ on U.
Disagreements with the author's review (shown 2026-10-19T03:41:21Z): No substantive disagreement. The author's excerpt shown for this unit is empty (a marker
reference only), so it records no reading of its own to compare with. My review records the
following, which the shown excerpt does not: GU is G acting mark by mark on L²(ν;ℝⁿ) (the coefficient side), and the paper's Gᵀ δU is its Hilbert adjoint (adjoint_GU); the pairing and dissipation of Assumption 2.5 go through that adjoint, which is why the definition is faithful although 'G on U' would not be.
