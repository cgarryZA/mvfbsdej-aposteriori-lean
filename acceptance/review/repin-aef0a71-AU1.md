# Auditor readings at aef0a71f: AU1

Readings of the abstract (aposteriori_master.tex 18-32), §1 (body.tex 1-133) and §2 (body.tex
134-316) at `aef0a71f`, each Lean term and its definition closure read directly (not the
docstrings). Written blind of the author's readings of this round.

* `APosteriori.PaperSpec.thm_discrete` (`B:abstract`, `B:intro:opening`, `B:eq:intro-equiv`,
  `B:intro:equiv`, `B:intro:contributions`). Constants first: `Ceff(L,T)` with
  `0 < Ceff ≤ K(1+T)²(1+L)²`, and `τ₀, Crel` as functions of `(L,T,‖G‖,c_G,α,β₁,β₂)`, all
  before the dimensions, the mark space and the basis; then for `n,m ≥ 1`, `T > 0`, JointBorel,
  (A1) `Assumption22`, (A2) `Assumption23`, (A3) `G.rank = min m n`, (A4) `Assumption25` on
  `enlJoint 𝒢₀ D h𝒢₀`: `τ₀ > 0` and, on every grid `0 < T/N < τ₀` with Convention 3.1, every
  exact Euler solution with `X₀ = ξ₀` and every `Θ ∈ 𝒮_π` (`HVecCand`, admissible `M`, `M₀=0`),
  `Ceff⁻¹ Eπ ≤ Dπ ≤ Crel Eπ`. Abstract lines 18-24 ("two-sided ... Under monotonicity and on
  sufficiently fine grids", "any admissible grid approximation" = `𝒮_π`), opening line 6, item (A)
  lines 105-106, and (1.4) as the corrected clause (for the candidates Theorem 4.1 fixes): all
  match; `c = Ceff⁻¹ > 0`. No `0 < d` (broader, true). Witness `sec4_hypotheses`: the benchmark
  with `d = 1`, `ν = δ₀`, Gaussian `ξ₀`, all hypotheses met on all grids `N ≥ N₀`, exact solution
  existing. Verdict: broader (all `d`, and the constants uniform over the basis).
  <!-- spec-review: APosteriori.PaperSpec.thm_discrete ed839d34f480cba1f01a7d2028e5ff1c by=claude-auditor source=B:abstract@36e2eb959028271147ae247c359eefa71e216c86f6ed433cbac511901b74e24e source=B:intro:opening@c4751874548309ef3662953aa762c52f2375f9de6ebcf16d3bcea8641afe4e14 source=B:eq:intro-equiv@5f5b6b9f5a99ae3b2a85bcdec53a464791f28ec5bd7d4b4cff4169f569911f7b source=B:intro:equiv@5f5b6b9f5a99ae3b2a85bcdec53a464791f28ec5bd7d4b4cff4169f569911f7b source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 -->
* `APosteriori.PaperSpec.thm_eff` (`B:abstract`, `B:intro:contributions`). `∃ Ceff K` with
  `Ceff L T ≤ K(1+T)²(1+L)²`; hypotheses only JointBorel, (A2) and its interior bound at the nodes
  (the Lipschitz half of Convention 3.1, which Theorem 4.1 imposes on both parts); every `N ≥ 1`;
  conclusion `Eπ ≤ Ceff Dπ` for every exact solution and every candidate. No (A1), (A3), (A4), no
  mesh bound: matches "The efficiency bound holds without monotonicity or a mesh restriction"
  (abstract 24-25) and "Efficiency holds under Lipschitz continuity without a mesh restriction"
  (line 107). Verdict: faithful with representation choices (Lipschitz continuity read as (A2)
  plus its node form under Convention 3.1, as Theorem 4.1 uses it; no `n, m ≥ 1` needed).
  <!-- spec-review: APosteriori.PaperSpec.thm_eff ed839d34f480cba1dd8dba546b0e697b by=claude-auditor source=B:abstract@36e2eb959028271147ae247c359eefa71e216c86f6ed433cbac511901b74e24e source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 -->
* `APosteriori.PaperSpec.thm_cont` (`B:abstract`, `B:intro:opening`, `B:intro:contributions`).
  `τ₀` a function of the structural data and the rank case; `c, K` functions of these and of the
  solution's moment `freezeMoment`; under (A1)-(A4), JointBorel, (A5) `CoeffTimeRegular`, for a
  solution in `𝒮` (`ContinuousSolution`): `0 < c ≤ K < ⊤`, `ω(T/N)² + Reg → 0`, and on grids
  `T/N < τ₀` for every `Θ ∈ 𝒮_π`, `(c Eπ − K R)₊ ≤ Dc ≤ K(Eπ + R)` (truncated subtraction in
  `[0,∞]`). `contErr` carries `‖Û_i − U_t‖²_{L²(ν)}` in full ("including the full L²(ν) error",
  line 113). Matches abstract 26-27 and item (B) 112-115 ("vanishes under coefficient time
  regularity" = the Tendsto conjunct under (A5)). Witness `sec6_hypotheses` non-degenerate.
  Verdict: faithful with representation choices (constants allowed to depend on the solution's
  moment, which the printed "there are" permits; `ℝ≥0∞` arithmetic for `(·)₊`).
  <!-- spec-review: APosteriori.PaperSpec.thm_cont ed839d34f480cba1bc0b6f5034ece1ba by=claude-auditor source=B:abstract@36e2eb959028271147ae247c359eefa71e216c86f6ed433cbac511901b74e24e source=B:intro:opening@c4751874548309ef3662953aa762c52f2375f9de6ebcf16d3bcea8641afe4e14 source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 -->
* `APosteriori.SolutionS` (`B:abstract`, `B:eq:mvfbsdej`, `B:intro:contributions`,
  `B:intro:opening`, `B:sec2:solution-class`). `PaperWeakSolution` (X, Y adapted on `[0,T]`,
  every path right-continuous on `[0,T)`, left limits a.s. on `(0,T]`; Z predictable, U marked
  predictable, finite energy, vanishing off `[0,T]`; drift/diffusion/driver along
  `(Θ_s, lawP2 Θ_s)`, jump integrand a representative `γ` of `h(s, Θ⁻_s, ·, μ⁻_s)` with
  `Θ⁻ = (X_{s−}, Y_{s−}, Z_s, U_s)` via `leftLimProc`; both identities of (1.1) on one full-measure
  set, `g(X_T, Law X_T)` terminal) plus `E sup_{t≤T}|X_t|² < ∞`, `E sup_{t≤T}|Y_t|² < ∞`.
  This is `S²×S²×H²_W×H²_N` (lines 177-186) and "a solution ... satisfying (1.1)" (line 187).
  Verdict: faithful with representation choices (càdlàg as right-continuity everywhere plus left
  limits a.s., i.e. up to indistinguishability; integrands normalised to vanish off `[0,T]`; the
  existence of the integrals recorded as fields `PaperAdmissible`; `γ` an explicit argument).
  <!-- def-review: APosteriori.SolutionS 327523dba68d2a760000000000000000 by=claude-auditor source=B:sec2:solution-class@6af06ddbdb07cca76d4bc7b2aea429ea4a53ecbe8d1ffc8e3697ad1f33bb40a7 -->
* `APosteriori.SolutionS.mk` (`B:abstract`, `B:eq:mvfbsdej`, `B:intro:contributions`,
  `B:intro:opening`, `B:sec2:solution-class`). The constructor of `SolutionS`: a
  `PaperWeakSolution` together with the two `E sup` bounds; same reading as `SolutionS`.
  Verdict: faithful with representation choices (as for `SolutionS`).
  <!-- def-review: APosteriori.SolutionS.mk ab0e744caaae92910000000000000000 by=claude-auditor -->
* `APosteriori.PaperSpec.ContinuousSolution` (`B:eq:mvfbsdej`, `B:sec2:solution-class`).
  `∃ γ, SolutionSEnl D h𝒢₀ hind₀ T C (ξ₀ coordinates) X Y Z U γ`: a solution of (1.1) in `𝒮` on the
  enlarged basis, the jump-coefficient representative existential. Verdict: faithful with
  representation choices (coordinates of `ξ₀`; `γ` existential).
  <!-- def-review: APosteriori.PaperSpec.ContinuousSolution 3220c6ff72b9eb824e24c66c984ccbe2 by=claude-auditor source=B:eq:mvfbsdej@58a07ce97a8bff6d2110f702a57431e28ab76c279a6fbbde7df4971bbdabcdfd source=B:sec2:solution-class@6af06ddbdb07cca76d4bc7b2aea429ea4a53ecbe8d1ffc8e3697ad1f33bb40a7 -->
* `APosteriori.SolutionSEnl` (`B:eq:mvfbsdej`, `B:sec2:solution-class`). `SolutionS` over
  `enlJoint 𝒢₀ D h𝒢₀` with its Brownian and Poisson filtration proofs: the class `𝒮` and (1.1) on
  the usual augmentation of §2.1. Verdict: faithful.
  <!-- def-review: APosteriori.SolutionSEnl fee486406b67239e72ff65534864243f by=claude-auditor source=B:eq:mvfbsdej@58a07ce97a8bff6d2110f702a57431e28ab76c279a6fbbde7df4971bbdabcdfd source=B:sec2:solution-class@6af06ddbdb07cca76d4bc7b2aea429ea4a53ecbe8d1ffc8e3697ad1f33bb40a7 -->
* `APosteriori.CoupledFBSDEJ.HVecCand.Dpi` (`B:eq:Dpi`). `max_k Σ_a E|δX_{a,k}|²` +
  `max_k Σ_c E|δY_{c,k}|²` + `Σ_i τ Σ_c E‖δZ_{c,i}‖²` + `Σ_c E|δM_{c,N}|²`, the `c`-th integrand
  being `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)`, so the third term is `τ(E|δZ_i|²_F + E‖δU_i‖²)`; maxima
  over `Fin (N+1)`, sum over `Fin N`, `M` read at the last node only (line 46). Verdict: faithful
  with representation choices (coordinates; integrand rows paired with `U` coordinates).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Dpi 6bf4d69a3da6b15ac324193278c37387 by=claude-auditor source=B:eq:Dpi@e1a0fbc3aa680865ee4056e65ec5c65104972b70a4b10ee9a4c726491c7da1eb -->
* `APosteriori.PaperSpec.dpiWith` (`B:eq:Dpi`, `B:eq:intro-equiv`, `B:intro:equiv`). The same
  formula with an arbitrary `M̂ : Fin m → Fin (N+1) → Ω → ℝ` in place of the candidate's `M`,
  against `Θ'`; the candidate's own `M` is not read. Every square-integrable adapted
  `(X̂, Ŷ, Ẑ, Û)` is the state of some `HVecCand` (complete with `M = 0`), so this is (1.2) on the
  class of line 38. Verdict: faithful with representation choices (as `HVecCand.Dpi`; the
  integrability and adaptedness of `M̂` are hypotheses of the statement, not of the definition).
  <!-- def-review: APosteriori.PaperSpec.dpiWith e88c16931f5b42da3fd78c719e76d14b by=claude-auditor source=B:eq:Dpi@e1a0fbc3aa680865ee4056e65ec5c65104972b70a4b10ee9a4c726491c7da1eb -->
* `APosteriori.CoupledFBSDEJ.HVecCand.Epi` (`B:eq:intro-epi`). `Σ_a E|X_{a,0} − ξ_{0,a}|²` +
  `Σ_c E|Y_{c,N} − g(X_N, lawP2 X_N)_c|²` + `max_{i<N} Σ_a E|Cˣ_{a,i}|²` +
  `max_{i<N} Σ_c E|Cʸ_{c,i}|²`, with `Cˣ = X_{i+1} − X₀ − Σ_{j≤i}(b_j τ + I_j(σ_j,h_j))`,
  `Cʸ = Y_{i+1} − Y₀ + Σ_{j≤i}(f_j τ − I_j(Z_j,U_j)) − M_{i+1}` (`cum` over `j < i+1`), the
  coefficients at `t_j = jT/N`, the node state `(X_j,Y_j,Z_j,U_j)` (no `M`) and its `lawP2`; `I_j`
  is `zΔW_j + ∫uΔÑ_j`. Matches (1.3) with (3.10)-(3.11). Verdict: faithful with representation
  choices (coordinates; `I_j` the `L²` extension of the cell map).
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi a7f7ee61e5ea851a63d6b8aed4cc89c4 by=claude-auditor source=B:eq:intro-epi@8552b1ea106bb7332ca070a7ef55102f8fa4fd226f3a73e18be844453645339b -->
* `APosteriori.PaperSpec.resYWith` (`B:eq:intro-epi`, `B:eq:intro-equiv`, `B:intro:equiv`). The
  backward residual (3.11) on coordinate `c` with `M̂` in place of the candidate's `M`; same terms
  and signs as `HVecCand.resY`. Verdict: faithful with representation choices (coordinates).
  <!-- def-review: APosteriori.PaperSpec.resYWith 39f004d5b51c024b8baf08b1c744b73f by=claude-auditor source=B:eq:intro-epi@8552b1ea106bb7332ca070a7ef55102f8fa4fd226f3a73e18be844453645339b -->
* `APosteriori.PaperSpec.epiWith` (`B:eq:intro-epi`, `B:eq:intro-equiv`, `B:intro:equiv`).
  `HVecCand.Epi` with `resYWith Θ M̂` in the last term; `Cˣ`, the boundary residuals and the
  coefficients do not involve `M̂`. (1.3) on the class of line 38. Verdict: faithful with
  representation choices (as `HVecCand.Epi`).
  <!-- def-review: APosteriori.PaperSpec.epiWith 223c52295158a7ae77745bf0001295f5 by=claude-auditor source=B:eq:intro-epi@8552b1ea106bb7332ca070a7ef55102f8fa4fd226f3a73e18be844453645339b -->
* `APosteriori.PaperSpec.thm_rel` (`B:intro:contributions`). `∃ τ₀ Crel` of the seven reals;
  (A1)-(A4), JointBorel, `n,m ≥ 1`, `T > 0` give `τ₀ > 0` and `Dπ ≤ Crel Eπ` on grids
  `T/N < τ₀` with Convention 3.1, for every exact solution and candidate. "Reliability
  additionally requires integrability at the origin, G-monotonicity and a sufficiently fine grid"
  (lines 107-109): (A1), (A4) with (A3), `τ < τ₀`. Verdict: faithful with representation choices
  (Convention 3.1 at the grid, which the sentence leaves to the theorem; all `d`).
  <!-- spec-review: APosteriori.PaperSpec.thm_rel ed839d34f480cba1f48de884fc68d6c1 by=claude-auditor source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 -->
* `APosteriori.PaperSpec.prop_pert` (`B:intro:contributions`). `∃ τs Cs` of the seven reals;
  under the hypotheses of Theorem 4.1, for every exact solution, every perturbation datum and every
  `Θ'` solving the perturbed scheme along its own laws, `Dπ(Θπ,Θ') ≤ Cs(E|δX₀|² + E|ζ|² + 𝒫)`,
  `𝒫` with `(γ, η)` as one `ℝᵈ ⊕₂ L²(ν)` channel. "We also establish discrete perturbation
  stability" (line 109): matches. Verdict: faithful with representation choices (forward
  perturbation integrand paired as for the integrands; all `d`).
  <!-- spec-review: APosteriori.PaperSpec.prop_pert ed839d34f480cba19911d8cc7c18845f by=claude-auditor source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 -->
* `APosteriori.PaperSpec.thm_wp` (`B:intro:contributions`). Under the hypotheses of Theorem 4.1
  there is `τ₀ > 0` with, on every grid `T/N < τ₀` with Convention 3.1, an exact Euler solution in
  `𝒮_π` with `X₀ = ξ₀`, and every other one equal to it a.s. in `X, Y, (Z,U), M`. "well-posedness
  of the Euler scheme" (line 110): existence and uniqueness. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.thm_wp ed839d34f480cba124fd69790cad6514 by=claude-auditor source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 -->
* `APosteriori.PaperSpec.rem_cont_rate` (`B:intro:contributions`). The constants of Theorem 5.6
  and `K_rate(…, K_ω, K_R)`; the two-sided estimate of Theorem 5.6, and for all `K_ω, K_R ≥ 0`,
  `δ > 0` with `ω(τ) ≤ K_ω τ^{1/2}` on `(0,δ)` and `Reg(T/N) ≤ K_R T/N` for `T/N < δ`:
  `(c Eπ − K_rate τ)₊ ≤ Dc ≤ K_rate(Eπ + τ)` on grids `T/N < min(τ₀, δ)`. Line 115-116 says
  "The squared-error discretisation term is O(τ) if ω = O(τ^{1/2}) and Reg = O(τ)": the term is
  `ω² + Reg ≤ (K_ω² + K_R)τ` directly from the hypotheses, and the proposition states the estimate
  with `τ` in its place, which is what "the discretisation term is O(τ)" is used for. (A5) is
  assumed, implied anyway by `ω = O(τ^{1/2})`. Witness `rem_cont_rate_hypotheses` non-degenerate.
  Verdict: faithful with representation choices (the O(τ) claim expressed through the rate form
  of Theorem 5.6; `O(·)` as explicit `K_ω, K_R, δ`).
  <!-- spec-review: APosteriori.PaperSpec.rem_cont_rate ed839d34f480cba1b0360d557dcffc22 by=claude-auditor source=B:intro:contributions@bfab7c0b3562aa03521ace8dd3330d3153e815068ffcfdcd205db1a123017b79 -->
* `LevyStochCalc.Driver.LevyDriver` (`B:sec2:basis`). A `MultidimBrownianMotion P d` (independent
  standard components, continuous paths, Gaussian increments, zero before 0) and a
  `PoissonRandomMeasure P ν` on `ℝ × E` with intensity `Leb|[0,∞) ⊗ ν`, `ν` σ-finite, with
  `σ(W) ⊥ σ(N)`. Lines 137-143. Verdict: faithful with representation choices (time axis `ℝ`
  rather than `[0,T]`; countable generation of `E` an instance hypothesis of the statements; `Ñ`
  through the compensated integrals).
  <!-- def-review: LevyStochCalc.Driver.LevyDriver 62718398086e79200000000000000000 by=claude-auditor source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 -->
* `MVFBSDEJ.WellPosedness.Enlarged.initJoint` (`B:sec2:basis`). `t ↦ ℱ^{W,N}_t ⊔ 𝒢₀`, the
  filtration generated by `W`, `N` and the initial σ-algebra (lines 144-145). Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-auditor source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 -->
* `MVFBSDEJ.WellPosedness.Enlarged.enlJoint` (`B:sec2:basis`). The right-continuous version of
  `initJoint`, frozen before 0, augmented by the `P`-null sets: the usual augmentation (line 144);
  independence of `𝒢₀` is the separate hypothesis `hind₀` of the statements. Verdict: faithful
  with representation choices (augmentation by null sets of the ambient σ-algebra).
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.enlJoint c9ac55281f8264f87e82c4bf9bff8a94 by=claude-auditor source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 -->
* `MVFBSDEJ.WellPosedness.System.TupleH` (`B:sec2:basis`). `ℝⁿ × ℝᵐ × EuclideanSpace(Fin m × Fin
  d) × L²(ν;ℝᵐ)`: the space `H` of line 157 with Euclidean, Frobenius and `L²(ν)` channel norms
  (159-164); the type carries the max of the channel norms, not `‖·‖_H` (166-169), an equivalent
  norm with the same Borel sets and the same `P₂`; `W₂` (`w2H`) and every channel bound read the
  Hilbert norm through `toL2` or channelwise. Verdict: faithful with representation choices
  (product norm on the type; Hilbert norm via `toL2`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleH fd49e3c7112f415532925681da98a93f by=claude-auditor source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 -->
* `MVFBSDEJ.WellPosedness.System.tupleAt` (`B:sec2:basis`). `Θ_s(ω) = (X_s, Y_s, Z_s, U_s(ω,·))`
  in `H`, `U` lifted to its `L²(ν)` class (0 if not square integrable). Lines 20, 150-153.
  Verdict: faithful with representation choices (junk value off `L²(ν)`).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.tupleAt 5c7223a86c8e2dcd94922741f04aaf78 by=claude-auditor source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 -->
* `MVFBSDEJ.WellPosedness.System.leftLimProc` (`B:sec2:basis`). `X_{s−}(ω) =
  Function.leftLim (r ↦ X_r(ω)) s`, the left limit of line 22. Verdict: faithful with
  representation choices (Mathlib's junk value where no limit exists, a null set of paths).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-auditor source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 -->
* `MVFBSDEJ.Law.lawP2` (`B:sec2:basis`, `B:sec2:difference-notation`). `P.map Θ` as an element
  of `P₂` when `Θ ∈ L²`, `δ₀` otherwise: `Law(Θ)` (lines 20-22, 216, 235). Verdict: faithful with
  representation choices (junk `δ₀` off `L²`, where the printed law is not in `P₂`).
  <!-- def-review: MVFBSDEJ.Law.lawP2 ed84cd1114f294f90f45b5f95750d4cf by=claude-auditor source=B:sec2:basis@57e610a5a2b8ec0ed1ff5244194d3ced3c88b0905b3a38f16aac55effa3100e2 source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->
* `APosteriori.PaperSpec.sec2_prp_enlargement` (`B:sec2:prp-enlargement`). `sec2_separable`:
  `L²(ν;ℝʲ)` separable for every `j ≥ 1`, `ν` σ-finite, `E` countably generated (line 141); and
  `sec2_prp`: for `0 < d`, `T > 0`, `𝒢₀ ⊥` the driver, every real square-integrable martingale of
  `enlJoint` has a predictable finite-energy pair `(Z,U)` with `M_t = M_0 + ∫Z dW + ∫∫U dÑ` on
  `[0,T]`, unique up to zero energy (lines 146-147). Witness: nonzero martingale `E[W_1|ℱ_t]`.
  Verdict: broader (all `j`; uniqueness of the representing pair, part of the property; scalar
  martingales, the vector case being coordinatewise).
  <!-- spec-review: APosteriori.PaperSpec.sec2_prp_enlargement ed839d34f480cba187f2154fa59d4c48 by=claude-auditor source=B:sec2:prp-enlargement@697b35b45effe6166c2bdc36e32005d5a7f786ab5e268163ce9b6e19496bca55 -->
* `MVFBSDEJ.WellPosedness.System.Coeffs` (`B:sec2:coefficients`). Maps `b, σ, h, f` of
  `(t, θ, μ) ∈ ℝ × H × P₂(H)` into `ℝⁿ`, `ℝ^{n×d}`, `L²(ν;ℝⁿ)`, `ℝᵐ`, and `g` of
  `(x, ρ) ∈ ℝⁿ × P₂(ℝⁿ)` into `ℝᵐ`; deterministic (no sample argument); `h(t,θ,e,μ)` is the
  coercion of the `L²` class. Lines 194-204. Verdict: faithful with representation choices (time
  domain `ℝ`, only `[0,T]` read; `h(·)(e)` through an a.e. representative).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs fd49e3c7112f41550000000000000000 by=claude-auditor source=B:sec2:coefficients@1ab06ff2945eca43a540f89adc84a0826cf290a91a9ec14972854c73c98d0833 -->
* `MVFBSDEJ.WellPosedness.Spec.JointBorel` (`B:sec2:coefficients`). Borel measurability of each
  of `b, σ, h, f` on `[0,T] × H × P₂(H)` (`P₂` with the Hilbert `W₂` topology), `h` into
  `L²(ν;ℝⁿ)`, and of `g` on `ℝⁿ × P₂(ℝⁿ)`. Line 205. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel 6f73c7a1734b55b30000000000000000 by=claude-auditor source=B:sec2:coefficients@1ab06ff2945eca43a540f89adc84a0826cf290a91a9ec14972854c73c98d0833 -->
* `MVFBSDEJ.WellPosedness.System.diagonalInputs` (`B:def:diag`). `{(Θ, μ) : Θ strongly
  ℱ_t-measurable, Θ ∈ L²(P), μ = lawP2 P Θ}` ⊂ `(Ω → H) × P₂(H)`. Lines 207-221. Verdict: faithful
  with representation choices (representatives for `L²(Ω,ℱ_t;H)`, strongly measurable).
  <!-- def-review: MVFBSDEJ.WellPosedness.System.diagonalInputs fcf89264f7b3c575afbaf0b8c6eade06 by=claude-auditor source=B:def:diag@99f46c2aff06f56ee61c80798e2a031cc4290fd632b10d59c9a807b2930248b8 -->
* `MVFBSDEJ.WellPosedness.Spec.LipInteriorAt` (`B:sec2:difference-notation`). For all pairs in
  `diagonalInputs` at `t`, a.s. `|δb| + |δσ|_F + ‖δh‖ + |δf| ≤ L(|δX| + |δY| + |δZ|_F + ‖δU‖ +
  w2H(μ,μ'))`, `δ` as in lines 224-230. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInteriorAt 5ad9199da021d476f2be26fbc20e44ad by=claude-auditor source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->
* `MVFBSDEJ.WellPosedness.Spec.LipTerminal` (`B:sec2:difference-notation`). For strongly
  `ℱ_T`-measurable square-integrable `X_T, X'_T`, a.s. `|g(X_T, Law X_T) − g(X'_T, Law X'_T)| ≤
  L(|δX_T| + w2P(...))`: `δX_T`, `δg_T` of lines 232-235. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipTerminal ba56bc4929aee90fc20042d257c95726 by=claude-auditor source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->
* `MVFBSDEJ.WellPosedness.Spec.pairing27` (`B:sec2:difference-notation`). `⟨δb, Gᵀ δY⟩ +
  ⟨δσ, (Gᵀ⊗I) δZ⟩ + ⟨−δf, G δX⟩ + ∫⟨δh(e), Gᵀ δU(e)⟩ dν` at two points and laws. Verdict:
  faithful with representation choices (`h` and `U` through a.e. representatives).
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.pairing27 3951ca541ad316db35cf5a08ab3dce91 by=claude-auditor source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->
* `MVFBSDEJ.WellPosedness.Spec.Mono27At` (`B:sec2:difference-notation`). For all pairs of
  `diagonalInputs` at `t`: the pairing integrable and `E[pairing] ≤ −β₁E[|GᵀδY|² + |GᵀδZ|²_F +
  ‖GᵀδU‖²] − β₂E|GδX|²`. Verdict: faithful with representation choices (existence of the
  expectation required explicitly; it holds under (A2) and JointBorel for `L²` inputs).
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Mono27At f8eb12ff2eed71b8d19f4b54d2691948 by=claude-auditor source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->
* `MVFBSDEJ.WellPosedness.Spec.Assumption23` (`B:ass:lip`, `B:sec2:difference-notation`).
  `0 ≤ L`, `∀ᵐ t ∈ [0,T], LipInteriorAt t` and `LipTerminal`. Lines 253-264 with `W₂` of
  171-172; the a.e. quantifier before the pairs (lines 237-238). Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23 5ad9199da021d4760000000000000000 by=claude-auditor source=B:ass:lip@f5dfb410f17ec0d68f8caaa636dc43c5218ac7394d14918bff086b6c4ea9acfb source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->
* `MVFBSDEJ.WellPosedness.Spec.Assumption25` (`B:sec2:difference-notation`). Terminal: for
  `ℱ_T`-measurable `L²` `X_T, X'_T`, integrable pairing and `E⟨δg_T, GδX_T⟩ ≥ αE|GδX_T|²` with
  `δg_T` at the laws `lawP2 X_T`; interior `∀ᵐ t, Mono27At`; `Constants` (`α,β₁,β₂ ≥ 0`,
  `α+β₁ > 0`, `β₁+β₂ > 0`, `m<n → β₁>0`, `n<m → α,β₂ > 0`, lines 296-300). The difference
  notation is read as printed. Verdict: faithful with representation choices (integrability of
  the pairings required explicitly).
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25 a0fc1ba9071e126c0000000000000000 by=claude-auditor source=B:sec2:difference-notation@35b52e1cb9875f14d49320f5c1ba5a637fcf19b10e2ed59ccb72444314f15093 -->
* `APosteriori.PaperSpec.sec2_single_null_set` (`B:sec2:single-null-set`). For any filtration,
  (A2) and (A4) with any constants give one measurable Lebesgue-null `S` with `LipInteriorAt` and
  `Mono27At` at every `t ∈ [0,T] \ S`, for all pairs of `𝒟_t`. This is the quantifier order of
  lines 237-238; the content sits in the definitions (`∀ᵐ t` outside `∀ p p'`), which the
  proposition exposes. Witness `sec4_hypotheses`. Verdict: faithful with representation choices
  (the convention expressed as its consequence for the encoded (A2), (A4); any filtration, any
  `d`).
  <!-- spec-review: APosteriori.PaperSpec.sec2_single_null_set ed839d34f480cba151d6828e4fb7f35c by=claude-auditor source=B:sec2:single-null-set@8dcf3a7b51ede14108f53d5161110d10f522c51bad55ad2f53e82f5b11881452 -->
* `MVFBSDEJ.PaperSpec.ass_G` (`B:ass:G`). For `m,n ≥ 1` and `G` of rank `min m n`: `sMin G > 0`
  (least eigenvalue of `GᵀG` or `GGᵀ`, square-rooted); `|Gv| ≤ ‖G‖|v|`, `|G*v| ≤ ‖G‖|v|` with the
  operator norm of `GX G` and its adjoint; `|x|² ≤ sMin⁻² |Gx|²` if `n ≤ m`; `|y|² ≤ sMin⁻²|G*y|²`
  if `m ≤ n`; if `G*` injective, the same for `Z ∈ ℝ^{m×d}` (adjoint of `G ⊗ I_d`) and for
  `U ∈ L²(ν;ℝᵐ)` (mark-wise `G*`). Lines 266-280. Witness `ass_G_hypotheses` (`G = 1`). Verdict:
  broader (every `d`, every measure `ν`).
  <!-- spec-review: MVFBSDEJ.PaperSpec.ass_G ed839d34f480cba1be3399b151b019fa by=claude-auditor source=B:ass:G@a40c2eb2d9b318167c260996ac8e0f07a112969c437a5ef5ef6ef70609746d50 -->
* `APosteriori.PaperSpec.lem_law` (`B:lem:law`). `eq_coupling ∧ eq_couplingT`: for square-integrable
  `Θ, Θ' : Ω → H` on any probability space, `w2H(lawP2 Θ, lawP2 Θ')² ≤ E[|δX|² + |δY|² +
  |δZ|²_F + ‖δU‖²]`, and for `X, X' ∈ L²(ℝⁿ)`, `w2P(Law X, Law X')² ≤ E|X − X'|²`. The printed
  lemma (lines 303-309) is the instance `Θ, Θ'` `ℱ_t`-measurable (pairs of `𝒟_t`, `μ = lawP2 Θ`)
  and `X_T, X'_T` `ℱ_T`-measurable. Verdict: broader (no `ℱ_t`/`ℱ_T`-measurability).
  <!-- spec-review: APosteriori.PaperSpec.lem_law ed839d34f480cba11d88c2de591e1934 by=claude-auditor source=B:lem:law@1abb623689df7584f955dd9b42aee4e7b17ab94585fcecb9e6317324f5f6cc52 -->

## Not accepted

* `APosteriori.PaperSpec.thm_discrete_printed` (`B:eq:intro-equiv`, `B:intro:equiv`; clause
  "(1.4) as printed", refuted by `not_thm_discrete_printed`). The reading is otherwise right and
  not a straw man: the subject is `Θ̂` of line 38 ("square-integrable adapted"), the hypotheses are
  those of the cited Theorem 4.1 ((A1)-(A4), JointBorel, Convention 3.1, `n,m ≥ 1`, `T > 0`), `τ₀`
  and `c, C'` existential per data and per exact solution (weaker than the theorem's uniform
  constants), `c, C'` before the approximation (the reasonable reading of an estimate; the
  counterexample would refute even per-approximation constants, since it has `Dπ = 0 < Eπ`),
  universes restricted to `Type` (weaker); `epiWith`/`dpiWith` are (1.2)-(1.3) on that class, and
  the counterexample (Euler solution with `M̂_1 = M_1 + 1`, `N ≥ 2`: `Dπ = 0` by line 46, `Eπ ≥ 1`
  by (3.11)) is genuine. Discrepancy: the proposition has no hypothesis `0 < d`, so it also
  asserts (1.4) for a 0-dimensional Brownian motion, which §2.1 excludes ("d ≥ 1", line 138). It
  is therefore stronger than the printed sentence, and its negation alone does not certify that
  the printed sentence fails (`¬∀d` does not give `¬∀d≥1`); only the proof's instance (`d = 1`)
  does, and the comparator checks the type, not the instance. Fix: add `0 < d →` after `0 < T →`
  (the refutation goes through with `one_pos`).
