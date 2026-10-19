### B:ssec:contmark: Dissertation.PaperSpec.B.sec8_contmark_isometry
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1189dcb86f1865530 (pl-fp-v1:63f752caf6ef58d14f56ec39b2fc37a763d52504db37901af01af658cd7eab21)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:57:27Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
Reading of spec:Dissertation.PaperSpec.B.sec8_contmark_isometry
Clause: "the contribution of an off-profile error to Epi is determined by the compensated-Poisson
isometry E[(∫ g dÑ_i)^2] = tau ||g||^2".
Paper (§8.1.4): E = [0,1], nu(de) = Lambda de, Lambda > 0; Poisson random measure with intensity
dt ⊗ nu; Delta Ñ_i(de) = Ñ((t_i, t_{i+1}], de); candidate U fields in the cosine basis; an
off-profile error along a basis direction orthogonal to chi. "Its contribution to Epi is determined
by the compensated-Poisson isometry E[(∫_E g(e) Delta Ñ_i(de))^2] = tau ||g||^2_{L2(nu)}."

A faithful formal statement must contain:
- Setting: the continuous-mark setting E = [0,1], nu = Lambda · Lebesgue (any Lambda > 0, or the
  paper's value), a Poisson random measure N on (0,T] x E with intensity dt ⊗ nu (genuine PRM:
  Poisson counts on disjoint sets independent), a cell (t_i, t_{i+1}] with tau = t_{i+1} - t_i.
- For g in L2(nu) deterministic (an off-profile direction, e.g. a cosine basis function orthogonal
  to chi; or every g in L2(nu), which is broader), the compensated integral ∫ g dÑ_i (L2-limit for
  general g; for bounded g with nu finite it is ∫ g dN_i - tau ∫ g dnu) satisfies
  E[(∫ g dÑ_i)^2] = tau ||g||^2_{L2(nu)} = tau Lambda ∫_0^1 g(e)^2 de.
- Possibly a general sigma-finite nu (broader, instance E = [0,1], nu = Lambda de).
- "Contribution to Epi is determined by": a minimal faithful version is the isometry itself; a
  fuller version would compute the off-profile perturbation's contribution to Epi via the
  isometry. The Lean should at least give the isometry for the actual compensated Poisson
  integral of the standing basis (not for an abstract random variable assumed to satisfy it).
Comparison (verdict recorded 2026-10-19T03:49:17Z):
Comparison: spec:Dissertation.PaperSpec.B.sec8_contmark_isometry (PaperSpec/B/Sec8ContMark.lean:81-92)

Lean: for every σ-finite ν on ℝ (marks in ℝ), probability space, Lévy driver D (Brownian motion +
independent PRM with intensity dt ⊗ ν), T ≥ 0, N, step i : Fin N and g ∈ L²(ν):
E[(compensatedProfile D.N g (iτ) ((i+1)τ))²] = τ ∫ g² dν, τ = T/N.
- compensatedProfile (LevyStochCalc Poisson/CompensatedProfile.lean:150) is the genuine compensated
  integral ∫_{(iτ,(i+1)τ]×E} g dÑ: the L²(P) limit of compensated step integrals of simple profiles
  converging to g in L²(ν). Its junk value 0 (if no limit existed) would make the identity false for
  g ≠ 0, so the statement asserts the integral exists and has the stated second moment; it is
  about the actual driver of the standing basis, not an assumed abstract increment. ✓
- Isometry E[(∫ g dÑ_i)²] = τ‖g‖²_{L²(ν)} for deterministic g ✓ (my reading: the formal content of
  "its contribution to Eπ is determined by the isometry").
- Generality: any σ-finite ν on ℝ and every g ∈ L²(ν), broader than E = [0,1], ν = Λ de with g an
  off-profile cosine direction. The printed setting is the instance ν = Λ·Leb restricted to [0,1]
  (a measure on ℝ supported in [0,1]; the PRM on ℝ with this intensity is the PRM on [0,1]).
- Witness: T = 1 and the driving profile χ ∈ L²(Leb|[0,1]) — the hypotheses can be met at the paper's
  instance.
Verdict: broader.
Witness: —
Verdict: broader — Stated for every σ-finite mark measure ν on ℝ and every g ∈ L²(ν), with any Lévy driver and grid.
The printed claim is the instance ν = Λ·Lebesgue restricted to [0,1] (E = [0,1], ν(de) = Λ de) and
g an off-profile direction (a cosine basis function orthogonal to χ), on the grid τ = T/N.
Disagreements with the author's review (shown 2026-10-19T03:57:15Z): Only the label: the author records "faithful (broader in ν)"; I record "broader", the printed claim
being the instance ν = Λ·Leb on [0,1] (Λ = 1 per the generated macro \contLambdaVal) with g an
off-profile direction. No disagreement on substance.
