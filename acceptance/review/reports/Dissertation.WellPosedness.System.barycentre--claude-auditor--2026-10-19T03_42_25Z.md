### B:app:inv-admiss, B:ass:offdiag, B:conv:nodewise, B:discussion, B:prop:benchreg, B:rem:benchreg-inf, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:joint-admiss, B:rem:nodewise, B:rem:zfeedback, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:subsec:benchmark-protocol, B:tab:certcard: Dissertation.WellPosedness.System.barycentre
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 66075b028164ca3c9fd5e49e2c579b19 (pl-fp-v1:c58d39bf35ca49d0b5c995cf9c8eb934c43f0d6a4e4bbeee6548d2c7bdf28b2a)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:25Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:53Z):
Reading for def:Dissertation.WellPosedness.System.barycentre (locked before any Lean is seen)

Paper notion: the benchmarks' mean-field terms enter through means of laws: the linear
benchmark through E X (b = a G^+G E X ..., f = ... + c G E X, g = G X + Gbar G E X), the
inventory benchmark through m = E[X] and E[Y], the full-tuple benchmark through
lambda_X E X + lambda_Y E Y + lambda_Z E Z + lambda_U E int U dnu. As functions of the law
argument mu (coefficients are deterministic functions of (t, theta, mu)), these are the
barycentre (mean) of mu or of its marginals: m_X(mu) = int x mu(d theta), etc.; the
paper uses |m_X(mu) - m_X(mu')| <= W_2(mu, mu') (App D, Remark joint-admiss).

A faithful Lean "barycentre" must be: for a (probability) measure mu on a normed space V
(R^n, or H), the Bochner integral int v mu(dv) in V. Edge cases:
- for mu not integrable (no first moment) Lean's integral is 0 (junk); harmless since the
  paper only evaluates laws of square-integrable tuples (P_2 laws);
- for mu a finite non-probability measure the Bochner integral is not normalised (no
  division by total mass); harmless only if used at probability measures; if the definition
  divides by mu(univ), it must agree at probability measures;
- for the Dirac law delta_0 it must give 0; for Law(Theta) it must equal E Theta.
- for mu on H, the barycentre's U-component is the Bochner mean in L^2(nu), which agrees
  nu-a.e. with e |-> E U(e).
Comparison (verdict recorded 2026-10-19T03:41:13Z):
Comparison for def:Dissertation.WellPosedness.System.barycentre (Examples/MeanField.lean:105-107)

Lean: barycentre ρ := ∫ x ∂ρ.law for ρ : P2 (EuclideanSpace ℝ (Fin n)).
Against the reading: the Bochner mean of a law on ℝⁿ (the state-mean statistic m_X used by the
benchmarks, applied to the X-marginal). ✓
- Domain P2: probability measures of finite second moment, so the identity is integrable
  (P2.integrable_id) and no junk value 0 arises; no normalisation issue (probability). ✓
- Dirac at 0 gives 0 ✓; barycentre (lawP2 P ξ) = E ξ for square-integrable ξ
  (barycentre_lawP2) ✓; 1-Lipschitz for W₂ (norm_barycentre_sub_le), the paper's
  |m_X(μ) − m_X(μ')| ≤ W₂(μ,μ') on ℝⁿ. ✓
- It is defined on ℝⁿ only (not on H); the reading allowed either.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:41:22Z): No substantive disagreement. The author's excerpt shown for this unit is empty (a marker
reference only), so it records no reading of its own to compare with. My review records the
following, which the shown excerpt does not: the barycentre is the Bochner mean on P2(ℝⁿ), integrable so no junk value; barycentre (Law ξ) = E ξ and it is 1-Lipschitz for W₂.
