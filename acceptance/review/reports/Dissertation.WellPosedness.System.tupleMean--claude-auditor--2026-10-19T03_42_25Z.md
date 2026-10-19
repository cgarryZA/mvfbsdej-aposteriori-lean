### B:app:inv-admiss, B:ass:offdiag, B:conv:nodewise, B:discussion, B:prop:benchreg, B:rem:benchreg-inf, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:nodewise, B:rem:zfeedback, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:subsec:benchmark-protocol, B:tab:certcard: Dissertation.WellPosedness.System.tupleMean
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash f12c7462da3145629603ec2e2a9cd3c9 (pl-fp-v1:653fe80f6b949f981587baff84b3ad87bd51b824b03833df94bd9a109100fb29)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:25Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:53Z):
Reading for def:Dissertation.WellPosedness.System.tupleMean (locked before any Lean is seen)

Paper notion: the mean of a tuple law on H, used by benchmark coefficients that depend on the
law of the full tuple only through means: inventory benchmark (App D.2): drift uses
m = E[X], driver uses E[Y]; full-tuple variant (§8.1.2): the statistic
m_t = lambda_X E X + lambda_Y E Y + lambda_Z E Z + lambda_U E int_E U dnu. As a
function of the law mu in P_2(H): tupleMean(mu) = (int x dmu, int y dmu, int z dmu,
int u dmu) in H, i.e. the barycentre of mu taken in H (componentwise means), equal to
E Theta = (E X, E Y, E Z, E U) when mu = Law(Theta).

A faithful Lean "tupleMean" must be: for mu a measure on TupleH, the componentwise
(Bochner) mean, i.e. (barycentre of the pushforward of mu under each projection), or the
barycentre in the product space (these agree for integrable mu). Edge cases as for
barycentre: Lean's junk 0 for non-integrable laws is harmless at P_2 laws; it must be
unnormalised Bochner integral at probability measures. If tupleMean means instead the scalar
statistic m (a linear combination of means), it must use the lambda weights and
E int U dnu = int (E U) dnu (requires int over E of the L^2(nu) mean — only defined for
nu finite or U integrable; the paper has nu(E) = 1 there).
Comparison (verdict recorded 2026-10-19T03:41:13Z):
Comparison for def:Dissertation.WellPosedness.System.tupleMean (Examples/MeanField.lean:100-103)

Lean: tupleMean μ := ∫ θ ∂μ.law in TupleH, for μ : P2 (TupleH ν n m d).
Against the reading: the barycentre of μ in H, i.e. the componentwise means (∫x, ∫y, ∫z, ∫u)
(the Bochner integral in a product is componentwise, independently of the product norm). ✓
- Under [SigmaFinite ν] [CountablyGenerated E] (the paper's setting), TupleH is a second
  countable Borel space, P2 laws integrate the identity (P2.integrable_id), and
  tupleMean (lawP2 P Θ) = E Θ (tupleMean_lawP2); tupleMean (dirac a) = a. ✓ The U-component is
  the Bochner mean in L²(ν). ✓
- The definition itself carries no such instances: for a non-countably-generated E the identity
  need not be a.e.-strongly measurable and the integral may be the junk value 0 — outside the
  paper's standing assumption that E is countably generated.
- Unnormalised Bochner integral at probability measures ✓. It is the vector of means, not the
  scalar statistic 𝔪 of §8.1.2 (the reading allowed both; the λ-weighted statistic would be
  built on top).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the mean is the Bochner integral of the identity in the product
TupleH (componentwise, so independent of the max norm); (2) as a total definition with no
countable-generation hypothesis it can return Lean's junk 0 when the identity is not
a.e.-strongly measurable for the law, which can only happen outside the paper's standing setting
(E countably generated, ν σ-finite), where tupleMean (Law Θ) = E Θ is proved.
Disagreements with the author's review (shown 2026-10-19T03:41:22Z): No substantive disagreement. The author's excerpt shown for this unit is empty (a marker
reference only), so it records no reading of its own to compare with. My review records the
following, which the shown excerpt does not: the mean is the Bochner integral of the identity in the product; without countable generation of E it can be the junk 0, which is outside the paper's setting.
