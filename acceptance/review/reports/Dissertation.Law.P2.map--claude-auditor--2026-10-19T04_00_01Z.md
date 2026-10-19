### B:subsec:benchmark-protocol, B:subsec:fulllaw: Dissertation.Law.P2.map
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ea792c02836fa5e80da2ef5c07e4b0e0 (pl-fp-v1:2ed71eb455ce2d5aa92d40f91da7fc97ebd630a25787f1f279f53cedde4ce347)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:18Z):
Reading for def:Dissertation.Law.P2.map (claims B:subsec:benchmark-protocol, B:subsec:fulllaw).

Paper notion: the image (pushforward) of a law with finite second moment under a map, used e.g.
to pass from a full-tuple law in P_2(H) to its X-marginal in P_2(R^n) (state-law case). For
μ ∈ P_2(A) and a measurable map f : A → B with linear growth (e.g. Lipschitz, or a continuous
linear map such as a coordinate projection), f_# μ ∈ P_2(B), f_# μ(S) = μ(f^{-1} S).
A faithful Lean definition: P2.map f μ = the probability measure Measure.map f μ, bundled with
its finite-second-moment proof; it must require (as hypotheses or as a structured argument) the
measurability and growth of f needed for f_# μ to be in P_2. Edge cases: Lean's Measure.map of
a non-(AE-)measurable map is the zero measure — the definition must not silently produce a junk
"law" there (or must only be applied to maps where this cannot happen); the second moment of
the image must be with respect to the norm on B used by W_2.
Comparison (verdict recorded 2026-10-19T03:46:42Z):
Comparison for def:Dissertation.Law.P2.map (Law/P2.lean:97-108).

Lean: P2.map μ (hP : Measurable P) (hlip : ∀ x, ‖P x‖ ≤ ‖x‖) : P2 F with law μ.law.map P, a
probability measure (map of a measurable map), second moment ≤ that of μ, hence finite.
Against my reading:
- Pushforward f_# μ(S) = μ(f⁻¹S): Measure.map of a measurable map. ✔ The junk case (Measure.map of a
  non-measurable map = 0) cannot occur: measurability is a required argument. ✔
- P₂ membership: the map is required not to increase the norm, ‖P x‖ ≤ ‖x‖, which gives the moment
  bound with respect to the norm of the target F. This is a restriction to norm-non-increasing maps
  (narrower than "linear growth / Lipschitz" in my reading), sufficient for every use in this claim
  (the coordinate projection projXH, which is norm-non-increasing). A map of linear growth
  ‖P x‖ ≤ a + b‖x‖ would need rescaling/translation first; no claim of the paper needs it here.
Since the restriction only limits which maps the constructor accepts and does not change the
meaning (image law, finite second moment) where it applies, it is a representation choice.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choice: the pushforward is only defined for measurable maps that do not increase the
norm (‖P x‖ ≤ ‖x‖), rather than for every measurable map of linear growth; this guarantees finite
second moment without junk and covers every use here (the X-projection of the tuple space). Where
defined it is exactly the image law f_# μ in P₂.
Disagreements with the author's review (shown 2026-10-19T03:58:22Z): The author's review entry (definitions.md:231) has no text. I record one representation choice it
should mention: P2.map is defined only for measurable maps that do not increase the norm
(‖P x‖ ≤ ‖x‖), not for every measurable map of linear growth; harmless here (the X-projection),
and it rules out Measure.map's zero-measure junk for non-measurable maps.
