### B:subsec:benchmark-protocol, B:subsec:fulllaw: Dissertation.Aposteriori.projXH
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash a15808d461573d5cb1ed527d4b2ae091 (pl-fp-v1:a6794fa61a0e275123a354d3ef50b7a51c72434d66a07a5ebb4c4068b4cd164f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:18Z):
Reading for def:Dissertation.Aposteriori.projXH (claims B:subsec:benchmark-protocol,
B:subsec:fulllaw).

Paper notion: the coordinate projection π_X : H = R^n × R^m × R^{m×d} × L^2(ν; R^m) → R^n,
θ = (x, y, z, u) ↦ x, used to restrict the interior law argument to Law(X) (state-law case) and
to read E X from the full-tuple law. A faithful Lean definition: the function returning the
X-component of a point of (the Lean model of) H — a continuous linear map, measurable,
1-Lipschitz for the ℓ^2-product norm. Edge case: if H is modelled as a nested product or a
WithLp type, the projection must pick the X-slot (not Y), and its codomain must be the R^n
model with Euclidean norm used elsewhere (EuclideanSpace R (Fin n)).
Comparison (verdict recorded 2026-10-19T03:46:31Z):
Comparison for def:Dissertation.Aposteriori.projXH (Aposteriori/StateLaw.lean:55-58).

Lean: projXH := ContinuousLinearMap.fst ℝ _ _ : TupleH ν n m d →L[ℝ] EuclideanSpace ℝ (Fin n), with
TupleH = Tuple (EuclideanSpace (Fin n)) (EuclideanSpace (Fin m)) (EuclideanSpace (Fin m × Fin d))
(Lp … 2 ν) = HX × HY × HZY × HUY, so projXH θ = θ.1 = x (projXH_apply, rfl).
Against my reading: the coordinate projection π_X(x, y, z, u) = x; continuous linear, measurable
(measurable_fst), 1-Lipschitz for the max norm (norm_projXH_le) and for the Hilbert norm
(norm_projXH_le_norm_toL2); the codomain is the Euclidean model of ℝⁿ used elsewhere. It picks the
X slot (not Y). ✔
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:22Z): none
