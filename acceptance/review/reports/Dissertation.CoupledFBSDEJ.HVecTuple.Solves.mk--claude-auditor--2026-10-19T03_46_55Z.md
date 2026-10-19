### B:app:wp, B:lem:contstep: Dissertation.CoupledFBSDEJ.HVecTuple.Solves.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 2268b2d158c64eec0000000000000000 (pl-fp-v1:2cb9ac542d448d4e6c7451a65c4ff814b0d1bf6525129c09b60546dbdbe80be3)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:46:55Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:33:37Z):
READING (locked before Lean) -- def:Dissertation.CoupledFBSDEJ.HVecTuple.Solves.mk
Paper notion: the constructor of the "solves the perturbed scheme" predicate: it must require
exactly the conjuncts of the Solves notion (forward equation a.s. at each step, backward
equation a.s. at each step, terminal condition a.s., initial condition, membership in S_pi
with admissible M), nothing more and nothing less.
Comparison (verdict recorded 2026-10-19T03:45:43Z):
COMPARISON -- def:Dissertation.CoupledFBSDEJ.HVecTuple.Solves.mk (constructor)
Lean: Solves.mk forward backward terminal, with exactly the three conjuncts of Solves (forward
relation with an a.e.-matching ℱ_{t_i}-measurable integrand S at every step and coordinate,
backward relation at every step and coordinate, terminal condition at every coordinate), nothing
more. Against my reading, which wanted also the initial condition and S_π membership: S_π
membership is carried by the type HVecTuple (its fields), and the initial condition is imposed by
GridWP, as in Solves. Same representation choices as Solves. Verdict: faithful with
representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Coordinatewise: n scalar forward and m scalar backward coordinates with integrands in
H = R^d ⊕₂ L²(ν) (row of Z_i with coordinate of U_i; row of σ_i with coordinate of h_i; row of
γ_i with coordinate of η_i); the cell increment z·ΔW + ∫ u dÑ restores the paper's stochastic
terms. (2) The initial condition is not part of Solves (as in the perturbed scheme of §3.2, whose
X'_0 is free); GridWP imposes X_0 = ξ₀ a.s. (3) The forward integrand enters through an
ℱ_{t_i}-measurable L² class a.e. equal to the evaluated coefficient, which the paper's integral
presupposes. (4) Θ's coefficient-value fields are ignored. (5) Times iT/N and step D.τ are
separate parameters, equal at every use (τ = T/N). (6) S_π membership and admissibility of M are
the fields of HVecTuple (M_orth over all adapted L² integrands ⇔ the two conditional
orthogonalities). Each leaves the set of solutions the paper's, modulo null sets.
Disagreements with the author's review (shown 2026-10-19T03:45:53Z): none
