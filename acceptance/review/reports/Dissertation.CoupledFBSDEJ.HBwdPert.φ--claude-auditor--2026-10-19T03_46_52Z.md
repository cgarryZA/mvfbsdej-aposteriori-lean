### B:app:wp, B:eq:pbwd, B:eq:pfwd, B:lem:contstep, B:prop:pert: Dissertation.CoupledFBSDEJ.HBwdPert.φ
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 71d6f1b96077738b33e0977e7473bdd8 (pl-fp-v1:641f0c01b360eb6d4648d8f10528c194ba561b7916df45c23743ae7558dd3be9)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:46:52Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:33:35Z):
READING (locked before Lean) -- def:Dissertation.CoupledFBSDEJ.HBwdPert.φ
Paper notion: the generator perturbation phi_i in R^m, F_{t_i}-measurable, square-integrable,
i = 0..N-1, entering (3.4) as + phi_i tau. A faithful projection returns, for each node i, an
R^m-valued (Euclidean) random variable on Omega; adaptedness/integrability imposed by the
structure or by the quantifying predicate.
Comparison (verdict recorded 2026-10-19T03:45:40Z):
COMPARISON -- def:Dissertation.CoupledFBSDEJ.HBwdPert.φ (projection)
Lean: HBwdPert D → Fin N → Ω → ℝ, the driver-defect field, F_{t_i}-adapted and L² by the
structure; it enters the backward relation as -τ (f - φ) = -f τ + φ τ, the paper's + φ_i τ.
Coordinate c of the paper's φ_i (representation of the structure). Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:45:50Z): none
