### B:app:wp, B:eq:pbwd, B:eq:pfwd, B:lem:contstep, B:prop:pert: Dissertation.CoupledFBSDEJ.HVecPert.fwd
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash e75ef97f23de391474e6adb4a0146ee0 (pl-fp-v1:6c9346d3ed1c11ef21fbdcb0fdc0c2ebe36c7af41aab42741a9e9087df4a1048)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:46:54Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:33:37Z):
READING (locked before Lean) -- def:Dissertation.CoupledFBSDEJ.HVecPert.fwd
Paper notion: the forward half (chi, gamma, eta) of the source. Faithful projection: returns
exactly the drift chi_i (R^n), Brownian gamma_i (R^{n x d}) and jump eta_i (L^2(nu;R^n))
perturbations.
Comparison (verdict recorded 2026-10-19T03:45:42Z):
COMPARISON -- def:Dissertation.CoupledFBSDEJ.HVecPert.fwd (projection)
Lean: HVecPert D n m → Fin n → HFwdPert D: for each forward coordinate a its (χ_{a,·}, γ_{a,·}),
γ_{a,i} carrying the a-th row of γ_i and the a-th coordinate of η_i. Exactly the forward half of
the source, coordinatewise. Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:45:52Z): none
