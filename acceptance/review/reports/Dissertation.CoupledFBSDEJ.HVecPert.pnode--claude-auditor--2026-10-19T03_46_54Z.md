### B:app:wp, B:lem:contstep: Dissertation.CoupledFBSDEJ.HVecPert.pnode
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 84166bd1da98ae25c05ffb8bb8186871 (pl-fp-v1:b1bb70a66b6a97f304849565fbed8a567e3c1e5233898fa35fc6636cc220d869)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:46:54Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:33:37Z):
READING (locked before Lean) -- def:Dissertation.CoupledFBSDEJ.HVecPert.pnode
Paper notion: the per-node integrand of the perturbation norm P_pi / src norm:
  E[ |chi_i|^2 + |gamma_i|_F^2 + ||eta_i||_{L^2(nu)}^2 + |phi_i|^2 ]   (node i < N),
possibly with the factor tau. Faithful iff it is this per-node quantity (all four interior
channels, with the paper's norms), so that sum_i tau * pnode(i) (+ E|zeta|^2) is the src norm.
Comparison (verdict recorded 2026-10-19T03:45:42Z):
COMPARISON -- def:Dissertation.CoupledFBSDEJ.HVecPert.pnode (HGridVectorStabilityPert.lean:88)
Lean: pnode i := pχ i + pγ i + pφ i = E|χ_i|² + Σ_a E‖γ_{a,i}‖²_H + E|φ_i|², without τ. At the
Lévy drivers Σ_a E‖γ_{a,i}‖² = E[|γ_i|²_F + ‖η_i‖²_{L²(ν;Rⁿ)}], so pnode is the paper's per-node
integrand E[|χ_i|² + |γ_i|²_F + ‖η_i‖²_{L²(ν)} + |φ_i|²], all four interior channels, and
Σ_i τ pnode i = 𝒫 (normSq). Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:45:52Z): none
