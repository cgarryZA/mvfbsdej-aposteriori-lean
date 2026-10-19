### B:app:wp, B:lem:contstep: Dissertation.CoupledFBSDEJ.HPerturbation
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 7c4cbbc20569f9c20000000000000000 (pl-fp-v1:2ca1baeaf741ce34fa5b75407ed37cd776a0282d5b33f2cee4628855f9003de4)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:46:53Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:33:36Z):
READING (locked before Lean) -- def:Dissertation.CoupledFBSDEJ.HPerturbation
Paper notion: the perturbation source s = (chi, gamma, eta, phi, zeta) of (3.3)-(3.4), used as
"square-integrable adapted source" of E_lambda in App. A.3 and Lemma A.2:
  chi_i in R^n, gamma_i in R^{n x d}, eta_i in L^2(nu;R^n), phi_i in R^m (F_{t_i}-measurable,
  square-integrable, i < N), zeta in L^2(Omega,F_T;R^m).
A faithful Lean record carries exactly these five channels with these value types (possibly
split as forward half + backward half), measurability/integrability either as fields or imposed
by the quantifying predicate. Any extra fields (e.g. alternative representations such as
"...v" fields) must be determined by, or consistent with, the five channels, or be unused by the
propositions; otherwise the record means more than the paper's source.
Comparison (verdict recorded 2026-10-19T03:45:41Z):
COMPARISON -- def:Dissertation.CoupledFBSDEJ.HPerturbation (CoupledFBSDEJ/HGridStability.lean:60)
Lean: structure over D : HGridDrivers μ N H with χ, φ : Fin N → Ω → ℝ, γ : Fin N → Ω → H,
ζ : Ω → ℝ, each L² and strongly measurable for the node σ-algebra (ζ for ℱ_{t_N}).
Against the reading (the five channels χ, γ, η, φ, ζ with their vector value types):
 * It is the source of the scalar model with H-valued integrands: one forward coordinate and one
   backward coordinate. In this claim's closure it occurs only as HVecPert.fwdPert a (coordinate
   a's forward defects with zero backward defects) and HVecPert.bwdPert c (coordinate c's backward
   defects with zero forward defects), whose fields feed the energies pχ, pγ, pφ, pζ. The vector
   source is HVecPert. Representation choice.
 * γ ∈ H combines the Brownian and jump defects of the coordinate (at H = R^d ⊕₂ L²(ν):
   (row of γ_i, coordinate of η_i)), as in HFwdPert. Representation choice.
 * The derived fields χv, φv, ζv, γv are the L² classes of χ, φ, ζ, γ (determined by them), and
   eγ the energy E‖γ_i‖² -- no independent channels, so the record means exactly the coordinate
   source. ✓ (My reading's worry about independent "...v" channels does not arise: they are
   definitions, not fields.)
 * Adaptedness and L² exactly the paper's (strong measurability = measurability for R and for the
   separable H at the instance). ✓ Index Fin N. ✓
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) The record is the source of one forward and one backward coordinate (scalar χ, φ, ζ); the
paper's vector source is the family over coordinates (HVecPert), and HPerturbation enters this
claim only through fwdPert/bwdPert, i.e. one coordinate at a time with the other half zero, to
compute coordinate energies. (2) The Brownian and jump defects of the coordinate are one field in
H = R^d ⊕₂ L²(ν), an isometric repackaging split back by the cell increment. (3) The "v" objects
and eγ are derived definitions (L² classes, energy), not extra data. The class of admissible data
is the paper's, coordinatewise.
Disagreements with the author's review (shown 2026-10-19T03:45:51Z): none on the mathematics. Process remark: the inductive's legacy hash (7c4cbbc20569f9c2…0000) is
identical to that of HFwdPert, a structure with different fields, so the inductive hash does not
pin the field list; the meaning is pinned only by the hashes of mk and the projections.
