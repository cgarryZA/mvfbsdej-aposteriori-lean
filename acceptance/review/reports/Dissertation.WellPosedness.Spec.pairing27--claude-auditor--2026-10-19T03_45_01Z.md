### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:mono, B:ass:offdiag, B:conv:nodewise, B:cor:uniq, B:discussion, B:eq:intro-equiv, B:intro:equiv, B:lem:contstep, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec:contres, B:ssec:fulllaw-setup, B:ssec:lqinv, B:ssec:nonlinear-mean, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.Spec.pairing27
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ede49a3a3551d3de0749c24d2bf7198b (pl-fp-v1:7ef1c9d19252b431821d610904ff48d1f11792c940c40feb0884a82deb48000e)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:45:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:20Z):
Reading of def:Dissertation.WellPosedness.Spec.pairing27
Paper notion: the integrand of the left side of (2.7) / Ass 2.5 interior:
 <db, G^T dY>_{R^n} + <dsigma, G^T dZ>_F + <-df, G dX>_{R^m} + int_E <dh(e), G^T dU(e)>_{R^n} nu(de),
the last being the L^2(nu;R^n) inner product <dh, G^T dU>; d psi = psi(t,Theta,mu)-psi(t,Theta',mu')
(pointwise in omega for the random version; or for points theta, theta' and laws mu, mu').
Frobenius pairing <A,B>_F = tr(A^T B) = sum_{ij} A_ij B_ij for n x d matrices; G^T dZ the matrix
product G^T (n x m) times dZ (m x d); G^T dU the pointwise (in e) application, an element of
L^2(nu;R^n). Signs: +<db,..>, +<dsigma,..>, -<df, G dX>, +int<dh,..>.
Faithful Lean: exactly that sum, with the L^2(nu) inner product (not a pointwise-in-e quantity, not
a sup) and Frobenius pairing (equivalently the Euclidean inner product of the flattened matrices).
Comparison (verdict recorded 2026-10-19T03:43:10Z):
Lean: pairing27 G C t θ θ' μ μ' := ⟪δb, GX Gᵀ δY⟫ + ⟪δσ, GZ Gᵀ δZ⟫ + ⟪−δf, GX G δX⟫
  + ∫ e, ⟪C.h t θ μ e − C.h t θ' μ' e, GX Gᵀ (θ.2.2.2 e − θ'.2.2.2 e)⟫ ∂ν,
GX Gᵀ : ℝᵐ → ℝⁿ is y ↦ Gᵀy; GZ Gᵀ : ℝ^{m×d} → ℝ^{n×d} is z ↦ Gᵀz column by column (Kronecker
Gᵀ ⊗ I_d), and the Euclidean inner product on Fin n × Fin d is the Frobenius pairing.
Against my reading: four terms with the printed signs -- yes; Frobenius pairing -- yes; the jump
term is ∫_E ⟨δh(e), Gᵀ δU(e)⟩ ν(de), the L²(ν;ℝⁿ) inner product ⟨δh, GU Gᵀ δU⟩ (pointwise
representatives of the Lp elements under the ν-integral; the integral does not depend on the
representatives, and the integrand is integrable as a product of two L² functions, so no Bochner
junk) -- yes. Defined at points θ, θ' and laws μ, μ' (the random version is its composition with
the inputs, as used in Mono27At).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:44:04Z): none on substance. The author's review shown by `rv.py author` for this declaration has no text beyond its marker, so it
records no reading to compare; my comparison (recorded with the verdict) is the only written one.
