### B:fig:inventory-components: Dissertation.PaperSpec.B.sec9_inventory_components
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba111215eab139b3c98 (pl-fp-v1:ac09c4be252f99ed0228d1c5b858554b5e7770aa3a0c054dfde750f5efff37c2)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:08:06Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:41Z):
Reading (locked before any Lean): sec9_inventory_components — Figure 9 caption (body.tex:2137-2141).

Claim: D_pi = D_X + D_Y + D_Z + D_U + D_M as in (1.2), with D_X = max_i E|dX_i|^2, D_Y =
max_i E|dY_i|^2, D_Z = sum_i tau E|dZ_i|^2, D_U = sum_i tau E||dU_i||^2_{L2(nu)} =
sum_i tau nu(E) E|U^_i - U^pi_i|^2 (for jump integrands constant in the mark, nu(E) < infinity), and
D_M = E|M^_N - M^pi_N|^2 = 0 since M^ = M^pi = 0.
Faithful statement: for any two tuples (inventory: scalar, single/finite mark space with finite
nu(E)) whose U-components are constant in the mark (U_i(e) = u_i) and whose M-components vanish,
D_pi (as defined in (1.2)) equals the five-term sum with D_U given by the nu(E)-weighted scalar
formula and D_M = 0. Needs finite nu(E) and the genuine L^2(nu) norm ||c||^2 = nu(E) |c|^2 for
constants. Square integrability for the expectations to be genuine. Dimension: scalar (or
|.|^2 Euclidean in R^m).
Comparison (verdict recorded 2026-10-19T03:54:37Z):
Comparison: sec9_inventory_components (Sec9InventoryComponents.lean:31-55).
- Setting: standing basis, finite nu, tau = T/N, any n, m, d (broader than the scalar inventory),
  any two elements Theta, Theta' of S_pi (candidate and exact) — broader.
- Hypotheses: jump components constant in the mark, U_ci(omega) = Lp.const (u_ci(omega)) (and the
  same for Theta'), and M components identically 0 for both — the figure's "M^ = M^pi = 0" and
  constant-in-mark integrands (single-mark / scalar Poisson inventory model).
- Conclusion: Dpi (definition (1.2)) = D_X + D_Y + D_Z + D_U + D_M with D_X, D_Y the node maxima,
  D_Z = sum_i tau sum_c E|dZ|^2 (Frobenius rows), D_U = sum_i tau nu(E) sum_c E|u - u'|^2, D_M the
  terminal M energy, and D_M = 0. Exactly the caption's decomposition and formulas.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:08:00Z): none
