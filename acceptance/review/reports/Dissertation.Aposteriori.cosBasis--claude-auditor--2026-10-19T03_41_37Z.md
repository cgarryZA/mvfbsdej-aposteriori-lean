### B:rem:benchreg-inf, B:rem:finiteinf, B:sec9:second-moments, B:ssec:contmark, B:ssec:infmark, B:ssec:matched: Dissertation.Aposteriori.cosBasis
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash d8a1e1d3a7fab713676e78c941d8a7db (pl-fp-v1:2d23120a685b9ae13fd022183b3be1e5aae97816d98847b6fb74c6767652c5e3)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:37Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:41Z):
Reading for def:Dissertation.Aposteriori.cosBasis (locked before any Lean).

Paper notion (body.tex §8.1.4 l.1377: "Candidate U-fields are represented in the orthonormal
cosine basis of L^2([0,1], de)"; §8.1.5 l.1401: "Writing phi_j for the cosine basis of
Section 8.1.4, the weighted features q_j(e) := e phi_j(e) have Gram Lambda I"; §9.1.7 l.1980:
"U_perp denotes phi_2(e) = sqrt2 cos(2 pi e), orthogonal to chi in L^2(nu)"; chi(e) =
1 + (sqrt2/2) cos(pi e) = phi_0 + phi_1/2).
The orthonormal cosine basis of L^2([0,1], de) is
   phi_0(e) = 1,   phi_j(e) = sqrt(2) cos(j pi e)  (j >= 1),
indexed from 0 so that phi_2 = sqrt2 cos(2 pi e) as printed (and the feature span
V_J = span{q_0..q_{J-1}} uses indices 0..J-1).
A faithful Lean cosBasis : N -> R -> R (or -> (E -> R)) must be exactly this, with:
 * index 0 the constant 1 (NOT sqrt2 cos(0) = sqrt2 - that would break orthonormality);
 * index j >= 1: sqrt 2 * cos (j * pi * e) (Real.cos, radians, factor pi, not 2 pi j);
 * defined for e in [0,1] (values outside [0,1], or on the infinite-activity mark space (0,1],
   are irrelevant if every use restricts to the mark space);
 * orthonormality is w.r.t. Lebesgue de on [0,1]; under nu = Lambda de the Gram is Lambda I
   (that is a property, not part of the definition).
An off-by-one indexing (phi_1 = 1, phi_2 = sqrt2 cos(pi e)) would make "phi_2" in Lean differ
from the paper's phi_2 and would mismatch the U_perp direction.
Comparison (verdict recorded 2026-10-19T03:40:20Z):
Comparison for def:Dissertation.Aposteriori.cosBasis:
cosBasis j e = if j = 0 then 1 else sqrt 2 * cos (j * pi * e), j : N, e : R.
Against the reading: phi_0 = 1 (not sqrt2), phi_j = sqrt2 cos(j pi e) for j >= 1, indexed from 0 so
phi_2 = sqrt2 cos(2 pi e) as printed (U_perp, l.1980) and chi = phi_0 + phi_1/2; radians via
Real.cos, factor j pi. Defined on all of R; the paper uses it on [0,1] (continuous marks) and on
(0,1] (weighted features q_j = e phi_j), where it is the orthonormal cosine basis of L^2([0,1], de).
Values outside [0,1] are never used by a mark-space integral.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:40:28Z): none
