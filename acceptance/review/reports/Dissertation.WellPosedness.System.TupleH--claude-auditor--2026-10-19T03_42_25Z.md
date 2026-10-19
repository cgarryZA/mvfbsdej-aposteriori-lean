### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:integ, B:ass:lip, B:ass:mono, B:ass:offdiag, B:ass:reg, B:conv:nodewise, B:cor:uniq, B:def:Epi, B:def:diag, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:mvfbsdej, B:eq:pbwd, B:eq:pfwd, B:eq:training-backward-bound, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:law, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:fulllaw-dissipation, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:sec2:progressive, B:sec2:reps, B:sec2:rsz-reduction, B:sec2:single-null-set, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:contres, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.WellPosedness.System.TupleH
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash fd49e3c7112f4155a292d8ceeae04f54 (pl-fp-v1:8298b17d4c5d53a77d5b607075522d337e9ca09119fb25c45e988d9b2c376b51)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:25Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:53Z):
Reading for def:Dissertation.WellPosedness.System.TupleH (locked before any Lean is seen)

Paper notion (body.tex §2.3, l.168-171): the Hilbert product state space
   H := R^n x R^m x R^{m x d} x L^2(nu; R^m),
with points theta = (x,y,z,u); laws of tuples are probability measures on H (Borel
sigma-algebra), P_2(H) those with finite second moment; norms: Euclidean on R^n, R^m,
Frobenius on R^{m x d}, L^2(nu) on the last factor; W_2 on P_2(H) is computed with the
Hilbert norm |theta|^2 = |x|^2 + |y|^2 + |z|_F^2 + ||u||^2_{L^2(nu)} (Lemma 2.6 uses
exactly the sum of squares). nu is a sigma-finite countably generated measure, so L^2(nu) is
separable and H is a separable Hilbert space.

A faithful Lean "TupleH" must be:
- the product of EuclideanSpace R (Fin n), EuclideanSpace R (Fin m), a representation of
  m x d matrices, and Lp R^m 2 nu (MeasureTheory.Lp (EuclideanSpace R (Fin m)) 2 nu) — the
  L^2(nu) factor must be the a.e.-class space, R^m-valued (not R^n, not scalar);
- with a measurable-space structure that is the Borel sigma-algebra of the product
  topology (for separable factors this equals the product of Borel sigma-algebras);
- with a norm/distance such that the W_2 used for laws is the paper's (sum of squares) or
  an equivalent one; if Lean's product uses the sup norm (Prod/Pi default), the W_2
  computed from it differs from the paper's by a factor in [1, 2] — a representation choice
  that changes constants but not qualitative statements; it would matter for any exact
  constant (e.g. Lemma 2.6 with constant 1). Record which is used. An inner-product
  structure (WithLp 2 product) would match the paper's Hilbert product exactly.
Comparison (verdict recorded 2026-10-19T03:41:13Z):
Comparison for def:Dissertation.WellPosedness.System.TupleH (System/Tuple.lean:132-136)

Lean: TupleH ν n m d := Tuple (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
(EuclideanSpace ℝ (Fin m × Fin d)) (Lp (EuclideanSpace ℝ (Fin m)) 2 ν) = ℝⁿ × ℝᵐ × ℝ^{m×d} ×
L²(ν;ℝᵐ) as an iterated Prod.

Against the reading:
- Factors: Euclidean ℝⁿ, ℝᵐ ✓; m×d matrices on index pairs with the Frobenius norm ✓;
  L²(ν;ℝᵐ) as the a.e.-class space Lp, ℝᵐ-valued ✓.
- Measurable structure: the Prod (product) σ-algebra of the Borel σ-algebras, with the scoped
  Borel instance lpMeasurableSpace on Lp. For a countably generated E and σ-finite ν (the
  paper's setting) Lp is second countable, so the product σ-algebra is the Borel σ-algebra of
  H. ✓ (For non-countably-generated E it may be smaller than Borel(H); outside the paper's
  setting.)
- Norm: Prod carries the maximum of the four channel norms, not the paper's Hilbert norm
  (|x|²+|y|²+|z|²_F+‖u‖²)^{1/2}; max ≤ Hilbert ≤ 2·max. Hence W₂ on P2(TupleH) (cost ‖θ−θ'‖²)
  lies in [½, 1] × the paper's W₂, and P2(TupleH) is the same set as P_2(H). As the reading
  said, this changes constants but not qualitative statements; any proposition with an exact
  printed constant that involves W₂ on H must be checked individually (an upper bound by W₂
  becomes stronger, a lower bound weaker). The module docstrings record this, and the
  repository also has a Hilbert-norm realisation (TupleL2, w2H) for exact statements.
- No inner product on H itself (Prod has none); all pairings of the paper are channelwise, so
  nothing requires one.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) H is the iterated product with the maximum of the four channel norms
instead of the paper's Hilbert norm; the two are within a factor 2 (max ≤ Hilbert ≤ 2·max), so
P2(H) is the same set of laws and W₂ computed on TupleH lies between one half of the paper's W₂
and it — harmless for statements whose constants are quantified as functions of L etc. (the
paper's Lipschitz bound at L implies the Lean one at 2L and conversely at L), but each
proposition printing an exact W₂-constant on H must be checked separately (the repository keeps
a Hilbert-norm version w2H for those); (2) the measurable structure is the product σ-algebra with
the Borel σ-algebra on L²(ν;ℝᵐ), which is the Borel σ-algebra of H when E is countably generated
and ν σ-finite (the paper's standing setting); (3) m×d matrices are the Euclidean space on index
pairs (Frobenius norm).
Disagreements with the author's review (shown 2026-10-19T03:41:22Z): Minor disagreement. The author's entry calls TupleH "the space H of the well-posedness paper"
without qualification. As a set, vector space, topology and (under countable generation of E)
Borel space it is; but its norm is Mathlib's product (maximum) norm, not the paper's Hilbert norm
(|x|²+|y|²+|z|²_F+‖u‖²)^{1/2}. The two are within a factor 2, so W₂ on P2(TupleH) lies between
one half of the paper's W₂ and it. The author's own entry for Tuple, and the module docstrings,
record the maximum norm, so this is an omission in the TupleH entry, not a disagreement about the
mathematics. Each proposition that prints an exact W₂-constant on H still has to be checked
against it.
