### B:rem:lawplugin: Dissertation.PaperSpec.B.rem_lawplugin_sample_split
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba183f486fee2ee9818 (pl-fp-v1:05d5159d10bcc8ee8a4c0ae8b16351ebbcfdbba5c89c3dcda7eb29f4ea63b51d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:03Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:19Z):
Reading for spec:Dissertation.PaperSpec.B.rem_lawplugin_sample_split (Remark C.3: an
independent scoring batch is conditionally unbiased for each residual second moment). Source
appendices.tex:902-906 and §8.2 (split-sample protocol, body.tex:1521-1534).

Paper: the pilot law ϱ^A is estimated on batch A; residuals are scored on an independent batch
B; "the empirical means then estimate E_π^plug(ϱ^A)". Each term of E_π^plug(ϱ) (E|r_0^X|^2,
E|r_T^Y|^2, E|C_i^X|^2, E|C_i^Y|^2 for each i) is a second moment E|R(ϱ, ω)|^2 of a residual
computed from one trajectory with the law input frozen at ϱ.
Faithful statement: let A (pilot data) and B_1..B_K (scoring trajectories) be random elements
with A independent of (B_1..B_K), B_k identically distributed (i.i.d. given A), ϱ^A = ϱ(A)
measurable; let R(ϱ, b) be a jointly measurable residual with E|R(ϱ, B_1)|^2 < ∞; define
F(ϱ) := E|R(ϱ, B_1)|^2 (population second moment at frozen law ϱ). Then
   E[ (1/K) Σ_{k=1}^K |R(ϱ^A, B_k)|^2 | σ(A) ] = F(ϱ^A)  a.s.
(conditional unbiasedness), for each residual term separately ("for each residual second
moment" — not for the max over i, whose empirical version is biased). Hypotheses needed:
independence of A and B, identical distribution of the B_k, measurability and integrability;
K >= 1. A version with K = 1 (single scoring sample) is the core; general K follows by
linearity. A statement with E[·] (unconditional) only would be weaker (narrower conclusion).
Comparison (verdict recorded 2026-10-19T03:53:27Z):
Comparison for spec:Dissertation.PaperSpec.B.rem_lawplugin_sample_split (PaperSpec/B/AppCStatistics.lean:29-37).

Lean: ∀ probability spaces (Θ, Q), (Ξ, P), ∀ F : Θ → Ξ → ℝ measurable with uncurry F ∈ L¹(Q ⊗ P):
  E_{Q⊗P}[F | σ(first coordinate)] = (p ↦ ∫ F(p.1, x) dP(x))  (Q⊗P)-a.e.
Against my reading:
- Independence of the pilot data A and the scoring batch B is encoded by the product law Q ⊗ P on
  Θ × Ξ; the conditioning σ-algebra is σ(A) (comap fst). ✔
- Conclusion: the conditional expectation given the pilot equals the expectation over the scoring
  batch with the pilot frozen — the conditional-unbiasedness ("freezing") identity, a.e. ✔
- It is stated for an arbitrary integrable F, not for residual second moments: broader. The printed
  claim is the instance Θ = pilot-batch space with its law Q, ϱ^A = ϱ(θ) measurable, Ξ = Ξ₀^K the
  scoring batch of K i.i.d. trajectories with P = P₀^{⊗K}, and F(θ, ξ) = (1/K) Σ_k |R(ϱ(θ), ξ_k)|² for
  one residual term R (r₀^X, r_T^Y, C_i^X or C_i^Y at a fixed i): then ∫ F(θ,·) dP = E_{P₀}|R(ϱ(θ),·)|²,
  the corresponding term of E_π^plug(ϱ^A), by linearity and identical distribution — so the batch mean
  is conditionally unbiased for each residual second moment. (With K = 1 the instance is immediate.)
  The docstring correctly excludes the max over nodes. ✔
- Hypotheses: measurability and integrability — met by squared residuals of square-integrable
  candidates. The recorded witness (θ·x under N(0,1) ⊗ N(0,1)) is a generic instance rather than a
  residual, but it does show the hypotheses can be met; not vacuous.
Verdict: broader (instantiation above).
Witness: —
Verdict: broader — The proposition is the abstract freezing lemma for an arbitrary integrable F on a product of two
probability spaces. Instantiation giving the printed claim: Θ the pilot-batch space with law Q,
ϱ^A = ϱ(θ) measurable; Ξ = Ξ₀^K the independent scoring batch with P = P₀^{⊗K} (i.i.d. scoring
trajectories); F(θ, ξ) = (1/K) Σ_k |R(ϱ(θ), ξ_k)|² for one residual R (r₀^X, r_T^Y, C_i^X or C_i^Y at
fixed i). The proposition gives E[F | σ(A)] = ∫ F(θ,·) dP a.e., and ∫ F(θ,·) dP = E_{P₀}|R(ϱ(θ),·)|²
(the term of E_π^plug(ϱ^A)) by linearity and identical distribution of the scoring trajectories.
Disagreements with the author's review (shown 2026-10-19T03:58:23Z): Minor (label): the author calls it faithful; I record it as broader, since the proposition is the
abstract freezing lemma for an arbitrary integrable F on a product of two probability spaces. The
printed claim needs the instantiation (pilot θ ~ Q, scoring batch Ξ₀^K with P = P₀^{⊗K},
F(θ, ξ) = (1/K) Σ_k |R(ϱ(θ), ξ_k)|² for one residual term) plus the linearity/identical-distribution
step ∫F(θ,·) dP = E_{P₀}|R(ϱ(θ),·)|²; the author's correspondence leaves that step implicit. The
recorded witness (θ·x with Gaussian samples) shows the hypotheses can be met but is not a residual
second moment.
