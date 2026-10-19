### B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.estimator
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 90c7da7cd6a80a0b5335617081dba260 (pl-fp-v1:89d87ac2070556b6b2341b1385155ae12d9b111e0dad82028d5db67e1202221f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:04:07Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:35Z):
# Reading: def TrainBatch.estimator — Epi^train

Paper (body.tex 1588-1590 with Definition 3.x, (B:eq:Epi)): Epi^train is (B:eq:Epi) with the
interior coefficients evaluated at the batch empirical laws muhat_i, i<N, and the terminal
datum at rhohat_N (batch empirical law of Xhat_N):
  Epi^train = E|r_0^X|^2 + E|r_T^Y|^2 + max_{0<=i<=N-1} E|C_i^X|^2 + max_{0<=i<=N-1} E|C_i^Y|^2,
  r_0^X = Xhat_0 - xi_0,  r_T^Y = Yhat_N - g(Xhat_N, rhohat_N),
  C_i^X = Xhat_{i+1} - Xhat_0 - sum_{j<=i}(bhat_j tau + sigmahat_j DeltaW_j + int hhat_j dNt_j),
  C_i^Y = Yhat_{i+1} - Yhat_0 + sum_{j<=i}(fhat_j tau - Zhat_j DeltaW_j - int Uhat_j dNt_j)
          - Mhat_{i+1},  Mhat = 0,
with E the batch mean over the training particles (the same E as in L).

A faithful Lean definition: exactly these four terms, with squared norms, batch means, the two
maxima over i = 0..N-1 (a max of E|.|^2, not E of a max, and not a sum), coefficients at the
same-batch laws, and Mhat = 0. Cumulative residuals may be written as partial sums of the
per-step residuals (equal by telescoping). Edge case: for N = 0 the max over an empty range is
junk; the paper has N >= 1, so a hypothesis N >= 1 or a sup-with-0 convention is harmless
(all terms are >= 0).
Comparison (verdict recorded 2026-10-19T03:47:43Z):
# Comparison: def TrainBatch.estimator vs reading r11

Lean (value in [0, infinity]):
  (1/B) sum_b ( sum_a E|X^(b)_{a,0} - xi_0^(b)_a|^2 + sum_c E|mismatch_c^(b)|^2 )
  + sup_{i : Fin N} (1/B) sum_b sum_a E|resX^(b)_{i,a}|^2
  + sup_{i : Fin N} (1/B) sum_b sum_c E|resY^(b)_{i,c}|^2,
E = lintegral against the measure mu. With "E" of the paper's training = (1/B) sum_b of the
expectation, the four terms are E|r_0^X|^2, E|r_T^Y|^2 (mismatch = Y_N - g(X_N, rhohat_N)),
max_{i<N} E|C_i^X|^2 and max_{i<N} E|C_i^Y|^2, with C^X, C^Y at the same-batch laws and Mhat = 0.
The maxima are of the averaged second moments (max of E, not E of max, not sums): matches.
Squared Euclidean norms are written as coordinate sums. Finset.univ.sup over Fin N in
[0, infinity] is the max for N >= 1 (and 0 for N = 0, never used: statements carry [NeZero N]).
Representation: the expectation is against an arbitrary measure mu (batch mean at a Dirac mass
of the realised batch), [0, infinity]-valued (no Bochner junk). Matches the reading.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the paper's training expectation "E" is (1/B) sum_b of a lintegral
against a measure mu on the sample space; at mu = Measure.dirac of the realised batch it is the
batch mean, so the definition specialises to the paper's Epi^train; (2) values in [0, infinity]
(lintegral of ofReal of squares) instead of reals — no junk value, and finite at a Dirac mass;
(3) squared Euclidean norms written as sums over coordinates; (4) the max over i is Finset.sup
in [0, infinity], equal to the max for N >= 1, which every use assumes.
Disagreements with the author's review (shown 2026-10-19T04:03:52Z): Minor imprecision only: the review says "the batch average over the particles standing for the
expectation", but the definition takes both the particle average (1/B) sum_b AND a lintegral
against an arbitrary measure mu; the paper's training expectation (the batch mean) is the instance
mu = Dirac mass at the realised batch, and at a probability measure it is the population
expectation of the batch average. Also N >= 1 is needed for the two Finset.sup terms to be maxima
(0 for N = 0); every use carries [NeZero N]. No disagreement on the content.
