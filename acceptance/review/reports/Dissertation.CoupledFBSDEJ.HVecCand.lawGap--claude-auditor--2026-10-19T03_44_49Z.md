### B:prop:lawbridge, B:rem:lawplugin: Dissertation.CoupledFBSDEJ.HVecCand.lawGap
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 1dc03f1d21ee89524b3f4d4a380ab1b2 (pl-fp-v1:bbaf54870b6eb83344f55bceff05e552e3015812d692a6bc132c6518e284d1e4)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:49Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:58Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecCand.lawGap

Paper notion (Prop C.2): the law error of a law flow rho relative to the candidate's own laws
  W(rho) := max{ max_{i<N} W_2(mu^_i, rho_i), W_2(Law(X^_N), rho_N) },
mu^_i = Law(X^_i, Y^_i, Z^_i, U^_i) in P2(H) (i < N), rho_i in P2(H), rho_N in P2(R^n),
W_2 the 2-Wasserstein distance on P2(H) (H with its Hilbert product norm
|x|^2+|y|^2+|z|_F^2+||u||_{L^2(nu)}^2) and on P2(R^n).
A faithful Lean definition must be this maximum over i in {0,...,N-1} of the interior W_2 gaps
together with the terminal gap, with W_2 the genuine 2-Wasserstein distance (inf over couplings
of (int |x-y|^2 dpi)^{1/2}) for the metric of H, comparing the candidate's own law at the same
node. Edge cases: W_2 between measures not in P2 may be +infinity in ENNReal or junk after
toReal (0) -- harmless if consumers only feed P2 laws (the paper requires rho in P2); the
interior max must not include i = N (Z, U undefined there). If W_2 is replaced by a different
metric (e.g. W_1, or a bound like E|.|^2 of a coupling), it is not the paper's notion.
Comparison (verdict recorded 2026-10-19T03:41:43Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecCand.lawGap
(Lean: Dissertation/Aposteriori/HVecPlugInBridge.lean:132-138)

Lean: max ( sup'_{i in Fin N} w2H (lawFlow i) (rho i) , w2P lawTerm rho_N ).
Against the reading:
* Interior part: max over i in {0,...,N-1} (Fin N; i = N excluded, where Z, U are undefined) of
  W_2(mu^_i, rho_i), mu^_i = lawFlow i = lawP2 mu (nodeState i) = Law(X^_i, Y^_i, Z^_i, U^_i) on H
  (unit 22; the node state is square integrable, so lawP2 is the genuine image measure). OK.
* w2H mu mu' = w2 (mu.law.map toL2) (mu'.law.map toL2): TupleH carries the max-of-channels norm,
  so the distance is computed after the isometric-up-to-norm relabelling toL2 into the L^2
  product, i.e. W_2 for the Hilbert norm (|x|^2+|y|^2+|z|_F^2+||u||^2)^{1/2} of the paper.
  w2 = sqrt(toReal(inf over couplings gamma (both marginals fixed, IsCoupling) of
  int |p1-p2|^2 dgamma)), the genuine 2-Wasserstein distance; finite on P2 laws so toReal has no
  junk. OK.
* Terminal part: W_2(Law(X^_N), rho_N) on R^n with the Euclidean norm (w2P, lawTerm = law of
  xAt (Fin.last N), unit 23). OK.
* [NeZero N] makes the max over nodes non-degenerate (N >= 1, as in the paper).
Representation choice (harmless): the Hilbert-norm W_2 on P2(H) is realised by pushing the laws
forward along toL2, because the Lean type of H is normed by the max of the channel norms.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — The Lean tuple space TupleH is normed by the max of the channel norms, so the paper's W_2 on
P2(H) (for the Hilbert norm) is computed as w2H = w2 of the images of the two laws under toL2,
the identity map into the L^2 product of the channels. This is exactly the paper's distance;
the rest (max over i < N of interior gaps, Euclidean W_2 of the terminal laws) is literal.
Disagreements with the author's review (shown 2026-10-19T03:44:42Z): No disagreement on meaning. The review could add that the W_2 on P2(H) is the Hilbert-norm one,
computed as w2H via the pushforward along toL2 (the Lean type of H carries the max-of-channels
norm, for which W_2 would differ).
