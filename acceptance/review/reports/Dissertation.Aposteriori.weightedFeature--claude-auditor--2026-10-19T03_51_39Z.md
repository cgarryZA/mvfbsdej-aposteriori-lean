### B:rem:benchreg-inf, B:rem:finiteinf, B:sec9:second-moments, B:ssec:infmark: Dissertation.Aposteriori.weightedFeature
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash d8a1e1d3a7fab713b26f8cf09969adfb (pl-fp-v1:207f72083d02e2dd5a71f7a10c8b9116f51f8d670568919076e56143b9ec7005)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:39Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:31Z):
# Reading (locked): def weightedFeature

Paper notion: §8.1.5: q_j(e) := e * phi_j(e), with phi_j the orthonormal cosine basis of
L^2([0,1], de) of §8.1.4 (continuous marks): phi_0 = 1, phi_j(e) = sqrt(2) cos(j pi e), j>=1
(§9: phi_2(e) = sqrt2 cos(2 pi e)). Feature span V_J = span{q_0,...,q_{J-1}}, J=4. With nu =
Lambda e^{-2} de on (0,1], <q_j,q_k>_{L^2(nu)} = Lambda delta_{jk}.
Faithful Lean definition: the real function e |-> e * phi_j(e) on the mark space (0,1] (or on R,
used only on (0,1]), with phi_j exactly the normalised cosine basis (phi_0 = 1, not sqrt2; phi_j =
sqrt2 cos(j pi e)), indexed j in N (or Fin J with J = 4), possibly bundled as an element of
L^2(nu) (memLp follows since |q_j| <= sqrt2 e and int e^2 dnu = Lambda < inf). Wrong normalisation
(e.g. sqrt2 on phi_0, or cos(2 pi j e)) would change the Gram from Lambda I and be unfaithful.
Comparison (verdict recorded 2026-10-19T03:47:05Z):
# Comparison: def weightedFeature (Dissertation/Aposteriori/CutoffCompletion.lean:61-63)

Lean: weightedFeature j e := e * cosBasis j e, cosBasis j e := if j = 0 then 1 else sqrt 2 * cos (j pi e)
(CutoffCompletion.lean:58-59).
Against my reading: q_j(e) = e phi_j(e) with phi_0 = 1, phi_j = sqrt2 cos(j pi e), the orthonormal cosine
basis of L^2([0,1], de) (§8.1.4; §9: phi_2 = sqrt2 cos(2 pi e)). Normalisation and frequencies match.
Defined on R (used against nuInf, carried by (0,1]); indexed by j : N, with J = 4 chosen at the use
sites (markGram ... 4, Fin 4). Not bundled in L^2(nu); membership is a separate claim (sec8_infmark_gram).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:51:32Z): none
