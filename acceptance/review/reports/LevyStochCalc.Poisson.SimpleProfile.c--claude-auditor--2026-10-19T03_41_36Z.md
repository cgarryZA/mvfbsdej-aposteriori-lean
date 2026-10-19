### B:abstract, B:app:wp, B:cor:uniq, B:def:Dpi, B:def:incr-adm, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:kw, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec3:kw-unique, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:sec:scheme, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: LevyStochCalc.Poisson.SimpleProfile.c
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 915f21eb2584394276af85b7fe38ed48 (pl-fp-v1:1d250ca76ce8ba4637ef00235b6bd088cec778aa3a5b266cd45f5405b093f9cd)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:36Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:40Z):
Reading for def:LevyStochCalc.Poisson.SimpleProfile.c (locked before any Lean).

The projection giving the coefficients c_k (k < K) of a simple mark profile
a = sum_{k<K} c_k 1_{B_k}. Faithful iff it is a family of real (or R^m) numbers indexed like B.
Deterministic constants (the profile is a deterministic function of the mark); random
F_{t_i}-measurable integrands are a separate layer.
Comparison (verdict recorded 2026-10-19T03:40:19Z):
Comparison for def:LevyStochCalc.Poisson.SimpleProfile.c: projection c : Fin self.K -> R, real
deterministic coefficients indexed like B. Matches the reading. Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:40:27Z): none
