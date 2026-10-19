### B:abstract, B:app:inv-admiss, B:ass:offdiag, B:ass:reg, B:conv:nodewise, B:discussion, B:lem:freezing-error, B:prop:discerr, B:rem:cont-rate, B:rem:finiteinf, B:rem:nodewise, B:rem:omega-verify, B:rem:zfeedback, B:ssec:lqinv, B:subsec:fulllaw, B:thm:cont: Dissertation.Aposteriori.CoeffTimeRegular
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 145d861072a31e226301c0b656fd1b6c (pl-fp-v1:0a6aa477256f6790db2e19f38f7adab56e22d7661376aa2787dc8d1d3db42961)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:57Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:18Z):
Reading of def:Dissertation.Aposteriori.CoeffTimeRegular
Paper notion: Assumption 5.4 (B:ass:reg), "Coefficient time-regularity": the common growth-weighted
time-modulus omega(tau) of eq. (B:eq:omega) of the interior coefficients b, sigma, h, f vanishes as
tau -> 0.
Faithful Lean: a Prop on the coefficient data (b,sigma,h,f on [0,T] x H x P_2(H)) saying
omega(tau) -> 0 as tau -> 0+ (Filter.Tendsto coeffModulus (nhdsWithin 0 (Ioi 0)) (nhds 0), or
along tau -> 0 with tau>0). It must use the genuine omega (see coeffModulus): if omega is
R-valued via sSup/iSup, the unbounded/infinite case must not be read as 0 (junk value), otherwise
the predicate would be satisfied by coefficients that are not time-regular. With an ENNReal
modulus, tendsto 0 forces finiteness for small tau, as the paper's assumption implies.
It concerns only b,sigma,h,f (not g, which has no time argument). It must not add continuity in
theta or mu, nor a rate.
Comparison (verdict recorded 2026-10-19T03:40:37Z):
Lean: CoeffTimeRegular T C := Tendsto (timeModulus T C) (𝓝[>] 0) (𝓝 0), timeModulus valued in
ℝ≥0∞ (max over b, σ, h, f of coeffModulus, the growth-weighted sup over s,t in [0,T], |t-s| <= τ,
θ in H, μ in P₂(H)).
Against my reading: omega(tau) -> 0 as tau -> 0+ (𝓝[>] 0) -- yes; only b, σ, h, f (not g) -- yes;
the modulus is ENNReal-valued so an unbounded sup is ⊤, not a junk 0 -- yes, and Tendsto to 0 in
ℝ≥0∞ forces finiteness for small tau, as the paper's assumption does; no continuity in θ/μ and no
rate added -- yes. Docstring says "Assumption 6.4": that is the correct number (section 6 is the
continuous-time estimate); my reading's "5.4" was my miscount, immaterial.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:44:01Z): none
