### B:app:inv-admiss: Dissertation.PaperSpec.B.app_inventory_reported_constants
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1dee16c1e3a413685 (pl-fp-v1:0df2cb89af486dbb82ec78c46978cf629414c8a954fe86eb19576d01a165bf24)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:57Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:18Z):
Reading of spec:Dissertation.PaperSpec.B.app_inventory_reported_constants
Clause: "The reported inventory coercivity floors and the G-injective reliability branch."
Source: appendices.tex App D.2 (B:app:inv-admiss), with the model of body.tex §B:ssec:lqinv.

Setting. Scalar n=m=d=1, G=1 (c_G=1, ||G||=1), standing Brownian-Poisson basis; the paper's
inventory has N a Poisson process of rate nu(E) (finite activity, constant-in-mark h0); a statement
over a general sigma-finite nu (h(e)=h0 on E) is broader and acceptable if the paper's case is an
instance. Horizon T>0 arbitrary. Parameters kappa, abar, sigma0, h0 real and arbitrary (the text
says "under cost-positivity Q, Qbar, R, Q_T, Qbar_T > 0 alone"): no sign condition on kappa, abar,
sigma0, h0 may be added.

Coefficients (law-consistent, full-tuple law mu with X-mean mbar_X(mu), Y-mean mbar_Y(mu)):
  b(t,theta,mu) = -kappa x - abar mbar_X(mu) - y/R,  sigma = sigma0, h(e) = h0,
  f(t,theta,mu) = -kappa y - abar mbar_Y(mu) + Q (x - mbar_X(mu)) + Qbar mbar_X(mu),
  g(x,rho)      = Q_T (x - mean rho) + Qbar_T mean rho.
(Sign of f: -dY = [-kappa Y - abar E Y + Q(X-m) + Qbar m]dt - ..., i.e. dY = -f dt + ..., matching
-delta f = kappa dY + abar ybar - Q(dX - xbar) - Qbar xbar in App D.2.)

Hypotheses: Q>0, Qbar>0, R>0, Q_T>0, Qbar_T>0 (nothing else).

Conclusion (what the clause reports):
 (1) the coercivity constants are beta1 = 0, beta2 = min{Q,Qbar}, alpha = min{Q_T,Qbar_T}, and
     with these constants the inventory coefficients satisfy Assumption 2.5 (B:ass:mono): the
     terminal inequality E<dg_T, G dX_T> >= alpha E|G dX_T|^2 for all X_T,X'_T in L^2(F_T) with
     their induced laws, and the interior inequality for (a.e., here every) t and all pairs of
     diagonal inputs in D_t, with beta1=0, beta2=min{Q,Qbar}; "One obtains ... >0" means the
     monotonicity holds with these values and they are positive;
 (2) beta2 > 0 and alpha > 0 (positivity of the floors) under cost positivity alone;
 (3) the G-injective branch: these constants satisfy the constant conditions of Ass 2.5
     (alpha,beta1,beta2>=0, alpha+beta1>0, beta1+beta2>0; m=n so no rank side-condition) and fall
     in the G-branch of Lemma B:lem:rankdich (beta1 = 0, alpha>0, beta2>0), whose coercivity
     floor min(alpha,beta2) is positive (and does not involve beta1);
 (4) canonical values: with Q=1.0, Qbar=0.8, Q_T=0.9, Qbar_T=0.7: beta2 = 0.8, alpha = 0.7
     (and so floor min(alpha,beta2)=0.7).
 Possibly also "(beta1 = 0 is forced)": the additive noise leaves no dZ,dU on the left, so no
 beta1>0 can work. The clause name does not single this out; if absent, not a defect of this clause
 provided another clause carries it, but its absence would be noted.

A statement that only proves arithmetic facts (min 1 0.8 = 0.8, min(Q,Qbar)>0) without tying the
constants to the inventory model's Assumption 2.5 would miss the content "one obtains" (the
constants are monotonicity constants of THIS model) and be narrower/mismatched unless the tie is
explicit. Quantifier order: the parameters are universally quantified first; the constants are
explicit functions of them (no existential).
Witness: hypotheses are cost positivity, satisfiable e.g. at the canonical parameters.
Comparison (verdict recorded 2026-10-19T03:40:13Z):
Comparison for spec:Dissertation.PaperSpec.B.app_inventory_reported_constants
Lean (PaperSpec/B/AppDCertificates.lean:69-73):
  min 1 (4/5) = 4/5 ∧ min (9/10) (7/10) = 7/10 ∧ min (7/10) (4/5) = 7/10 ∧
  Function.Injective (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)).
Item by item against my locked reading:
 (4) canonical values: beta2 = min{1.0,0.8} = 0.8 is conjunct 1 (1 = 1.0, 4/5 = 0.8 exactly);
     alpha = min{0.9,0.7} = 0.7 is conjunct 2. Present, exact.
 (3) G-injective branch: conjunct 4, injectivity of x -> Gx for G = 1 (n = m = 1); conjunct 3 is
     the branch floor min(alpha,beta2) at the canonical values, = 0.7 (not printed as a number,
     but a direct consequence of the printed min(alpha,beta2) and the printed alpha, beta2; not a
     new claim). "Independent of beta1" is syntactic (min(alpha,beta2) has no beta1).
 (1),(2) the identification of beta1 = 0, beta2 = min{Q,Qbar}, alpha = min{Q_T,Qbar_T} as the
     Assumption 2.5 constants of the inventory model, and their positivity under cost positivity,
     are NOT in this proposition. They are in the sibling clause of the same claim B:app:inv-admiss,
     Dissertation.PaperSpec.B.app_inventory_admissible (AppDAdmissibility.lean:92-107):
     for all T>0, R,Q,Qbar,QT,QbarT>0, any kappa, abar, sigma0, h0, n:
     Assumption25 ... (1 : Matrix (Fin n) (Fin n)) (min QT QbarT) 0 (min Q Qbar) (inventoryCoeffs ...)
     together with 2.2, 2.3, Convention 3.1, C.1 and time regularity. Its field `constants`
     (WellPosedness.Constants n n alpha 0 beta2) gives alpha + 0 > 0 and 0 + beta2 > 0, i.e. the
     Lemma rankdich G-branch (beta1 = 0, alpha > 0, beta2 > 0). "beta1 = 0 forced" is the separate
     clause app_inventory_beta1_forced. So, as I anticipated in my reading, this clause by itself
     carries no information about the inventory model; the tie is explicit, but in the sibling
     clause, and the clause name ("reported ... floors and the G-injective reliability branch")
     restricts this clause to the numbers and the branch.
 Quantifiers/constants: none (closed arithmetic); no existential over constants.
 Hypotheses: none; nothing to witness (trivially satisfiable).
 Does the paper claim this at this revision? Yes: App D.2 prints "beta2 = min{1.0,0.8} = 0.8 and
 alpha = min{0.9,0.7} = 0.7" and "the reliability estimate uses the G-injective branch of
 Lemma rankdich, whose coercivity floor min(alpha,beta2) is independent of beta1", with n = m = 1,
 G = 1.
 What is lost if read alone: the "reliability estimate uses the branch" is a proof-route remark;
 its formal content (Theorem 4.2 applies to the inventory model via Case B) is not a statement of
 this clause and follows from app_inventory_admissible + the reliability theorem's statement.
Verdict: faithful with representation choices -- the clause is the numeric/branch half of the
printed sentence, with the model link delegated to a named sibling clause.
Witness: —
Verdict: faithful with representation choices — Representation choices (each harmless for this clause):
1. The clause records only the evaluation of the printed formulas at the canonical costs
   (Q, Qbar, Q_T, Qbar_T) = (1, 4/5, 9/10, 7/10): min 1 (4/5) = 4/5 and min (9/10) (7/10) = 7/10.
   That alpha = min(Q_T,Qbar_T), beta1 = 0, beta2 = min(Q,Qbar) ARE monotonicity constants of the
   inventory model is the sibling clause app_inventory_admissible of the same claim; instantiating
   it at those costs and rewriting with conjuncts 1-2 gives the printed "canonical parameters give
   beta2 = 0.8, alpha = 0.7" as constants of Assumption 2.5 for the canonical model. On its own the
   proposition is a trivially true arithmetic fact and says nothing about the model; it must not be
   cited as evidence of the inventory admissibility.
2. "The G-injective branch" is rendered as injectivity of GX for G = 1 (n = m = 1). The branch's
   positivity conditions (beta1 = 0 => alpha > 0, beta2 > 0) come from the `constants` field
   (WellPosedness.Constants) of Assumption25 in app_inventory_admissible; at the canonical values
   they are 7/10 > 0 and 4/5 > 0.
3. Conjunct 3, min (7/10) (4/5) = 7/10, is the Case-B floor min(alpha,beta2) at the canonical
   values: not printed as a number but an immediate consequence of the printed alpha, beta2 and
   min(alpha,beta2); "independent of beta1" is syntactic.
Disagreements with the author's review (shown 2026-10-19T03:44:01Z): Disagreement (on completeness of the review, not on truth): the author's review calls the clause
"faithful" with the correspondence "the two printed minima, the floor at these values, and the
injectivity of G = 1". It does not say that the proposition is closed arithmetic (three evaluations
of min and the injectivity of the 1x1 identity) and so, read alone, says nothing about the
inventory model: that beta2 = min{Q,Qbar}, alpha = min{Q_T,Qbar_T}, beta1 = 0 are Assumption 2.5
constants of the inventory coefficients, and that the branch's positivity conditions hold, is
carried by the sibling clause app_inventory_admissible (its Assumption25 with
`Constants n n (min QT QbarT) 0 (min Q Qbar)`), and "beta1 = 0 forced" by app_inventory_beta1_forced.
The printed "the canonical parameters give beta2 = 0.8, alpha = 0.7" as a statement about the
canonical model is obtained only by combining this clause with app_inventory_admissible at
(Q,Qbar,Q_T,Qbar_T) = (1, 4/5, 9/10, 7/10). I therefore recorded "faithful with representation
choices" and would want the review to state that dependence, so the clause is never cited on its
own as evidence about the inventory benchmark. The third conjunct (floor = 7/10) is not printed as a
number; I agree it is an immediate consequence of the printed values.
