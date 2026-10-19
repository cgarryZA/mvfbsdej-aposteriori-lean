### B:sec2:reps: Dissertation.PaperSpec.B.sec2_reps_flows
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1090c1a53f2a6cf7f (pl-fp-v1:4eeba240aecc16dc401abc87b1417f47a47d085549d3ad71adab8d545fa03dfc)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:08:08Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:42:55Z):
# Reading: spec sec2_reps_flows — the Borel law flows: representation and a.e. agreement

Paper (body.tex 155-162, citing [CWP, Lemma A.1]): for the solution tuple with fixed
predictable representatives Z, U, the law flows s |-> mu_s = Law(X_s, Y_s, Z_s, U_s) and
s |-> mu_s^- = Law(X_{s-}, Y_{s-}, Z_s, U_s) "are Borel and the identities are independent of
the chosen representatives". Clause: "the canonical Borel law flows represent both tuples and
agree almost everywhere": given two tuples Theta, Theta' that differ only by the choice of
predictable representatives (X = X', Y = Y', Z = Z' dt x dP-a.e., U = U' dt x dP(x nu)-a.e.),
there are canonical Borel maps [0,T] -> P_2(H) (one per tuple, and the predictable ones) such
that
 (i) each represents its tuple's laws: flow_Theta(s) = Law(Theta_s) for a.e. s (in P_2(H),
     i.e. whenever the time-section is square-integrable, which is a.e. s for tuples in S),
     and the same for Theta', and for the predictable flows with Theta^-_s;
 (ii) the two flows agree for a.e. s (Lebesgue on [0,T]): flow_Theta = flow_Theta' a.e.,
     likewise for mu^-.
Borel measurability is w.r.t. the Borel sigma-algebra of P_2(H) under W_2 (or the weak
topology; the paper's coefficients are jointly Borel in the P_2(H) argument with its W_2
metric).

What a faithful formal statement must contain: the hypotheses that the tuples are
càdlàg/adapted + predictable (+ square-integrable) and differ only by representatives (a.e. in
product measure); conclusion: measurability (Borel) of the canonical flows, a.e.-s
representation of the laws of each tuple's time sections, and a.e.-s equality of the two
flows, for both the plain and the predictable (left-limit) flows if the clause covers mu^-.
Narrower if Borel-ness is dropped, if only one tuple is represented, or if the a.e. agreement
is shown only under extra hypotheses (e.g. continuity, Z = Z' everywhere). Junk-value check: a
"canonical" flow defined with a default (e.g. delta_0) where the section is not in P_2 is fine
as long as (i) holds a.e. and the default set is null for tuples in S.
Comparison (verdict recorded 2026-10-19T03:59:23Z):
# Comparison: spec sec2_reps_flows vs reading r37

Lean (PaperSpec/B/Sec2.lean:70-85): for every filtered probability space, nu, n, m, d, T and a
tuple (X, Y, Z, U) with CadlagPredTuple F P nu T X Y Z U:
  (1) s |-> lawP2 P (tupleAt X Y Z U s), as a point of P2WH, is Borel measurable;
  (2) s |-> lawP2 P (tupleAt (leftLim X) (leftLim Y) Z U s) is Borel measurable;
  (3) for a.e. s in [0,T]: both are the image laws P.map Theta_s, P.map Theta_s^- (the canonical
      version is not the off-L^2 Dirac default), and the two flows coincide, mu_s = mu_s^-.
P2WH carries the Borel sigma-algebra of the Hilbert-norm W_2 topology (c32), i.e. the paper's
P_2(H) with W_2.
Against r37 (and the paper):
* The paper's sentence (body.tex 157-161) claims that the law flows s |-> mu_s and s |-> mu_s^-
  are Borel, and that the identities are representative-independent [CWP, Lemma A.1]. The Lean
  states Borel measurability of exactly these two flows (mu for Theta_s, mu^- for Theta_s^- =
  (X_{s-}, Y_{s-}, Z_s, U_s)): OK.
* "Represent": the canonical Borel version lawP2 equals the law for a.e. s, for both flows: OK
  (and this is what makes the a.e. reading of the coefficient identities meaningful).
* "Agree a.e.": the Lean's agreement is mu_s = mu_s^- for a.e. s. My locked reading had taken
  "both tuples" to mean two tuples differing by the choice of representatives, with their flows
  agreeing a.e. In the Lean that representative-agreement is the first conjunct of the companion
  clause sec2_reps_invariant (rho = rho' a.e.), while this clause reads "both tuples" as Theta and
  Theta^-. The paper's sentence names the two flows mu and mu^-, so the Lean's reading fits the
  printed text; the agreement mu = mu^- a.e. is not printed in §2.2 but the paper relies on it
  (App. B: "X_{s-} = X_s and Y_{s-} = Y_s for ds x dP-a.e. (s, omega)") and it is a correct
  consequence of càdlàg paths. Not an overclaim in substance; I record the divergence.
* Hypotheses: CadlagPredTuple (càdlàg adapted X, Y, predictable Z, U, time-integrated
  integrability) — the paper's solution class satisfies it (c33). OK.
* Witness: the zero tuple on a one-point space — valid, trivial.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the "canonical" flow is s |-> lawP2 P Theta_s (Dirac default off L^2),
and the statement includes that it is the law of Theta_s for a.e. s, so the default only acts on a
Lebesgue-null set of times; (2) Borel measurability is for the Borel sigma-algebra of P2WH, the
Hilbert-norm W_2 topology on P_2(H) (the paper's); (3) "both tuples" is read as Theta_s and the
predictable tuple Theta_s^- (the paper's two flows mu, mu^-), with the agreement mu_s = mu_s^- for
a.e. s — used by the paper (App. B, X_{s-} = X_s ds x dP-a.e.) though not printed in §2.2; the
independence from the choice of representatives is the companion clause sec2_reps_invariant;
(4) the hypothesis is the tuple class CadlagPredTuple, which every paper solution satisfies.
Disagreements with the author's review (shown 2026-10-19T04:07:55Z): Agreement on the correspondence. One point: the review treats "mu^- = mu a.e." as part of what
the sentence says. The printed §2.2 sentence asserts only that the two flows are Borel and that the
identities are representative-independent; it does not print the a.e. agreement of mu and mu^-.
That agreement is true for càdlàg tuples and is used later by the paper (App. B: X_{s-} = X_s,
Y_{s-} = Y_s ds x dP-a.e.), so including it is not an overclaim, but the review should flag it as
an addition beyond the printed sentence rather than as a reading of it. The witness (the zero
tuple on a one-point space) is degenerate; it shows only that CadlagPredTuple can be inhabited.
