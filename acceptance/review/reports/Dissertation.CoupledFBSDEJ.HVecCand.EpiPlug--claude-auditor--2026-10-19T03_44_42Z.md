### B:prop:lawbridge, B:rem:lawplugin, B:sec:deepsolver: Dissertation.CoupledFBSDEJ.HVecCand.EpiPlug
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 72038e2812ddbcd394a0831bae9076a1 (pl-fp-v1:23adbd821717d561d25779adee475366fae52e1aa1f161a57bf70baa437ab5f6)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:42Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:57Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecCand.EpiPlug

Paper notion (Prop C.2, appendices.tex:853-870; §8.2, body.tex:1519-1545): E_pi^plug(rho) is the
estimator (3.x) [B:eq:Epi]
  E_pi = E|r_0^X|^2 + E|r_T^Y|^2 + max_{0<=i<=N-1} E|C_i^X|^2 + max_{0<=i<=N-1} E|C_i^Y|^2
with the candidate's own law mu^_i replaced by rho_i in EVERY interior coefficient evaluation
(b, sigma, h, f at node i < N) and Law(X^_N) replaced by rho_N in the terminal datum g, for an
arbitrary law flow rho = (rho_i)_{i<N} in P2(H), rho_N in P2(R^n). Here
  r_0^X = X^_0 - xi_0,  r_T^Y(rho) = Y^_N - g(X^_N, rho_N),
  C_i^X(rho) = X^_{i+1} - X^_0 - sum_{j<=i} ( b(t_j, Theta^_j, rho_j) tau
              + sigma(t_j, Theta^_j, rho_j) dW_j + int_E h(t_j, Theta^_j, e, rho_j) dNtilde_j(de) ),
  C_i^Y(rho) = Y^_{i+1} - Y^_0 + sum_{j<=i} ( f(t_j, Theta^_j, rho_j) tau - Z^_j dW_j
              - int_E U^_j dNtilde_j ) - M^_{i+1},
with t_j = j tau, tau = T/N, Theta^_j = (X^_j, Y^_j, Z^_j, U^_j), dW_j = W_{t_{j+1}} - W_{t_j},
dNtilde_j the compensated Poisson random measure on (t_j, t_{j+1}] x E, the jump integral the
L^2 (compensated) stochastic integral of the F_{t_j}-measurable L^2(nu)-valued integrand.
E|.|^2 is the expectation of the squared Euclidean norm. r_0^X does not depend on rho.
A faithful Lean definition must compute exactly this sum of four terms (two boundary terms, two
max over i in {0,...,N-1}), with law arguments taken from rho at the right node (rho_j for the
interior evaluation at node j; rho_N for g), the same xi_0 and the candidate's M^. With
rho = own laws (mu^_i, Law(X^_N)) it must reduce to E_pi. Junk issues: if E|.|^2 is a Bochner
integral, a non-square-integrable residual gives 0 instead of +infinity (harmless if the
candidate is in S_pi and the coefficients are Lipschitz so all residuals are in L^2; if the
consumer lets rho be any flow, square-integrability follows from Ass C.1 + P2 laws). max over
an empty index set (N=0) is a degenerate edge case outside the paper (N>=1). Index offsets
(C_i uses node i+1 and sums j=0..i) must match.
Comparison (verdict recorded 2026-10-19T03:41:22Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecCand.EpiPlug
(Lean: Dissertation/Aposteriori/HVecPlugInBridge.lean:97-106)

Lean (candidate Theta over grid drivers D with integrand space R^d (+)_2 L^2(nu), coefficients C,
horizon T, xi0 : Fin n -> Omega -> R, law flow rho : Fin N -> P2(H), terminal law rho_N):
  sum_a int (X_{a,0} - xi0_a)^2 dmu
  + sum_c int (Y_{c,N} - g(X_N, rho_N)_c)^2 dmu                    [evalAtG]
  + sup'_{i in Fin N} sum_a int (resXAt rho i a)^2 dmu
  + sup'_{i in Fin N} sum_c int (resYAt rho i c)^2 dmu.
Against the reading:
* Four terms: E|r_0^X|^2 = E|X^_0 - xi_0|^2 (squared Euclidean norm = sum of squared coordinates),
  E|r_T^Y(rho_N)|^2 = E|Y^_N - g(X^_N, rho_N)|^2 with the terminal law replaced by rho_N, and the
  two maxima over i in {0,...,N-1} (Fin N, nonempty by [NeZero N]) of E|C_i^X(rho)|^2,
  E|C_i^Y(rho)|^2. r_0^X does not involve rho. OK.
* resXAt/resYAt (units 16, 17) are the cumulative paths with b, (sigma,h), f read at rho_j at node
  j (j <= i, via cum F i.succ = sum_{j<=i} F j), node times gridPt T N j = j T/N, step D.tau.
  OK provided D.tau = T/N, which holds for the drivers the consumers use (levyL2GridDriversEnl
  with tau = T/N, hτ : 0 < T/N).
* EpiPlug_lawFlow proves (by rfl) that at rho = lawFlow, rho_N = lawTerm it is Epi: the reduction
  to E_pi. OK.
* E|.|^2 are Bochner integrals of squares (0 if not integrable) and the increments D.incr are 0
  off adapted L^2 integrands (HGridResidualPaths.lean:52). These junk branches are not reached
  under the standing hypotheses the consumers impose (candidate in S_pi: memLp/adapted fields of
  HVecCand; coefficients JointBorel + node Lipschitz + Assumption C.1, under which the coefficient
  values read at any P2 flow are adapted and square integrable, as the module proves), so they
  are harmless; without those hypotheses the value would be junk rather than +infinity.
* Candidate's M^ enters C^Y as -M^_{i+1}; xi_0 is the model's initial datum. OK.
Representation choices: coordinatewise real components (X_a, Y_c, integrand per backward
coordinate (Z_{c.}, U_c) in R^d (+)_2 L^2(nu)); Brownian and jump parts of the forward noise
combined into one increment I_j(sigma_{a.}, h_a); expectations as Bochner integrals with the
junk branches above; step size D.tau supplied by the drivers (= T/N in every use).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Coordinatewise representation: E|v|^2 written as sum over coordinates of E v_a^2; the
backward integrand of coordinate c is (Z_{c.}, U_c) in R^d (+)_2 L^2(nu), and the forward noise is
the single increment I_j(sigma_{a.}, h_a) = sigma_{a.} dW_j + int h_a dNtilde_j. (2) Node times are
gridPt T N j = jT/N and the step is the drivers' D.tau, equal to T/N for the drivers used by every
consumer (levyL2GridDriversEnl). (3) Junk branches: Bochner integrals of non-integrable squares
are 0 and D.incr is 0 off adapted L^2 integrands; both are unreachable under the hypotheses of
the consumers (candidate in S_pi, Assumption C.1, node Lipschitz bounds), which make every
residual square integrable. (4) At rho = own laws it is Epi by rfl (EpiPlug_lawFlow).
Disagreements with the author's review (shown 2026-10-19T03:44:34Z): No disagreement on meaning. Omissions the review should record: (1) the junk branches -- second
moments are Bochner integrals (0 for a non-integrable square) and D.incr is 0 off adapted L^2
integrands -- so EpiPlug is the paper's E_pi^plug only when every residual is square integrable,
which the consumers ensure through Assumption C.1, the node Lipschitz bounds and joint Borel
measurability; (2) the step size is the drivers' D.tau while node times are jT/N, so the
definition matches the paper when D.tau = T/N (true for levyL2GridDriversEnl, the only drivers
the statements use).
