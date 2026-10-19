### B:ass:offdiag, B:conv:nodewise, B:rem:fulllaw-dissipation, B:ssec:fulllaw-setup: Dissertation.PaperSpec.B.fulllawDissipation
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash f49a0a0ee8d31503b11ee67b5d04a5ca (pl-fp-v1:050b26ff2a21a75b518e0152a7ffa9b34660d87e0e8a889a94f4dd3c91f7afa0)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:03Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:57Z):
Reading for def:Dissertation.PaperSpec.B.fulllawDissipation

Paper notion: the 4x4 dissipation matrix of Remark D.3 (appendices.tex:1131-1142), with the
channel means ordered v = (mean dX, mean dY, mean dZ, mean dU):
M = [[beta2,              -lX sqrt(c_G)/2,  0,       0                ],
     [-lX sqrt(c_G)/2,    beta1 - lY,       -lZ/2,   -lU nu(E)/2      ],
     [0,                  -lZ/2,            beta1,   0                ],
     [0,                  -lU nu(E)/2,      0,       beta1 nu(E)      ]].
A faithful Lean definition: exactly this real symmetric matrix, either as a function of
(beta1, beta2, c_G, nu(E), lX, lY, lZ, lU) or at the Table (full-tuple) parameters
beta1=beta2=nu(E)=c_G=1, (lX,lY,lZ,lU)=(0.15,0.10,0.08,0.06), which gives
[[1,-3/40,0,0],[-3/40,9/10,-1/25,-3/100],[0,-1/25,1,0],[0,-3/100,0,1]].
Every entry must match (including the 1/2 factors, sqrt(c_G) on the X-Y entry, nu(E) on the
U-entries, beta1 - lY on the Y diagonal, zeros elsewhere), the indexing must follow the order
(X,Y,Z,U), and it must be symmetric. Edge: sqrt(c_G) uses Real.sqrt, fine for c_G >= 0;
nu(E) is a real (finite mass), not an ENNReal value with toReal junk for infinite nu
(the benchmark has nu(E)=1).
Comparison (verdict recorded 2026-10-19T03:36:50Z):
Comparison for def:Dissertation.PaperSpec.B.fulllawDissipation
(Lean: Dissertation/PaperSpec/B/AppD.lean:29-35)

Lean (args beta1 beta2 nuE cG lX lY lZ lU : R):
 [[beta2, -lX sqrt cG/2, 0, 0],
  [-lX sqrt cG/2, beta1 - lY, -lZ/2, -lU nuE/2],
  [0, -lZ/2, beta1, 0],
  [0, -lU nuE/2, 0, beta1 nuE]].
Against Remark D.3 entry by entry (order X, Y, Z, U): (1,1) beta2; (1,2)=(2,1) -lX sqrt(c_G)/2;
(2,2) beta1 - lY; (2,3)=(3,2) -lZ/2; (2,4)=(4,2) -lU nu(E)/2; (3,3) beta1; (4,4) beta1 nu(E);
all other entries 0. Identical, symmetric. nu(E) is a real parameter (the benchmark's mass 1),
not an ENNReal toReal; Real.sqrt cG is the paper's sqrt(c_G) for c_G >= 0 (for cG < 0 Real.sqrt
gives 0, a junk value outside the paper's c_G > 0). At (1,1,1,1,0.15,0.10,0.08,0.06) it is
[[1,-3/40,0,0],[-3/40,9/10,-1/25,-3/100],[0,-1/25,1,0],[0,-3/100,0,1]] as in my reading.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:43:59Z): none
