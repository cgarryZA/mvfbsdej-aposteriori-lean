/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.A.Sec2
import Dissertation.PaperSpec.A.Sec2Basics
import Dissertation.PaperSpec.A.Sec2Remarks
import Dissertation.PaperSpec.A.Sec3
import Dissertation.PaperSpec.A.Setting
import Dissertation.PaperSpec.B.AppA
import Dissertation.PaperSpec.B.AppARankCases
import Dissertation.PaperSpec.B.AppARankFloor
import Dissertation.PaperSpec.B.AppARiccati
import Dissertation.PaperSpec.B.AppAThreshold
import Dissertation.PaperSpec.B.AppB
import Dissertation.PaperSpec.B.AppC
import Dissertation.PaperSpec.B.AppCStatistics
import Dissertation.PaperSpec.B.AppD
import Dissertation.PaperSpec.B.AppDAdmissibility
import Dissertation.PaperSpec.B.AppDBenchAdmiss
import Dissertation.PaperSpec.B.AppDCertificates
import Dissertation.PaperSpec.B.AppDFloors
import Dissertation.PaperSpec.B.Conv31Benchmarks
import Dissertation.PaperSpec.B.Sec2
import Dissertation.PaperSpec.B.Sec2Progressive
import Dissertation.PaperSpec.B.Sec2StateLaw
import Dissertation.PaperSpec.B.Sec2StateLawMono
import Dissertation.PaperSpec.B.Sec3
import Dissertation.PaperSpec.B.Sec3ErrorNorm
import Dissertation.PaperSpec.B.Sec3Increments
import Dissertation.PaperSpec.B.Sec3Nodes
import Dissertation.PaperSpec.B.Sec3Projection
import Dissertation.PaperSpec.B.Sec4
import Dissertation.PaperSpec.B.Sec6
import Dissertation.PaperSpec.B.Sec6Martingale
import Dissertation.PaperSpec.B.Sec6Projection
import Dissertation.PaperSpec.B.Sec8
import Dissertation.PaperSpec.B.Sec8BenchmarkStateLaw
import Dissertation.PaperSpec.B.Sec8ContMark
import Dissertation.PaperSpec.B.Sec8FullLaw
import Dissertation.PaperSpec.B.Sec8InfMark
import Dissertation.PaperSpec.B.Sec8InfMarkRate
import Dissertation.PaperSpec.B.Sec8InfMarkScoring
import Dissertation.PaperSpec.B.Sec8Inventory
import Dissertation.PaperSpec.B.Sec8InventoryJump
import Dissertation.PaperSpec.B.Sec8InventoryOptimality
import Dissertation.PaperSpec.B.Sec8LSMC
import Dissertation.PaperSpec.B.Sec8MMode
import Dissertation.PaperSpec.B.Sec8NIG
import Dissertation.PaperSpec.B.Sec8NIGProcess
import Dissertation.PaperSpec.B.Sec8NonlinearMean
import Dissertation.PaperSpec.B.Sec8Pinv
import Dissertation.PaperSpec.B.Sec8Regularity
import Dissertation.PaperSpec.B.Sec8Riccati
import Dissertation.PaperSpec.B.Sec8Sine
import Dissertation.PaperSpec.B.Sec8SingleMark
import Dissertation.PaperSpec.B.Sec8Split
import Dissertation.PaperSpec.B.Sec8SplitC1
import Dissertation.PaperSpec.B.Sec8Train
import Dissertation.PaperSpec.B.Sec9InventoryComponents
import Dissertation.PaperSpec.B.Sec9Matched
import Dissertation.PaperSpec.B.Sec9Rank
import Dissertation.PaperSpec.B.Sec9RankRange
import Dissertation.PaperSpec.B.Sec9SecondMoments
import Dissertation.PaperSpec.B.Sec9SineEnergy
import Dissertation.PaperSpec.B.Setting

/-!
# The statements of the paper

Each result of the manuscript, at the revision formalised against, as a proposition written from
the manuscript (`Dissertation.PaperSpec.B`), and the results of the companion well-posedness paper
its proofs use (`Dissertation.PaperSpec.A`). `Dissertation.Acceptance` holds their proofs, and
`acceptance/claims.json` maps each claim of the manuscript to its proposition.
-/
