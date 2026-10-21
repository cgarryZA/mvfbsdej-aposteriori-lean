/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Acceptance.A.Sec2
import Dissertation.Acceptance.A.Sec2Basics
import Dissertation.Acceptance.A.Sec2Remarks
import Dissertation.Acceptance.A.Sec3
import Dissertation.Acceptance.A.Solution
import Dissertation.Acceptance.A.Witness
import Dissertation.Acceptance.B.AppA
import Dissertation.Acceptance.B.AppAContinuation
import Dissertation.Acceptance.B.AppALinearBase
import Dissertation.Acceptance.B.AppARankCases
import Dissertation.Acceptance.B.AppARankFloor
import Dissertation.Acceptance.B.AppARiccati
import Dissertation.Acceptance.B.AppAThreshold
import Dissertation.Acceptance.B.AppAWitness
import Dissertation.Acceptance.B.AppB
import Dissertation.Acceptance.B.AppC
import Dissertation.Acceptance.B.AppCStatistics
import Dissertation.Acceptance.B.AppD
import Dissertation.Acceptance.B.AppDAdmissibility
import Dissertation.Acceptance.B.AppDBenchAdmiss
import Dissertation.Acceptance.B.AppDCertificates
import Dissertation.Acceptance.B.AppDFloors
import Dissertation.Acceptance.B.Conv31Benchmarks
import Dissertation.Acceptance.B.Elementary
import Dissertation.Acceptance.B.Sec2Hypotheses
import Dissertation.Acceptance.B.Sec2Progressive
import Dissertation.Acceptance.B.Sec2Reps
import Dissertation.Acceptance.B.Sec2StateLaw
import Dissertation.Acceptance.B.Sec2StateLawMono
import Dissertation.Acceptance.B.Sec3
import Dissertation.Acceptance.B.Sec3ErrorNorm
import Dissertation.Acceptance.B.Sec3Increments
import Dissertation.Acceptance.B.Sec3Nodes
import Dissertation.Acceptance.B.Sec3Projection
import Dissertation.Acceptance.B.Sec4
import Dissertation.Acceptance.B.Sec6
import Dissertation.Acceptance.B.Sec6Martingale
import Dissertation.Acceptance.B.Sec6Omega
import Dissertation.Acceptance.B.Sec6Projection
import Dissertation.Acceptance.B.Sec8
import Dissertation.Acceptance.B.Sec8BenchmarkStateLaw
import Dissertation.Acceptance.B.Sec8ContMark
import Dissertation.Acceptance.B.Sec8FullLaw
import Dissertation.Acceptance.B.Sec8InfMark
import Dissertation.Acceptance.B.Sec8InfMarkRate
import Dissertation.Acceptance.B.Sec8InfMarkScoring
import Dissertation.Acceptance.B.Sec8Inventory
import Dissertation.Acceptance.B.Sec8InventoryJump
import Dissertation.Acceptance.B.Sec8InventoryOptimality
import Dissertation.Acceptance.B.Sec8LSMC
import Dissertation.Acceptance.B.Sec8MMode
import Dissertation.Acceptance.B.Sec8NIG
import Dissertation.Acceptance.B.Sec8NIGProcess
import Dissertation.Acceptance.B.Sec8NonlinearMean
import Dissertation.Acceptance.B.Sec8Pinv
import Dissertation.Acceptance.B.Sec8PinvHypotheses
import Dissertation.Acceptance.B.Sec8Regularity
import Dissertation.Acceptance.B.Sec8Riccati
import Dissertation.Acceptance.B.Sec8Sine
import Dissertation.Acceptance.B.Sec8SingleMark
import Dissertation.Acceptance.B.Sec8Split
import Dissertation.Acceptance.B.Sec8SplitC1
import Dissertation.Acceptance.B.Sec8Train
import Dissertation.Acceptance.B.Sec9InventoryComponents
import Dissertation.Acceptance.B.Sec9Matched
import Dissertation.Acceptance.B.Sec9NIGMoments
import Dissertation.Acceptance.B.Sec9Rank
import Dissertation.Acceptance.B.Sec9RankRange
import Dissertation.Acceptance.B.Sec9SecondMoments
import Dissertation.Acceptance.B.Sec9SineEnergy

/-!
# Proofs of the statements of the paper

For each proposition `Dissertation.PaperSpec.B.<label>` that is proved, a theorem
`Dissertation.Acceptance.B.<label>` whose type is that proposition; likewise for the results of the
companion well-posedness paper in `Dissertation.PaperSpec.A` that the proofs use.
-/
