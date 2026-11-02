import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCornerRank
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFaces
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainLocalFaceRims
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainFaces
import DifferentialGeometry.Geometry.Collapse.LocalExport.ClosedMemberModel
import DifferentialGeometry.Geometry.Collapse.ClosedStageExits
import DifferentialGeometry.Geometry.Collapse.ClosedGeometricExportsOfRows
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExports
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionSaturated
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCut
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainOrientedRowsSource
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsLink
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSaturation
import DifferentialGeometry.Geometry.Collapse.SlimExitChoiceWithFreeEnds
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSmoothBases
import DifferentialGeometry.Geometry.Collapse.ClosedZeroDomainExit
import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
import DifferentialGeometry.Geometry.Collapse.StaticRegisterNbBinding
import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus
import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProductCertificate
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereProduct

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (hK : 5 ≤ K)

abbrev facesAt3 (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    JunctionFaceExitWithCharts (S.stagesAtZ B hT hεr A)
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr) (S.slimExitAt3 B hT hεr A hK))
      (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
      (S.finalExitAtZ B hT hNb hcw hεr A Htail
        (S.cut_M₃_eq_circleRegion B hT hεr A (S.zeroDomainExit hεr) hNb hcw)) :=
  S.faces3 B hT hεr A hK (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
    (S.finalExitAtZ B hT hNb hcw hεr A Htail
      (S.cut_M₃_eq_circleRegion B hT hεr A (S.zeroDomainExit hεr) hNb hcw))
    Htail hNb hcw

theorem closed_rows_gate7 (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (hprim : ∀ e : (S.rows3At B hT hεr A hK hNb hcw Htail).edge.EdgeEnd,
      ∃ (b : (S.rows3At B hT hεr A hK hNb hcw Htail).edge.Base → ℝ)
        (U : TopologicalSpace.Opens (S.rows3At B hT hεr A hK hNb hcw Htail).edge.Base),
        e.1 ∈ U ∧ ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e.1 ≠ 0 ∧
        (S.rows3At B hT hεr A hK hNb hcw Htail).edge.cbase ∩ U =
          {c | c ∈ U ∧ 0 ≤ b c} ∧
        ∃ N' : Set W.Carrier, IsOpen N' ∧
          (S.rows3At B hT hεr A hK hNb hcw Htail).edge.rim e.1 ⊆ N' ∧ ∀ x ∈ N',
          ∃ hx : x ∈ (S.rows3At B hT hεr A hK hNb hcw Htail).edge.source,
            (S.rows3At B hT hεr A hK hNb hcw Htail).slimPieces.residualFn
              ((S.facesAt3 B hT hεr A hK hNb hcw Htail).facts.horizontal e) x =
              b ((S.rows3At B hT hεr A hK hNb hcw Htail).edge.proj ⟨x, hx⟩)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) := by
  refine S.closed_rows_gate_prim3 B hT hεr A hK hNb hcw Htail
    (S.facesAt3 B hT hεr A hK hNb hcw Htail) ?_ hprim
  apply Classical.choice
  exact S.exists_rims_of_faces3 B hT hεr A hK
    (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
    (S.finalExitAtZ B hT hNb hcw hεr A Htail
      (S.cut_M₃_eq_circleRegion B hT hεr A (S.zeroDomainExit hεr) hNb hcw))
    hNb hcw (S.rows3At B hT hεr A hK hNb hcw Htail) rfl
    (S.facesAt3 B hT hεr A hK hNb hcw Htail).facts hprim

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
