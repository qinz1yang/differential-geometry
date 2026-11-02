import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsCertificate
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainHprimSlim
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainHprimZero
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainHprimSlim
import DifferentialGeometry.Geometry.Collapse.LocalExport.ClosedMemberModel
import DifferentialGeometry.Geometry.Collapse.ClosedGeometricExportsOfRows
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExports
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFaceRemoval
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFacesLabel
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionSaturated
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCut
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainHprimCore
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainOrientedRowsSource
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSaturation
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSmoothBases
import DifferentialGeometry.Geometry.Collapse.ClosedZeroDomainExit
import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
import DifferentialGeometry.Geometry.Collapse.StaticRegisterNbBinding
import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCornerRank
import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus
import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy
import DifferentialGeometry.Geometry.Fibration.StageChainSmoothBasesEuclid
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Topology.Handle.Manifold
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageHprim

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

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (hK : 5 ≤ K)
  (edge : EdgeCutExitWithCharts (S.stagesAtZ B hT hεr A))
  (final : CircleCutExitWithCharts (S.stagesAtZ B hT hεr A))

theorem exists_faceEq (e : (S.rows3 B hT hεr A hK edge final).edge.EdgeEnd)
    (Fl : (S.rows3 B hT hεr A hK edge final).slimPieces.ResidualFace)
    (hdisk : (S.rows3 B hT hεr A hK edge final).edge.disk e.1 ⊆
      (S.rows3 B hT hεr A hK edge final).slimPieces.residualSet Fl) :
    let _ := A.edgeChartedSpace1
    ∃ (b : (S.rows3 B hT hεr A hK edge final).edge.Base → ℝ)
      (U₀ : TopologicalSpace.Opens (S.rows3 B hT hεr A hK edge final).edge.Base),
      e.1 ∈ U₀ ∧ ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U₀ ∧
      ∀ x (hx : x ∈ (S.rows3 B hT hεr A hK edge final).edge.source),
        x ∈ ((S.rows3 B hT hεr A hK edge final).slimPieces.residualNear Fl :
          Set W.Carrier) →
        (S.rows3 B hT hεr A hK edge final).slimPieces.residualFn Fl x =
          b ((S.rows3 B hT hεr A hK edge final).edge.proj ⟨x, hx⟩) := by
  intro _
  rcases Fl with ⟨F' | F', hF'⟩ | en
  · rcases F' with ⟨i, Fm⟩
    exact S.exists_zeroEq B hT hεr A (S.zeroDomainExit hεr)
      (S.rows3 B hT hεr A hK edge final) e i Fm hdisk
  · obtain ⟨b, -⟩ := F'
    exact (IsEmpty.false b).elim
  · obtain ⟨Ne, ee, z, hzc, hNo, hee, hz, -, heq⟩ :=
      S.slim_label_data B hT hεr A hK edge final en e hdisk
    obtain ⟨U₀, heU, hsm⟩ := S.slim_smooth B hT hεr A (S.zeroDomainExit hεr)
      (S.rows3 B hT hεr A hK edge final).edgeFacts hNo hee e.1 z hzc hz
    refine ⟨fun c => ee (S.stageTwoStarProjection (S.edgeVal B hT hεr A (S.zeroDomainExit hεr)
      (S.rows3 B hT hεr A hK edge final).edgeFacts c)), U₀, heU, hsm, fun x hx hn => ?_⟩
    exact (heq x hn).trans (S.slim_eq B hT hεr A (S.zeroDomainExit hεr)
      (S.rows3 B hT hεr A hK edge final).edgeFacts ee x hx)

theorem edge_end_has_local_model (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    ∀ e : (S.rows3At B hT hεr A hK hNb hcw Htail).edge.EdgeEnd,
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
              b ((S.rows3At B hT hεr A hK hNb hcw Htail).edge.proj ⟨x, hx⟩) := by
  intro e
  have hdisk := (S.facesAt3 B hT hεr A hK hNb hcw Htail).facts.horizontal_disk e
  obtain ⟨b, U₀, heU, hb, hEq⟩ := S.exists_faceEq B hT hεr A hK
    (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
    (S.finalExitAtZ B hT hNb hcw hεr A Htail
      (S.cut_M₃_eq_circleRegion B hT hεr A (S.zeroDomainExit hεr) hNb hcw)) e
    ((S.facesAt3 B hT hεr A hK hNb hcw Htail).facts.horizontal e) hdisk
  obtain ⟨U, heU', hb', hreg, hCU, N', hN'o, hrim, hN'eq⟩ :=
    CutRows.hprim_of_eq (S.rows3At B hT hεr A hK hNb hcw Htail)
      (S.facesAt3 B hT hεr A hK hNb hcw Htail).facts
      (S.zero_piece_boundary_slim_relInt B hT hεr A (S.zeroDomainExit hεr))
      (fun c => mem_cbase_iff_disk (S := S) (B := B) (hT := hT) (hεr := hεr) (A := A)
        (zero := S.zeroDomainExit hεr) hNb hcw (c := c))
      e b U₀ heU hb hEq
  exact ⟨b, U, heU', hb', hreg, hCU, N', hN'o, hrim, hN'eq⟩

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
