module

public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Cutoff.UniformAxisCutoff
public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
public import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain.CutCore
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSmoothBases
public import DifferentialGeometry.Geometry.Fibration.StageChainSmoothBasesEuclid
public import DifferentialGeometry.Topology.Manifold.OneManifold.AdaptedChart
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveCutChoiceBaseOpens

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedCutChoice

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}

def edgeBaseOpens (D : ClosedCutChoice S B) :
    TopologicalSpace.Opens (S.chain.toChain.finalBase 1) :=
  ⟨Subtype.val ⁻¹' D.edgeBaseOpen, by
    obtain ⟨G, hG, hGe⟩ := D.edgeBaseOpen_rel
    refine isOpen_induced_iff.mpr ⟨G, hG, ?_⟩
    ext x
    rw [← hGe]
    exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩⟩

def circleBaseOpens (D : ClosedCutChoice S B) :
    TopologicalSpace.Opens (S.chain.toChain.finalBase 0) :=
  ⟨Subtype.val ⁻¹' D.circleBaseOpen, by
    obtain ⟨G, hG, hGe⟩ := D.circleBaseOpen_rel
    refine isOpen_induced_iff.mpr ⟨G, hG, ?_⟩
    ext x
    rw [← hGe]
    exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩⟩

theorem edgeBaseOpens_val (D : ClosedCutChoice S B) :
    Subtype.val '' (D.edgeBaseOpens : Set (S.chain.toChain.finalBase 1)) =
      D.edgeBaseOpen := by
  rw [edgeBaseOpens, TopologicalSpace.Opens.coe_mk, Subtype.image_preimage_coe,
    inter_eq_right.mpr D.edgeBaseOpen_subset]

theorem circleBaseOpens_val (D : ClosedCutChoice S B) :
    Subtype.val '' (D.circleBaseOpens : Set (S.chain.toChain.finalBase 0)) =
      D.circleBaseOpen := by
  rw [circleBaseOpens, TopologicalSpace.Opens.coe_mk, Subtype.image_preimage_coe,
    inter_eq_right.mpr D.circleBaseOpen_subset]

theorem edgeBase_isManifold (D : ClosedCutChoice S B) (A : SmoothStageBases S) :
    (let _ := A.edgeChartedSpace1
     IsManifold (𝓡 1) ∞ D.edgeBaseOpens) ∧
      D.C₂ ⊆ Subtype.val '' (D.edgeBaseOpens : Set (S.chain.toChain.finalBase 1)) := by
  refine ⟨?_, ?_⟩
  · let _ := A.edgeChartedSpace1
    have := A.edge_isManifold1.1
    infer_instance
  · rw [edgeBaseOpens_val]
    exact D.edgeBaseOpen_sub

theorem circleBase_isManifold (D : ClosedCutChoice S B) (A : SmoothStageBases S) :
    (let _ := A.circleChartedSpace
     IsManifold (𝓡 2) ∞ D.circleBaseOpens) ∧
      D.C₁ ⊆ Subtype.val '' (D.circleBaseOpens : Set (S.chain.toChain.finalBase 0)) := by
  refine ⟨?_, ?_⟩
  · let _ := A.circleChartedSpace
    have := A.circle_isManifold.1
    infer_instance
  · rw [circleBaseOpens_val]
    exact D.circleBaseOpen_sub

end ClosedCutChoice

end DifferentialGeometry.Geometry.Collapse

end MoveCutChoiceBaseOpens

section MoveCutChoiceErrorBound

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem ClosedStaticChoices.qe_le_half {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    {st : ClosedStage D} (la : ClosedStaticChoices D T st) : la.err.co.qe ≤ 1 / 2 := by
  have h1 : la.err.co.qe < la.circle.θe ^ 2 / 10 ^ 8 :=
    la.qe_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := la.θe_lt_hundredth
  have h3 := la.θe_pos
  have h4 : la.circle.θe ^ 2 / 10 ^ 8 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith only [h2, h3]
  linarith only [h1, h4]

end DifferentialGeometry.Geometry.Collapse

end MoveCutChoiceErrorBound
