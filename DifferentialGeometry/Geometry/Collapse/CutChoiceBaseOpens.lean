module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCutChoice
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSmoothBases
public import DifferentialGeometry.Geometry.Fibration.StageChainSmoothBasesEuclid

@[expose] public section

set_option autoImplicit false

noncomputable section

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
