import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainLinkValues74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainSmoothBases
import DifferentialGeometry.Geometry.Fibration.ActualStageChainSmoothBasesEuclid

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

namespace ClosedCutChoice74

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}

def edgeBaseOpens_R74 (D : ClosedCutChoice74 S B) :
    TopologicalSpace.Opens (S.chain.toChain.finalBase_BAS 1) :=
  ⟨Subtype.val ⁻¹' D.edgeBaseOpen, by
    obtain ⟨G, hG, hGe⟩ := D.edgeBaseOpen_rel
    refine isOpen_induced_iff.mpr ⟨G, hG, ?_⟩
    ext x
    rw [← hGe]
    exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩⟩

def circleBaseOpens_R74 (D : ClosedCutChoice74 S B) :
    TopologicalSpace.Opens (S.chain.toChain.finalBase_BAS 0) :=
  ⟨Subtype.val ⁻¹' D.circleBaseOpen, by
    obtain ⟨G, hG, hGe⟩ := D.circleBaseOpen_rel
    refine isOpen_induced_iff.mpr ⟨G, hG, ?_⟩
    ext x
    rw [← hGe]
    exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩⟩

theorem edgeBaseOpens_val_R74 (D : ClosedCutChoice74 S B) :
    Subtype.val '' (D.edgeBaseOpens_R74 : Set (S.chain.toChain.finalBase_BAS 1)) =
      D.edgeBaseOpen := by
  rw [edgeBaseOpens_R74, TopologicalSpace.Opens.coe_mk, Subtype.image_preimage_coe,
    inter_eq_right.mpr D.edgeBaseOpen_subset]

theorem circleBaseOpens_val_R74 (D : ClosedCutChoice74 S B) :
    Subtype.val '' (D.circleBaseOpens_R74 : Set (S.chain.toChain.finalBase_BAS 0)) =
      D.circleBaseOpen := by
  rw [circleBaseOpens_R74, TopologicalSpace.Opens.coe_mk, Subtype.image_preimage_coe,
    inter_eq_right.mpr D.circleBaseOpen_subset]

theorem edgeBase_isManifold_R74 (D : ClosedCutChoice74 S B) (A : SmoothStageBases74 S) :
    (let _ := A.edgeChartedSpace1
     IsManifold (𝓡 1) ∞ D.edgeBaseOpens_R74) ∧
      D.C₂ ⊆ Subtype.val '' (D.edgeBaseOpens_R74 : Set (S.chain.toChain.finalBase_BAS 1)) := by
  refine ⟨?_, ?_⟩
  · let _ := A.edgeChartedSpace1
    have := A.edge_isManifold1.1
    infer_instance
  · rw [edgeBaseOpens_val_R74]
    exact D.edgeBaseOpen_sub

theorem circleBase_isManifold_R74 (D : ClosedCutChoice74 S B) (A : SmoothStageBases74 S) :
    (let _ := A.circleChartedSpace
     IsManifold (𝓡 2) ∞ D.circleBaseOpens_R74) ∧
      D.C₁ ⊆ Subtype.val '' (D.circleBaseOpens_R74 : Set (S.chain.toChain.finalBase_BAS 0)) := by
  refine ⟨?_, ?_⟩
  · let _ := A.circleChartedSpace
    have := A.circle_isManifold.1
    infer_instance
  · rw [circleBaseOpens_val_R74]
    exact D.circleBaseOpen_sub

end ClosedCutChoice74

end DifferentialGeometry.Geometry.Collapse
