module

public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Geometry.Bundle.TangentSpace
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.ImmersionImageNhds

@[expose] public section

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage

universe u



variable (P : OrientedThreeStage.{u})

theorem component_isOpen (c : ConnectedComponents P.Carrier) :
    IsOpen {x : P.Carrier | ConnectedComponents.mk x = c} := by
  let : LocallyConnectedSpace P.Carrier :=
    ChartedSpace.locallyConnectedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P.Carrier
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have hs : {y : P.Carrier | ConnectedComponents.mk y = ConnectedComponents.mk x} =
      connectedComponent x := by
    ext y
    exact ConnectedComponents.coe_eq_coe'
  rw [hs]
  exact isOpen_connectedComponent

def componentOpen (c : ConnectedComponents P.Carrier) : TopologicalSpace.Opens P.Carrier :=
  ⟨{x | ConnectedComponents.mk x = c}, P.component_isOpen c⟩

theorem component_compact (c : ConnectedComponents P.Carrier) : CompactSpace (P.componentOpen c) := by
  apply isCompact_iff_compactSpace.mp
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  change IsCompact {y : P.Carrier | ConnectedComponents.mk y = ConnectedComponents.mk x}
  have hs : {y : P.Carrier | ConnectedComponents.mk y = ConnectedComponents.mk x} =
      connectedComponent x := by
    ext y
    exact ConnectedComponents.coe_eq_coe'
  rw [hs]
  exact isClosed_connectedComponent.isCompact

theorem component_connected (c : ConnectedComponents P.Carrier) : ConnectedSpace (P.componentOpen c) := by
  apply isConnected_iff_connectedSpace.mp
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  change IsConnected {y : P.Carrier | ConnectedComponents.mk y = ConnectedComponents.mk x}
  have hs : {y : P.Carrier | ConnectedComponents.mk y = ConnectedComponents.mk x} =
      connectedComponent x := by
    ext y
    exact ConnectedComponents.coe_eq_coe'
  rw [hs]
  exact isConnected_connectedComponent

section OpenOrientation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]

private theorem tangentChartEquiv_restrictOpen (U : TopologicalSpace.Opens M) (p x : U)
    (hx : x ∈ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet)
    (hxM : x.1 ∈ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p.1).baseSet) :
    DifferentialGeometry.Topology.Manifold.Background.tangentChartEquiv U p x hx = DifferentialGeometry.Topology.Manifold.Background.tangentChartEquiv M p.1 x.1 hxM := by
  have hu : x ∈ (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace p).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have hm : x.1 ∈ (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace p.1).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hxM
  have hf : (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p : U → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p.1) ∘ (Subtype.val : U → M) := rfl
  have hd : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) x =
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p.1) x.1 := by
    rw [hf, mfderiv_comp x (mdifferentiableAt_extChartAt hm)
      (DifferentialGeometry.hasMFDerivAt_subtype_val U x).mdifferentiableAt,
      DifferentialGeometry.mfderiv_subtype_val]
    ext v
    rfl
  have hc : (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).continuousLinearMapAt ℝ x =
      (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p.1).continuousLinearMapAt ℝ x.1 := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hu,
      TangentBundle.continuousLinearMapAt_trivializationAt hm]
    exact hd
  apply LinearEquiv.ext
  intro v
  calc
    DifferentialGeometry.Topology.Manifold.Background.tangentChartEquiv U p x hx v =
        (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).continuousLinearMapAt ℝ x v :=
      (Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p) hx v).symm
    _ = (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p.1).continuousLinearMapAt ℝ x.1 v :=
      congrArg (fun A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => A v) hc
    _ = DifferentialGeometry.Topology.Manifold.Background.tangentChartEquiv M p.1 x.1 hxM v :=
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p.1) hxM v

def restrictOrientation (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    (U : TopologicalSpace.Opens M) : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection U where
  orientation x := o.orientation x.1
  locally_constant := by
    intro p x hx
    have hxM : x.1 ∈ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p.1).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq,
        OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
    obtain ⟨V, hVo, hxV, hVm, hV⟩ := o.locally_constant p.1 x.1 hxM
    let W : Set U := Subtype.val ⁻¹' V
    have hWm : W ⊆ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet := by
      intro y hy
      simpa only [TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq,
        OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hVm hy
    refine ⟨W, hVo.preimage continuous_subtype_val, hxV, hWm, ?_⟩
    intro y hy
    rw [tangentChartEquiv_restrictOpen U p y (hWm hy) (hVm hy),
      tangentChartEquiv_restrictOpen U p x hx hxM]
    exact hV y.1 hy

end OpenOrientation

def componentOrientation (c : ConnectedComponents P.Carrier) :
    DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (P.componentOpen c) where
  orientation x := P.orientation.orientation x.1
  locally_constant := (restrictOrientation P.orientation (P.componentOpen c)).locally_constant

def component (c : ConnectedComponents P.Carrier) : OrientedThreeStage.{u} where
  Carrier := P.componentOpen c
  topology := inferInstance
  charts := inferInstance
  smooth := inferInstance
  hausdorff := inferInstance
  compact := P.component_compact c
  orientation := P.componentOrientation c

def componentMetric (g : P.Metric) (c : ConnectedComponents P.Carrier) : (P.component c).Metric :=
  g.restrictOpen (P.componentOpen c)



end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
