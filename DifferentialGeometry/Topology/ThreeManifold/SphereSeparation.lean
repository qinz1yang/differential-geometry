module

public import DifferentialGeometry.Topology.Manifold.SmoothBicollar
public import DifferentialGeometry.Topology.VanKampen.SmoothCollarRealization
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity

public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem exists_twoSidedSeparation_of_smoothSphere {M : Type u} [TopologicalSpace M]
    [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold ThreeModel ∞ M]
    [ConnectedSpace M] [SimplyConnectedSpace M]
    (e : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → M) (he : IsSmoothEmbedding (𝓡 2) ThreeModel ∞ e) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ U ∪ V = (Set.range e)ᶜ ∧
      closure U = U ∪ Set.range e ∧ closure V = V ∪ Set.range e := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨c⟩ := exists_smoothTwoSidedCollar_of_smoothSphereEmbedding e he
  let h := c.toTwoSidedCollar
  have hconn : ∀ y : ((Set.range e)ᶜ : Set M), IsConnected (Subtype.val '' connectedComponent y) :=
    fun y => isConnected_connectedComponent.image (Subtype.val : ((Set.range e)ᶜ : Set M) → M)
      continuous_subtype_val.continuousOn
  exact ⟨h.negativeSide, h.positiveSide, h.isOpen_negativeSide, h.isOpen_positiveSide,
    hconn h.negativePoint, hconn h.positivePoint,
    h.disjoint_negativeSide_positiveSide,
    h.complement_eq_negativeSide_union_positiveSide.symm,
    h.closure_negativeSide, h.closure_positiveSide⟩

end DifferentialGeometry.Topology.ThreeManifold
