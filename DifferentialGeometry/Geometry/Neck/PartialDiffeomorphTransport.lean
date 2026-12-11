module

public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Topology.Manifold.OpenTarget
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

public section

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]

theorem trans_subtypeVal_symm_source {N : Type*} [TopologicalSpace N]
    [ChartedSpace ThreeSpace N] (U : TopologicalSpace.Opens M) (x : U)
    (Φ : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) :
    (Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).symm).source = Φ.source ∩ Φ ⁻¹' (U : Set M) := by
  rw [PartialDiffeomorph.trans_source]
  change Φ.source ∩ Φ ⁻¹' (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).target = _
  rw [U.openPartialHomeomorphSubtypeCoe_target]

theorem trans_subtypeVal_symm_coe {N : Type*} [TopologicalSpace N]
    [ChartedSpace ThreeSpace N] (U : TopologicalSpace.Opens M) (x : U)
    (Φ : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) {y : N}
    (hy : Φ y ∈ (U : Set M)) :
    ((Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).symm) y : M) = Φ y := by
  rw [PartialDiffeomorph.trans_apply]
  apply (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).right_inv'
  change Φ y ∈ (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).target
  rwa [U.openPartialHomeomorphSubtypeCoe_target]

theorem trans_subtypeVal_symm_mfderiv {N : Type*} [TopologicalSpace N]
    [ChartedSpace ThreeSpace N] (U : TopologicalSpace.Opens M) (x : U)
    (Φ : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) {y : N}
    (hy : y ∈ (Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).symm).source) :
    mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      (Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
        (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).symm) y =
      mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y := by
  have hmem : (Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).symm).source ∈ 𝓝 y :=
    (PartialDiffeomorph.open_source (Φ.trans
      (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
        (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).symm)).mem_nhds hy
  have hlocal : (fun z => ((Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).symm) z : M)) =ᶠ[𝓝 y] Φ :=
    Filter.eventuallyEq_of_mem hmem
      (fun z hz => trans_subtypeVal_symm_coe U x Φ (y := z)
        ((trans_subtypeVal_symm_source U x Φ).le hz).2)
  exact (DifferentialGeometry.mfderiv_subtypeVal_comp
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (J := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).symm) y).symm.trans hlocal.mfderiv_eq

end DifferentialGeometry.Geometry.Neck
