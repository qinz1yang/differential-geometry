module

public import DifferentialGeometry.Topology.Ehresmann.SideBoundaryInterval
public import DifferentialGeometry.Topology.Manifold.Corner
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

theorem exists_regular_open {φ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hφ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ U) {c : M} (hcU : c ∈ U)
    (hc : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ c ≠ 0) :
    ∃ U' : Set M, IsOpen U' ∧ c ∈ U' ∧ U' ⊆ U ∧
      ∀ y ∈ U', mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ y ≠ 0 := by
  let _ : T2Space M := inferInstance
  let Uo : TopologicalSpace.Opens M := ⟨U, hU⟩
  let φU : Uo → ℝ := fun u => φ u
  have hφU : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ φU :=
    hφ.comp_contMDiff contMDiff_subtype_val fun x => x.2
  let S : Set Uo := {u | Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φU u)}
  have hS : IsOpen S := DifferentialGeometry.Topology.Ehresmann.isOpen_setOf_surjective_mfderiv hφU
  have hder : ∀ u : Uo, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φU u =
      DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) φ u := by
    intro u
    rw [DifferentialGeometry.mfderiv_restrict_open]
    rfl
  refine ⟨Subtype.val '' S, hU.isOpenMap_subtype_val S hS, ⟨⟨c, hcU⟩, ?_, rfl⟩, ?_, ?_⟩
  · change Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φU ⟨c, hcU⟩)
    rw [hder]
    exact (LinearMap.surjective_iff_ne_zero (f := (DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) φ c).toLinearMap)).2
      (fun h0 => hc (ContinuousLinearMap.ext fun w => DFunLike.congr_fun h0 w))
  · rintro y ⟨u, -, rfl⟩
    exact u.2
  · rintro y ⟨u, huS, rfl⟩
    change Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φU u) at huS
    rw [hder] at huS
    have hu0 := (LinearMap.surjective_iff_ne_zero (f := (DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) φ u).toLinearMap)).1 huS
    intro h
    exact hu0 (LinearMap.ext fun w => DFunLike.congr_fun h w)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
