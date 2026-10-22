import DifferentialGeometry.Geometry.MinimalSurface.ExteriorDiskArea
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ExistenceReduction
import DifferentialGeometry.Topology.Manifold.BoundaryExtrema
import DifferentialGeometry.Topology.Manifold.OpenSubtype

set_option autoImplicit false
noncomputable section

open Filter Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

theorem frontier_of_profile_RB {ρ : X → ℝ} {x : X} (hx0 : ρ x = 0)
    (hd : mfderiv (𝓡 3) 𝓘(ℝ) ρ x ≠ 0) (hcont : Continuous ρ) :
    x ∈ frontier {y | ρ y ≤ 0} := by
  have hclosed : IsClosed {y | ρ y ≤ 0} := isClosed_le hcont continuous_const
  rw [frontier, hclosed.closure_eq]
  refine ⟨hx0.le, fun hint => ?_⟩
  have hmax : IsLocalMax ρ x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hint] with y hy
    exact hx0 ▸ hy
  have hb := DifferentialGeometry.Topology.Manifold.isBoundaryPoint_of_isLocalMax_of_mfderiv_ne_zero
    (I := 𝓡 3) hmax hd
  exact ((𝓡 3).isBoundaryPoint_iff_not_isInteriorPoint x).mp hb
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 3) (x := x))

theorem range_subset_of_weakJordan_boundary_RB {M : Type*} [TopologicalSpace M] {S : Set M}
    {γ : freeLoop M} {u : C(closedDisk, M)} (hu : DiskWeakJordanTrace γ u)
    (hb : ∀ θ : loopCircle, u (diskBoundary θ) ∈ S) : Set.range γ ⊆ S := by
  obtain ⟨σ, hσ, htr⟩ := hu
  rintro _ ⟨θ, rfl⟩
  obtain ⟨θ₀, rfl⟩ := hσ.surjective θ
  have h := congrArg (fun f : freeLoop M => f θ₀) htr
  change u (diskBoundary θ₀) = γ (σ θ₀) at h
  rw [← h]
  exact hb θ₀

section OpenSubset

theorem smoothDiskExtension_val_comp_RB (U : Opens X) {q : C(closedDisk, U)} {Uext : ℂ → U}
    (h : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Uext) :
    SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3))
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) (fun z => (Uext z : X)) :=
  h.comp ⟨Subtype.val, continuous_subtype_val⟩ contMDiff_subtype_val

theorem injective_mfderiv_val_comp_RB (U : Opens X) {Uext : ℂ → U} {z : ℂ}
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Uext z)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun y => (Uext y : X)) z) := by
  rw [DifferentialGeometry.mfderiv_subtypeVal_comp (I := 𝓘(ℝ, ℂ)) (J := 𝓡 3) Uext z]
  exact h

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] in
theorem isEmbedding_val_comp_RB (U : Opens X) {q : C(closedDisk, U)}
    (hq : Topology.IsEmbedding q) :
    Topology.IsEmbedding ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) :=
  Topology.IsEmbedding.subtypeVal.comp hq

end OpenSubset

end DifferentialGeometry.RicciFlow.LongTime
