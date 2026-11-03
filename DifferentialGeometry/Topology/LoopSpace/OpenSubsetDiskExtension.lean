module

public import DifferentialGeometry.Topology.Manifold.BoundaryExtrema
public import DifferentialGeometry.Topology.LoopSpace.WeaklyMonotone.Fibers
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

theorem frontier_of_profile {ρ : X → ℝ} {x : X} (hx0 : ρ x = 0)
    (hd : mfderiv (𝓡 3) 𝓘(ℝ) ρ x ≠ 0) (hcont : Continuous ρ) :
    x ∈ frontier {y | ρ y ≤ 0} :=
  DifferentialGeometry.Topology.Manifold.mem_frontier_sublevel_of_mfderiv_ne_zero
    (I := 𝓡 3) hx0 hd hcont

theorem range_subset_of_weakJordan_boundary {M : Type*} [TopologicalSpace M] {S : Set M}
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

theorem smoothDiskExtension_val_comp (U : Opens X) {q : C(closedDisk, U)} {Uext : ℂ → U}
    (h : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Uext) :
    SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3))
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) (fun z => (Uext z : X)) :=
  h.comp ⟨Subtype.val, continuous_subtype_val⟩ contMDiff_subtype_val

theorem injective_mfderiv_val_comp (U : Opens X) {Uext : ℂ → U} {z : ℂ}
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Uext z)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun y => (Uext y : X)) z) := by
  rw [DifferentialGeometry.mfderiv_subtypeVal_comp (I := 𝓘(ℝ, ℂ)) (J := 𝓡 3) Uext z]
  exact h

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] in
theorem isEmbedding_val_comp (U : Opens X) {q : C(closedDisk, U)}
    (hq : Topology.IsEmbedding q) :
    Topology.IsEmbedding ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) :=
  Topology.IsEmbedding.subtypeVal.comp hq

end OpenSubset

end DifferentialGeometry.RicciFlow.LongTime
