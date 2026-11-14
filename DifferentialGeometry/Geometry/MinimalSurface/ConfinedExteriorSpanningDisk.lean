module

public import DifferentialGeometry.Topology.LoopSpace.OpenSubsetDiskExtension
public import DifferentialGeometry.Geometry.MinimalSurface.ExteriorDiskWeakJordan

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.MinimalSurface

theorem exists_exteriorSpanningDisk_of_confined {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {ρ : X → ℝ} (hρc : Continuous ρ) {a : ℝ} (ha : 0 < a)
    (hdρ : ∀ x, 0 ≤ ρ x → ρ x < a → mfderiv (𝓡 3) 𝓘(ℝ) ρ x ≠ 0)
    {γ : freeLoop X} (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ)
    (U : Opens X) {q : C(closedDisk, U)}
    (hwj : DiskWeakJordanTrace γ ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q))
    (hrange : Set.range ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) ⊆
      {x | ρ x ≤ 0})
    (hint : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z ∈ interior {x | ρ x ≤ 0})
    (hzero : ∀ θ : loopCircle, ρ (((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q)
      (diskBoundary θ)) = 0)
    (hMY : Function.Injective q ∧
      ∃ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z)) :
    ∃ u : C(closedDisk, X), isExteriorSpanningDisk {x | ρ x ≤ 0} γ u := by
  obtain ⟨hq, Q, hQ, hinj⟩ := hMY
  have hemb : Topology.IsEmbedding q := (q.continuous.isClosedEmbedding hq).isEmbedding
  have hfront : Set.range γ ⊆ frontier {x | ρ x ≤ 0} :=
    range_subset_of_weakJordan_boundary hwj fun θ =>
      frontier_of_profile (hzero θ) (hdρ _ (hzero θ).ge (hzero θ ▸ ha)) hρc
  exact exists_isExteriorSpanningDisk_of_weakJordan hγ hwj hrange hint hfront
    ⟨fun z => (Q z : X), smoothDiskExtension_val_comp U hQ, isEmbedding_val_comp U hemb,
      fun z hz => injective_mfderiv_val_comp U (hinj z hz)⟩

end DifferentialGeometry.Geometry.MinimalSurface
