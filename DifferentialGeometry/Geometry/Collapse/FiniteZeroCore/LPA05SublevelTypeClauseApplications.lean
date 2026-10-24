import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SublevelTypes

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function Manifold
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.VectorBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

theorem isCompact_of_partialDiffeomorph_image {M N : Type*} [TopologicalSpace M]
    [ChartedSpace E3 M] [TopologicalSpace N] [ChartedSpace E3 N]
    (Ψ : PartialDiffeomorph I3 I3 M N ∞) {A : Set M} (hA : A ⊆ Ψ.source)
    (hK : IsCompact (Ψ '' A)) : IsCompact A := by
  have htgt : Ψ '' A ⊆ Ψ.target :=
    Ψ.toPartialEquiv.image_source_eq_target ▸ image_mono hA
  have hsymm : Ψ.symm '' (Ψ '' A) = A := by
    rw [← image_comp]
    exact (image_congr fun y hy => Ψ.toPartialEquiv.left_inv (hA hy)).trans (image_id _)
  rw [← hsymm]
  exact hK.image_of_continuousOn (Ψ.symm.contMDiffOn.continuousOn.mono htgt)

theorem isCompact_of_sublevel_types {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [CompactSpace M] {oM : ManifoldOrientation I3 M 3} {Nc : Type}
    [TopologicalSpace Nc] [ChartedSpace E3 Nc] {A : Set M}
    (h : CompactModelSublevel oM Nc A ∨ PointSoulCoreSublevel Nc A ∨ CircleSoulCoreSublevel Nc A ∨
      ProjectiveSoulCoreSublevel Nc A ∨ KleinSoulCoreSublevel Nc A) : IsCompact A := by
  rcases h with ⟨hA, -⟩ | ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hAs, hΨA, -⟩ |
      ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hAs, hΨA, -⟩ |
      ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hAs,
        hΨA, -⟩ |
      ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hAs,
        hΨA, -⟩
  · rw [hA]
    exact isCompact_univ
  · exact isCompact_of_partialDiffeomorph_image Ψ hAs (hΨA ▸ isCompact_discCore D T₀)
  · exact isCompact_of_partialDiffeomorph_image Ψ hAs (hΨA ▸ isCompact_discCore D T₀)
  · exact isCompact_of_partialDiffeomorph_image Ψ hAs (hΨA ▸ isCompact_discCore D T₀)
  · exact isCompact_of_partialDiffeomorph_image Ψ hAs (hΨA ▸ isCompact_discCore D T₀)

end DifferentialGeometry.Geometry.Collapse
