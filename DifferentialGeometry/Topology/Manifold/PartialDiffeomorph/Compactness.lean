import Mathlib.Geometry.Manifold.LocalDiffeomorph
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Manifold.PartialDiffeomorph

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H N]

theorem isCompact_of_image (Φ : PartialDiffeomorph I I M N ∞) {A : Set M}
    (hA : A ⊆ Φ.source) (hK : IsCompact (Φ '' A)) : IsCompact A := by
  have htgt : Φ '' A ⊆ Φ.target :=
    Φ.toPartialEquiv.image_source_eq_target ▸ image_mono hA
  have hsymm : Φ.symm '' (Φ '' A) = A := by
    rw [← image_comp]
    exact (image_congr fun y hy => Φ.toPartialEquiv.left_inv (hA hy)).trans (image_id _)
  rw [← hsymm]
  exact hK.image_of_continuousOn (Φ.symm.contMDiffOn.continuousOn.mono htgt)

end DifferentialGeometry.Manifold.PartialDiffeomorph
