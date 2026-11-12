module

public import Mathlib.Geometry.Manifold.Instances.Real
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RegularSublevelAtlas

@[expose] public section

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

def shiftAtlas' {K : Set M} (C : SmoothBoundaryAtlas I 2 K) : SmoothBoundaryAtlas I 2 K where
  ambientChart y := (C.ambientChart y).trans (SmoothBoundaryAtlas.affineDiffeomorph
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
    ((1 - C.ambientChart y y.val 1) • EuclideanSpace.single 1 1)).toPartialDiffeomorph
  mem_source y := by
    rw [PartialDiffeomorph.trans_source]
    exact ⟨C.mem_source y, mem_univ _⟩
  mem_iff y z hz := by
    rw [C.mem_iff y z hz.1]
    change 0 ≤ C.ambientChart y z 0 ↔
      0 ≤ (C.ambientChart y z + (1 - C.ambientChart y y.val 1) • EuclideanSpace.single 1 1 :
        EuclideanSpace ℝ (Fin 2)) 0
    simp

theorem isBoundaryPoint_shift_iff {K : Set M} (C : SmoothBoundaryAtlas I 2 K) (x : K) :
    @ModelWithCorners.IsBoundaryPoint ℝ _ (EuclideanSpace ℝ (Fin 2)) _ _ (EuclideanHalfSpace 2) _
      (𝓡∂ 2) K _ (shiftAtlas' C).toChartedSpace x ↔ C.ambientChart x x.val 0 = 0 := by
  rw [(shiftAtlas' C).isBoundaryPoint_iff]
  rw [show (shiftAtlas' C).ambientChart x =
    (C.ambientChart x).trans (SmoothBoundaryAtlas.affineDiffeomorph
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
      ((1 - C.ambientChart x x.val 1) • EuclideanSpace.single 1 1)).toPartialDiffeomorph from rfl]
  rw [PartialDiffeomorph.trans_apply]
  change (C.ambientChart x x.val + (1 - C.ambientChart x x.val 1) •
    EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) 0 = 0 ↔ _
  simp

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
