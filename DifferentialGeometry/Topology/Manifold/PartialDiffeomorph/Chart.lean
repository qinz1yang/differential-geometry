import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
import DifferentialGeometry.Topology.Manifold.EuclideanBoundaryCoordinates

open scoped Manifold ContDiff

namespace DifferentialGeometry.PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {H : Type*} [TopologicalSpace H]
variable (I : ModelWithCorners 𝕜 E H) [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

protected noncomputable def extChartAt (n : WithTop ℕ∞) [IsManifold I n M] (x : M) :
    PartialDiffeomorph I 𝓘(𝕜, E) M E n where
  toPartialEquiv := _root_.extChartAt I x
  open_source := isOpen_extChartAt_source x
  open_target := isOpen_extChartAt_target x
  contMDiffOn_toFun := by
    simpa only [_root_.extChartAt_source] using
      (contMDiffOn_extChartAt (I := I) (n := n) (x := x))
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm x

@[simp]
theorem extChartAt_toPartialEquiv (n : WithTop ℕ∞) [IsManifold I n M] (x : M) :
    (PartialDiffeomorph.extChartAt I n x).toPartialEquiv = _root_.extChartAt I x := rfl

end DifferentialGeometry.PartialDiffeomorph

namespace DifferentialGeometry.Manifold.PartialDiffeomorph

variable {E E' M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace P] [ChartedSpace E' P]
  [IsManifold 𝓘(ℝ, E') ∞ P]

theorem exists_source_apply_eq_of_linearEquiv (L : E ≃L[ℝ] E') (x : M) (y : P) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') M P ∞, x ∈ Φ.source ∧ Φ x = y := by
  let c := DifferentialGeometry.PartialDiffeomorph.extChartAt 𝓘(ℝ, E) ∞ x
  let d := DifferentialGeometry.PartialDiffeomorph.extChartAt 𝓘(ℝ, E') ∞ y
  let Ld := L.toDiffeomorph.toPartialDiffeomorph
  let τ := (DifferentialGeometry.Topology.translateDiffeomorph
    (extChartAt 𝓘(ℝ, E') y y - L (extChartAt 𝓘(ℝ, E) x x))).toPartialDiffeomorph
  refine ⟨(c.trans Ld).trans (τ.trans d.symm), ?_, ?_⟩
  · have h1 : x ∈ (c.trans Ld).source := by
      rw [_root_.PartialDiffeomorph.trans_source]
      exact ⟨mem_extChartAt_source x, Set.mem_univ _⟩
    have h2 : (c.trans Ld) x ∈ (τ.trans d.symm).source := by
      rw [_root_.PartialDiffeomorph.trans_source]
      refine ⟨Set.mem_univ _, ?_⟩
      change L (extChartAt 𝓘(ℝ, E) x x) +
        (extChartAt 𝓘(ℝ, E') y y - L (extChartAt 𝓘(ℝ, E) x x)) ∈ d.target
      have hτ : L (extChartAt 𝓘(ℝ, E) x x) +
          (extChartAt 𝓘(ℝ, E') y y - L (extChartAt 𝓘(ℝ, E) x x)) =
          extChartAt 𝓘(ℝ, E') y y := by abel
      rw [hτ]
      exact mem_extChartAt_target y
    exact ⟨h1, h2⟩
  · change (extChartAt 𝓘(ℝ, E') y).symm
      (L (extChartAt 𝓘(ℝ, E) x x) +
        (extChartAt 𝓘(ℝ, E') y y - L (extChartAt 𝓘(ℝ, E) x x))) = y
    have hτ : L (extChartAt 𝓘(ℝ, E) x x) +
        (extChartAt 𝓘(ℝ, E') y y - L (extChartAt 𝓘(ℝ, E) x x)) =
        extChartAt 𝓘(ℝ, E') y y := by abel
    rw [hτ]
    exact extChartAt_to_inv y

end DifferentialGeometry.Manifold.PartialDiffeomorph
