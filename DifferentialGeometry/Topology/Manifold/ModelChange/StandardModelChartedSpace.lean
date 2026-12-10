module

public import DifferentialGeometry.Topology.Manifold.ModelChange.StandardModel
import all DifferentialGeometry.Topology.Manifold.ModelChange.StandardModel

public section

noncomputable section
open scoped Manifold ContDiff

open DifferentialGeometry.Topology.Manifold.ModelChange (standardCharts standardDiffeomorph standard_mfld)

namespace DifferentialGeometry.Topology.Manifold.ModelChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [I.Boundaryless]

theorem exists_standard_chartedSpace :
    ∃ c : ChartedSpace E Q,
      letI : ChartedSpace E Q := c
      IsManifold 𝓘(ℝ, E) ∞ Q ∧ Nonempty (Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ Q) := by
  refine ⟨standardCharts (I := I) (M := Q) (ContinuousLinearEquiv.refl ℝ E), ?_, ?_⟩
  · exact standard_mfld (I := I) (M := Q) (ContinuousLinearEquiv.refl ℝ E)
  · exact ⟨standardDiffeomorph (I := I) (M := Q) (ContinuousLinearEquiv.refl ℝ E)⟩

end DifferentialGeometry.Topology.Manifold.ModelChange
