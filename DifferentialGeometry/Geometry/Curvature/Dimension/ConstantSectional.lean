module

public import DifferentialGeometry.Geometry.Curvature.ScalarTrace
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas

@[expose] public section

noncomputable section

open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [BoundarylessManifold I M]

theorem ricciSharp_eq_smul_of_hasConstantSectionalCurvature
    {g : SmoothRiemannianMetric I M} {κ : ℝ}
    (hg : HasConstantSectionalCurvature g κ) (x : M) (v : TangentSpace I x) :
    ricciSharp g x v = (((Module.finrank ℝ E : ℝ) - 1) * κ) • v := by
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro w
  rw [inner_ricciSharp, ricci_of_op g x κ
    (riemannOp_eq_smul_of_hasConstantSectionalCurvature hg x) v w]
  simp only [map_smul, smul_apply, smul_eq_mul]

theorem metricScalarAt_eq_of_hasConstantSectionalCurvature
    {g : SmoothRiemannianMetric I M} {κ : ℝ}
    (hg : HasConstantSectionalCurvature g κ) (x : M) :
    metricScalarAt g x =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ := by
  have hlin : (ricciSharp g x).toLinearMap =
      (((Module.finrank ℝ E : ℝ) - 1) * κ) •
        (LinearMap.id : TangentSpace I x →ₗ[ℝ] TangentSpace I x) := by
    ext v
    exact ricciSharp_eq_smul_of_hasConstantSectionalCurvature hg x v
  rw [metricScalar_eq_trace_ricciSharp, hlin, map_smul, LinearMap.trace_id]
  change ((Module.finrank ℝ E : ℝ) - 1) * κ * (Module.finrank ℝ E : ℝ) =
    (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ
  ring

end Curvature
end Geometry
end DifferentialGeometry

end
