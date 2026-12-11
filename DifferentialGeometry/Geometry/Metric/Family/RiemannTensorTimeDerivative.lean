module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Expansion
public import DifferentialGeometry.Geometry.Coordinates.Frame.Coordinate

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Family

open _root_.Bundle
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

section MetricFamilyDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem hasDerivWithinAt_rm04_of_coordinate_derivatives
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (V : (Fin 4 → CoordinateIdx (𝕜 := Real) E) → Real)
    (hD : ∀ m, HasDerivWithinAt
      (fun s : Real ↦ S.rm04 s x₀
        (fun q ↦ coordinateFrameAt (I := I) x₀ (m q) x₀))
      (V m) D.carrier (t : Real))
    (v : Fin 4 → TangentSpace I x₀) :
    HasDerivWithinAt
      (fun s : Real ↦ S.rm04 s x₀ v)
      (∑ m : Fin 4 → CoordinateIdx (𝕜 := Real) E,
        V m * ∏ q : Fin 4,
          (coordinateFrameAtToBasis (I := I) x₀).coord (m q) (v q))
      D.carrier (t : Real) := by
  classical
  have hexp :
      (fun s : Real ↦ S.rm04 s x₀ v) =
        fun s : Real ↦
          ∑ m : Fin 4 → CoordinateIdx (𝕜 := Real) E,
            S.rm04 s x₀
                (fun q ↦ coordinateFrameAt (I := I) x₀ (m q) x₀) *
              ∏ q : Fin 4,
                (coordinateFrameAtToBasis (I := I) x₀).coord (m q) (v q) := by
    funext s
    rw [tensor0S_apply_eq_sum
      (I := I) (coordinateFrameAtToBasis (I := I) x₀) (S.rm04 s x₀) v]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [component0S_apply]
    congr 2
    funext q
    exact coordinateFrameAt_toBasis_apply (I := I) x₀ (m q)
  rw [hexp]
  refine HasDerivWithinAt.fun_sum ?_
  intro m _
  exact (hD m).mul_const _

end MetricFamilyDerivative

end DifferentialGeometry.Geometry.Metric.Family
