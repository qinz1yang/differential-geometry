module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.Frame
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff Matrix

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem hessFun_congr_of_chartChristoffel_eq
    (g h : SmoothRiemannianMetric I M)
    (hΓ : ∀ (α : M) (i j k : Fin (Module.finrank ℝ E)) (y : E),
      Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k y =
        Connection.ChartBridge.Christoffel.chartChristoffel (I := I) h α i j k y)
    (F : M → ℝ) :
    hessFun (I := I) g F = hessFun (I := I) h F := by
  ext x v w
  rw [hessFun_apply, hessFun_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hΓfun : Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g x i j =
      Connection.ChartBridge.Christoffel.chartChristoffel (I := I) h x i j := by
    funext k y
    exact hΓ x i j k y
  simp only [chartHessianTensor_def, hΓfun]

theorem hessFun_congr_of_leviCivita_eq
    [T2Space M] [I.Boundaryless]
    (g h : SmoothRiemannianMetric I M)
    (hc : DifferentialGeometry.Geometry.Connection.leviCivitaConnection
      (I := I) g =
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection
        (I := I) h)
    (F : M → ℝ) :
    hessFun (I := I) g F = hessFun (I := I) h F := by
  ext x v w
  rw [hessFun_apply, hessFun_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hxmem : x ∈ DifferentialGeometry.Geometry.Coordinates.coordinateFrameSet
      (I := I) x :=
    DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_mem (I := I) x
  have hΓ : ∀ k : Fin (Module.finrank ℝ E),
      Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g x i j k (extChartAt I x x) =
        Connection.ChartBridge.Christoffel.chartChristoffel (I := I) h x i j k (extChartAt I x x) := by
    intro k
    rw [DifferentialGeometry.Geometry.Connection.ChartBridge.chartChristoffel_eq_sum_coordinateFrame
      (I := I) g x hxmem i j k,
      DifferentialGeometry.Geometry.Connection.ChartBridge.chartChristoffel_eq_sum_coordinateFrame
      (I := I) h x hxmem i j k]
    simp only [hc]
  simp only [chartHessianTensor_def]
  rw [Finset.sum_congr rfl (fun k _ => by rw [hΓ k])]

end DifferentialGeometry.Geometry.Operator
