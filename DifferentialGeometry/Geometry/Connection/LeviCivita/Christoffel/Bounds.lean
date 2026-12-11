module

public import DifferentialGeometry.Geometry.Geodesic.Equation.Basic
public import DifferentialGeometry.Analysis.Normed.BasisBilinear

public section

open scoped Manifold BigOperators ContDiff

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Analysis.Multilinear.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem norm_chartChristoffelContraction_le
    (g : SmoothRiemannianMetric I M) (p : M) (x u v : E) {C : ℝ}
    (hC : 0 ≤ C) (hΓ : ∀ i j k, ‖ChartBridge.Christoffel.chartChristoffel g p i j k x‖ ≤ C) :
    ‖chartChristoffelContraction g p u v x‖ ≤
      (C * (∑ i, ‖((chartModelBasis E).coord i).toContinuousLinearMap‖) ^ 2 *
        (∑ k, ‖chartModelBasis E k‖)) * ‖u‖ * ‖v‖ := by
  classical
  have hΓ' : ∀ i j k, |ChartBridge.Christoffel.chartChristoffel g p i j k x| ≤ C :=
    fun i j k => by simpa only [Real.norm_eq_abs] using hΓ i j k
  simpa only [chartChristoffelContraction_def, chartCoord_def,
    Module.Basis.coord_apply] using
    DifferentialGeometry.Analysis.norm_basis_bilinear_le
      (chartModelBasis E) (fun i j k => ChartBridge.Christoffel.chartChristoffel g p i j k x) hC hΓ' u v

end DifferentialGeometry.Geometry.Connection
