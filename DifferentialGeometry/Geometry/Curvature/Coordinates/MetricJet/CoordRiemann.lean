module

public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates

set_option autoImplicit false

noncomputable section

open scoped _root_.Manifold ContDiff

local instance leviCivitaConnection_isContMDiff_alias015_CoordRiemann
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := I) g

namespace DifferentialGeometry.RicciFlow

open Bundle

open scoped Manifold ContDiff

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [I.Boundaryless]

theorem coord_eq
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (idx : Fin 4 → Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) x₀) :
    DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) g x
        (fun k : Fin 4 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (idx k) x)
      = ∑ l : Fin (Module.finrank ℝ E),
          chartRiemannTensor (I := I) g x₀ (idx 2) (idx 0) (idx 1) l (extChartAt I x₀ x) *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x₀ x (idx 3) l := by
  have hcov := leviCivita_contMDiffCovariantDerivativeLocally (I := I) g
  have hvec : (fun k : Fin 4 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (idx k) x)
      = DifferentialGeometry.Geometry.Curvature.vec4
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (idx 0) x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (idx 1) x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (idx 2) x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (idx 3) x) := by
    funext k; fin_cases k <;> rfl
  rw [hvec, metricRm04At_eq_riemannCurvature04At,
    CovariantDerivative.riemannCurvature04At_apply_const,
    connectionRiemannCurvatureField_tangentConst_eq_riemannOp (cov := LeviCivita (I := I) g) (hcov := hcov),
    riemannOp_chartBasisVec_alpha_eq (I := I) g x₀ (idx 2) (idx 0) (idx 1) hx, map_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [map_smul, smul_eq_mul, ← DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]

end DifferentialGeometry.RicciFlow
