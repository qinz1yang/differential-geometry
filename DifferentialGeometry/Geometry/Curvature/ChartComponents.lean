module

public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.ManifoldComponents
public import DifferentialGeometry.Geometry.Connection.LeviCivita.DifferenceCoordinates
public import DifferentialGeometry.Geometry.Connection.ChartBridge.CovariantDerivativeCoordinates
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Local
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

noncomputable section

open Bundle Set Function
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] [I.Boundaryless] in
private theorem inner_sum_right (g : SmoothRiemannianMetric I M) (x : M)
    (u : TangentSpace I x)
    (c : Fin (Module.finrank ℝ E) → ℝ) (w : Fin (Module.finrank ℝ E) → TangentSpace I x) :
    g.inner x u (∑ m, c m • w m) = ∑ m, c m * g.inner x u (w m) := by
  classical
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem rm04ChartComp (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i j k n : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
        (metricCov_smooth (I := I) g₂) x
        (vec4 (I := I) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n x)) =
      ∑ l : Fin (Module.finrank ℝ E),
        chartRiemannTensor (I := I) g₂ α i j k l (extChartAt I α x) *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x n l := by
  classical
  have : CovariantDerivative.ContMDiffCovariantDerivative
      (metricCov (I := I) g₂) (∞ : WithTop ℕ∞) := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₂
  have : CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) (g₂)) ∞ := by
    exact
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative (I := I) (g₂))
  have hchart := riemannOp_chartBasisVec_alpha_eq (I := I) g₂ α i j k hx
  rw [CovariantDerivative.riemannCurvature04At_apply_const,
    connectionRiemannCurvatureField_tangentConst_eq_riemannOp (metricCov (I := I) g₂)
      (metricCov_smooth (I := I) g₂) x _ _ _,
    show riemannOp (cov := metricCov (I := I) g₂) x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
        = riemannOp (cov := leviCivitaConnection (I := I) g₂) x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) from rfl,
    hchart, inner_sum_right]
  exact Finset.sum_congr rfl fun l _ => by rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem rm04ChartMap (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (K : Fin 4 → Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
        (metricCov_smooth (I := I) g₂) x
        (fun a : Fin 4 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (K a) x) =
      ∑ l : Fin (Module.finrank ℝ E),
        chartRiemannTensor (I := I) g₂ α (K 2) (K 0) (K 1) l (extChartAt I α x) *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x (K 3) l := by
  have hvec : (fun a : Fin 4 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (K a) x) =
      vec4 (I := I) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (K 0) x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (K 1) x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (K 2) x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (K 3) x) := by
    funext a
    fin_cases a <;> rfl
  rw [hvec]
  exact rm04ChartComp (I := I) g₁ g₂ α (K 2) (K 0) (K 1) (K 3) hx

omit [NeZero (Module.finrank ℝ E)] in
theorem rmChartComp (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (K : Fin 4 → Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    rmDiffLowAt (I := I) g₁ g₂ x
        (fun a : Fin 4 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (K a) x) =
      ∑ l : Fin (Module.finrank ℝ E),
        (chartRiemannTensor (I := I) g₁ α (K 2) (K 0) (K 1) l (extChartAt I α x) -
            chartRiemannTensor (I := I) g₂ α (K 2) (K 0) (K 1) l (extChartAt I α x)) *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x (K 3) l := by
  classical
  have hvec : (fun a : Fin 4 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (K a) x) =
      vec4 (I := I) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (K 0) x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (K 1) x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (K 2) x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (K 3) x) := by
    funext a
    fin_cases a <;> rfl
  rw [hvec, rmDiffLowAt_apply,
    show metricRm04At (I := I) g₁ x =
        CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₁)
          (metricCov_smooth (I := I) g₁) x from rfl,
    rm04ChartComp (I := I) g₁ g₁ α (K 2) (K 0) (K 1) (K 3) hx,
    rm04ChartComp (I := I) g₁ g₂ α (K 2) (K 0) (K 1) (K 3) hx,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => (sub_mul _ _ _).symm

end DifferentialGeometry.Geometry.Curvature
