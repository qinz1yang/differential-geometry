module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentity
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoordRiemann
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Expansion
public import DifferentialGeometry.Geometry.Coordinates.Frame.Coordinate
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Local

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
open scoped _root_.Manifold ContDiff

namespace DifferentialGeometry

open Bundle Manifold Set
open scoped Manifold _root_.Topology ContDiff

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

omit [InnerProductSpace ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem metricRm04StandardAt_eq_chartRiemannCLM
    (g : SmoothRiemannianMetric I M) (x : M) (X Y Z W : TangentSpace I x) :
    metricRm04StandardAt (I := I) g x X Y Z W
      = g.inner x W (chartRiemannCLM (I := I) g x X Y Z) := by
  rw [metricRm04StandardAt_apply,
    show metricRm04At (I := I) g x
        = riemannCurvature04At g (metricCov (I := I) g) (metricCov_smooth (I := I) g) x from rfl,
    riemannCurvature04At_apply_const]
  have : ContMDiffCovariantDerivative (metricCov (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative g
  rw [connectionRiemannCurvatureField_tangentConst_eq_riemannOp (metricCov (I := I) g)
      (metricCov_smooth (I := I) g) x X Y Z,
    show riemannOp (cov := metricCov (I := I) g) x X Y Z
        = riemannOp (cov := leviCivitaConnection (I := I) g) x X Y Z from rfl,
    riemannOp_eq_chartRiemannCLM_apply]

omit [InnerProductSpace ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem eq_inner_riem
    (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    metricRm04StandardAt (I := I) g x X Y Z W =
      g.inner x W (riemannOp (cov := leviCivitaConnection (I := I) g) x X Y Z) := by
  rw [metricRm04StandardAt_eq_chartRiemannCLM]
  rw [show riemannOp (cov := leviCivitaConnection (I := I) g) x X Y Z =
    riemannOp (cov := leviCivitaConnection (I := I) g) x X Y Z from rfl]
  rw [riemannOp_eq_chartRiemannCLM_apply]

end DifferentialGeometry

namespace DifferentialGeometry.Geometry.Curvature

open Bundle Manifold
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem metricScalarAt_eq_zero_of_metricRm04At_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (hRm : metricRm04At (I := I) g x = 0) :
    metricScalarAt (I := I) g x = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete Real E
  have hOp (u v w : TangentSpace I x) :
      riemannOp (leviCivitaConnection (I := I) g) x u v w = 0 := by
    let R := riemannOp (leviCivitaConnection (I := I) g) x u v w
    have hinner : g.inner x R R = 0 := by
      rw [← DifferentialGeometry.eq_inner_riem (I := I) g x u v w R]
      rw [metricRm04StandardAt_apply, hRm]
      rfl
    by_contra hR
    exact (ne_of_gt (g.pos x R hR)) hinner
  apply metricScalarAt_eq_zero_of_ricciTensor_eq_zero (I := I) g x
  intro v w
  have hEndo : ricciEndo (I := I) g x v w = 0 := by
    ext u
    exact hOp u v w
  rw [ricciTensor_apply, hEndo, map_zero]

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

open Set Filter Bundle
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped _root_.Topology Manifold ContDiff BigOperators

section ChartRiemann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem chartRiemannTensor_eq_sum_metricRm04At_mul_chartInvGramMatrix
    (g : SmoothRiemannianMetric I M) (α : M)
    (a b c m : Fin (Module.finrank Real E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartRiemannTensor (I := I) g α c a b m (extChartAt I α x) =
      ∑ d : Fin (Module.finrank Real E),
        chartInvGramMatrix (I := I) g α x m d *
          metricRm04At (I := I) g x
            (fun k : Fin 4 =>
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α
                (![a, b, c, d] k) x) := by
  classical
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  have hterm : ∀ d : Fin (Module.finrank Real E),
      metricRm04At (I := I) g x
          (fun k : Fin 4 =>
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α
              (![a, b, c, d] k) x) =
        ∑ l : Fin (Module.finrank Real E),
          chartRiemannTensor (I := I) g α c a b l (extChartAt I α x) *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x d l := by
    intro d
    have h := coord_eq (I := I) g α ![a, b, c, d] hx
    simpa only [Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.empty_eq] using h
  have hGram : ∀ l : Fin (Module.finrank Real E),
      (∑ d : Fin (Module.finrank Real E),
          chartInvGramMatrix (I := I) g α x m d *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x d l) =
        if l = m then 1 else 0 := by
    intro l
    have hmul := congrFun (congrFun
      (chartInvGramMatrix_mul_chartGramMatrix (I := I) g α hbase) m) l
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    simpa only [eq_comm] using hmul
  calc chartRiemannTensor (I := I) g α c a b m (extChartAt I α x)
      = ∑ l : Fin (Module.finrank Real E),
          chartRiemannTensor (I := I) g α c a b l (extChartAt I α x) *
            (if l = m then 1 else 0) := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro l _ hl
          simp only [hl, ite_false, mul_zero]
        · intro hm
          exact absurd (Finset.mem_univ m) hm
    _ = ∑ l : Fin (Module.finrank Real E),
          chartRiemannTensor (I := I) g α c a b l (extChartAt I α x) *
            (∑ d : Fin (Module.finrank Real E),
              chartInvGramMatrix (I := I) g α x m d *
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x d l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hGram l]
    _ = ∑ l : Fin (Module.finrank Real E),
          ∑ d : Fin (Module.finrank Real E),
            chartRiemannTensor (I := I) g α c a b l (extChartAt I α x) *
              (chartInvGramMatrix (I := I) g α x m d *
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x d l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ d : Fin (Module.finrank Real E),
          ∑ l : Fin (Module.finrank Real E),
            chartRiemannTensor (I := I) g α c a b l (extChartAt I α x) *
              (chartInvGramMatrix (I := I) g α x m d *
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x d l) :=
        Finset.sum_comm
    _ = ∑ d : Fin (Module.finrank Real E),
          chartInvGramMatrix (I := I) g α x m d *
            (∑ l : Fin (Module.finrank Real E),
              chartRiemannTensor (I := I) g α c a b l (extChartAt I α x) *
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x d l) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ d : Fin (Module.finrank Real E),
          chartInvGramMatrix (I := I) g α x m d *
            metricRm04At (I := I) g x
              (fun k : Fin 4 =>
                DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α
                  (![a, b, c, d] k) x) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hterm d]

end ChartRiemann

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
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x₀ : M)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (V : (Fin 4 → CoordinateIdx (𝕜 := Real) E) → Real)
    (hD : ∀ m, HasDerivWithinAt
      (fun s : Real ↦ S.base.rm04 s x₀
        (fun q ↦ coordinateFrameAt (I := I) x₀ (m q) x₀))
      (V m) D.carrier (t : Real))
    (v : Fin 4 → TangentSpace I x₀) :
    HasDerivWithinAt
      (fun s : Real ↦ S.base.rm04 s x₀ v)
      (∑ m : Fin 4 → CoordinateIdx (𝕜 := Real) E,
        V m * ∏ q : Fin 4,
          (coordinateFrameAtToBasis (I := I) x₀).coord (m q) (v q))
      D.carrier (t : Real) := by
  classical
  have hexp :
      (fun s : Real ↦ S.base.rm04 s x₀ v) =
        fun s : Real ↦
          ∑ m : Fin 4 → CoordinateIdx (𝕜 := Real) E,
            S.base.rm04 s x₀
                (fun q ↦ coordinateFrameAt (I := I) x₀ (m q) x₀) *
              ∏ q : Fin 4,
                (coordinateFrameAtToBasis (I := I) x₀).coord (m q) (v q) := by
    funext s
    rw [tensor0S_apply_eq_sum
      (I := I) (coordinateFrameAtToBasis (I := I) x₀) (S.base.rm04 s x₀) v]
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

section ChartGram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem chartGramOnE_sum_eq_inner
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M) {t : ℝ}
    (hγ : γ t ∈ (trivializationAt E (TangentSpace I) α).baseSet) (A B : E) :
    (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
          chartCoord (E := E) i A * chartCoord (E := E) j B) =
      g.inner (γ t)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ t) A)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ t) B) := by
  classical
  rw [inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g α A B]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hsrc : γ t ∈ (extChartAt I α).source := by
    rw [DifferentialGeometry.Tensor.Coordinates.extChartAt_source_eq_chartAt_source (I := I)]
    rwa [TangentBundle.trivializationAt_baseSet] at hγ
  rw [chartGramOnE_def, chartCurve_def, (extChartAt I α).left_inv hsrc]

end ChartGram

end DifferentialGeometry.Geometry.Curvature
