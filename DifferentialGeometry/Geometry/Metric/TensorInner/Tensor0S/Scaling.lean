module

public import DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.Inverse
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S


noncomputable section

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem metricInvBasis_scale
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv) :
    TensorInner.Cotangent.MetricInverseInBasis (I := I) (scaleMetric (I := I) c hc g) x basis
      (fun i j => c⁻¹ * gInv i j) := by
  intro i k
  have hc0 : c ≠ 0 := ne_of_gt hc
  constructor
  · calc
      ∑ j, (c⁻¹ * gInv i j) *
          (scaleMetric (I := I) c hc g).inner x (basis j) (basis k)
          = ∑ j, gInv i j * g.inner x (basis j) (basis k) := by
            apply Finset.sum_congr rfl
            intro j _hj
            simp [scaleMetric_inner]
            field_simp [hc0]
      _ = if i = k then 1 else 0 := (hinv i k).1
  · calc
      ∑ j, (scaleMetric (I := I) c hc g).inner x (basis i) (basis j) *
          (c⁻¹ * gInv j k)
          = ∑ j, g.inner x (basis i) (basis j) * gInv j k := by
            apply Finset.sum_congr rfl
            intro j _hj
            simp [scaleMetric_inner]
            field_simp [hc0]
      _ = if i = k then 1 else 0 := (hinv i k).2

theorem normSq0S_smul
    (g : SmoothRiemannianMetric I M) {x : M} {s : Nat}
    (c : Real) (A : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s x) :
    FiberMetric.normSq0S (I := I) g x s (c • A) = c ^ 2 * FiberMetric.normSq0S (I := I) g x s A := by
  let D := FiberMetric.tensor0SMetricData (I := I) g x s
  change D.flat (c • A) (c • A) = c ^ 2 * D.flat A A
  calc
    D.flat (c • A) (c • A) = (c • D.flat A) (c • A) := by
      rw [D.flat.map_smul]
    _ = c * D.flat A (c • A) := by rfl
    _ = c * (c * D.flat A A) := by rw [(D.flat A).map_smul]; rfl
    _ = c ^ 2 * D.flat A A := by ring

theorem sqrt_normSq0S_smul
    (gRef : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (c : Real)
    (A :
      TensorField.Tensor0SSpace
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x) :
    Real.sqrt (FiberMetric.normSq0S (I := I) gRef x s (c • A)) =
      |c| * Real.sqrt (FiberMetric.normSq0S (I := I) gRef x s A) := by
  rw [Tensor0S.normSq0S_smul]
  rw [Real.sqrt_mul (sq_nonneg c)]
  rw [Real.sqrt_sq_eq_abs]

theorem normSq0S_scale
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    {x : M} (s : Nat) (A : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s x) :
    FiberMetric.normSq0S (I := I) (scaleMetric (I := I) c hc g) x s A =
      (c⁻¹) ^ s * FiberMetric.normSq0S (I := I) g x s A := by
  classical
  let basis : Module.Basis (DifferentialGeometry.Geometry.Coordinates.CoordinateIdx
      (𝕜 := Real) E) Real (TangentSpace I x) :=
    DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l =>
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent
        (I := I) g x k l (extChartAt I x x)
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv :=
    Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) g x
  have hinvScale :
      TensorInner.Cotangent.MetricInverseInBasis (I := I) (scaleMetric (I := I) c hc g) x basis
        (fun i j => c⁻¹ * gInv i j) :=
    metricInvBasis_scale (I := I) c hc g basis gInv hinv
  rw [FiberMetric.normSq0S_eq_coord (I := I) (scaleMetric (I := I) c hc g) x s basis
      (fun i j => c⁻¹ * gInv i j) hinvScale A,
    FiberMetric.normSq0S_eq_coord (I := I) g x s basis gInv hinv A]
  unfold FiberMetric.coordInner0S
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  ring

theorem normSq0S_two_scale
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    {x : M} (A : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 x) :
    FiberMetric.normSq0S (I := I) (scaleMetric (I := I) c hc g) x 2 A =
      c⁻¹ * c⁻¹ * FiberMetric.normSq0S (I := I) g x 2 A := by
  classical
  let basis : Module.Basis (DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E)
      Real (TangentSpace I x) :=
    DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l =>
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent
        (I := I) g x k l (extChartAt I x x)
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv :=
    Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) g x
  have hinvScale :
      TensorInner.Cotangent.MetricInverseInBasis (I := I) (scaleMetric (I := I) c hc g) x basis
        (fun i j => c⁻¹ * gInv i j) :=
    metricInvBasis_scale (I := I) c hc g basis gInv hinv
  rw [FiberMetric.normSq0S_two_eq_coord (I := I) (scaleMetric (I := I) c hc g) x basis
      (fun i j => c⁻¹ * gInv i j) hinvScale A,
    FiberMetric.normSq0S_two_eq_coord (I := I) g x basis gInv hinv A]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  apply Finset.sum_congr rfl
  intro k _hk
  apply Finset.sum_congr rfl
  intro l _hl
  ring

end


end DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S
