module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Collapse.CurvatureRadiusScaling
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormBridge
public import DifferentialGeometry.Geometry.Metric.Scaling.Volume

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open Set
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] in
theorem ballVolume_scaleMetric_finrank (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (p : M) (r : ℝ) :
    ballVolume (scaleMetric c hc g) p (Real.sqrt c * r) =
      ENNReal.ofReal (Real.sqrt c) ^ Module.finrank ℝ E * ballVolume g p r :=
  volume_riemannianBallOf_scaleMetric c hc g p r

omit [CompleteSpace E] in
theorem ballVolume_scaleMetric (hdim : Module.finrank ℝ E = 3) (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    ballVolume (scaleMetric c hc g) p (Real.sqrt c * r) =
      ENNReal.ofReal (Real.sqrt c) ^ 3 * ballVolume g p r := by
  rw [ballVolume_scaleMetric_finrank, hdim]

omit [SigmaCompactSpace M] in
theorem ofReal_mul_lt_curvatureRadius_scaleMetric_iff (c : ℝ) (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {p : M} {t : ℝ} :
    ENNReal.ofReal (Real.sqrt c * t) < curvatureRadius (scaleMetric c hc g) p ↔
      ENNReal.ofReal t < curvatureRadius g p := by
  rw [curvatureRadius_scaleMetric, ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  exact ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
    ENNReal.ofReal_ne_top

omit [SigmaCompactSpace M] in
theorem curvatureRadius_scaleMetric_eq_ofReal_mul_iff (c : ℝ) (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {p : M} {t : ℝ} :
    curvatureRadius (scaleMetric c hc g) p = ENNReal.ofReal (Real.sqrt c * t) ↔
      curvatureRadius g p = ENNReal.ofReal t := by
  rw [curvatureRadius_scaleMetric, ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  exact ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
    ENNReal.ofReal_ne_top

private theorem ofReal_mul_sqrt_mul_pow_three (c : ℝ) (hc : 0 < c) (w t : ℝ) :
    ENNReal.ofReal (w * (Real.sqrt c * t) ^ 3) =
      ENNReal.ofReal (Real.sqrt c) ^ 3 * ENNReal.ofReal (w * t ^ 3) := by
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg c), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

omit [CompleteSpace E] in
theorem ballVolume_scaleMetric_le_iff (hdim : Module.finrank ℝ E = 3) (c : ℝ) (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {p : M} {w t : ℝ} :
    ballVolume (scaleMetric c hc g) p (Real.sqrt c * t) ≤
        ENNReal.ofReal (w * (Real.sqrt c * t) ^ 3) ↔
      ballVolume g p t ≤ ENNReal.ofReal (w * t ^ 3) := by
  rw [ballVolume_scaleMetric hdim, ofReal_mul_sqrt_mul_pow_three c hc]
  exact ENNReal.mul_le_mul_iff_right
    (pow_ne_zero 3 (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

omit [CompleteSpace E] in
theorem le_ballVolume_scaleMetric_iff (hdim : Module.finrank ℝ E = 3) (c : ℝ) (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {p : M} {w t : ℝ} :
    ENNReal.ofReal (w * (Real.sqrt c * t) ^ 3) ≤
        ballVolume (scaleMetric c hc g) p (Real.sqrt c * t) ↔
      ENNReal.ofReal (w * t ^ 3) ≤ ballVolume g p t := by
  rw [ballVolume_scaleMetric hdim, ofReal_mul_sqrt_mul_pow_three c hc]
  exact ENNReal.mul_le_mul_iff_right
    (pow_ne_zero 3 (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

omit [SigmaCompactSpace M] in
theorem curvatureDerivativeNorm_scaleMetric_le_iff (c : ℝ) (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {k : ℕ} {x : M} {B t : ℝ} :
    curvatureDerivativeNorm (scaleMetric c hc g) k x ≤ B * ((Real.sqrt c * t) ^ (k + 2))⁻¹ ↔
      curvatureDerivativeNorm g k x ≤ B * (t ^ (k + 2))⁻¹ := by
  have hpos : 0 < c * Real.sqrt c ^ k := mul_pos hc (pow_pos (Real.sqrt_pos.mpr hc) k)
  have hrhs : B * ((Real.sqrt c * t) ^ (k + 2))⁻¹ = B * (t ^ (k + 2))⁻¹ / (c * Real.sqrt c ^ k) := by
    rw [mul_pow, pow_add, Real.sq_sqrt hc.le]
    field_simp
  rw [curvatureDerivativeNorm_scaleMetric_div, hrhs]
  exact div_le_div_iff_of_pos_right hpos

private theorem forall_pos_iff_of_mul {s : ℝ} (hs : 0 < s) {P Q : ℝ → Prop}
    (h : ∀ t : ℝ, 0 < t → (P (s * t) ↔ Q t)) :
    (∀ r : ℝ, 0 < r → P r) ↔ ∀ t : ℝ, 0 < t → Q t := by
  constructor
  · intro hP t ht
    exact (h t ht).mp (hP (s * t) (mul_pos hs ht))
  · intro hQ r hr
    have ht : 0 < r / s := div_pos hr hs
    have hr' : s * (r / s) = r := by field_simp
    rw [← hr']
    exact (h (r / s) ht).mpr (hQ (r / s) ht)

theorem volumeCollapsedAtCurvatureScale_scaleMetric_iff (hdim : Module.finrank ℝ E = 3) (c : ℝ)
    (hc : 0 < c) {g : SmoothRiemannianMetric I M} {w : ℝ} {p : M} :
    volumeCollapsedAtCurvatureScale (scaleMetric c hc g) w p ↔
      volumeCollapsedAtCurvatureScale g w p := by
  unfold volumeCollapsedAtCurvatureScale
  refine forall_pos_iff_of_mul (Real.sqrt_pos.mpr hc) fun t _ => ?_
  rw [curvatureRadius_scaleMetric_eq_ofReal_mul_iff, ballVolume_scaleMetric_le_iff hdim]

theorem curvatureDerivativesControlled_scaleMetric_iff (hdim : Module.finrank ℝ E = 3) (c : ℝ)
    (hc : 0 < c) {g : SmoothRiemannianMetric I M} {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ} :
    curvatureDerivativesControlled (scaleMetric c hc g) K A w₀ ↔
      curvatureDerivativesControlled g K A w₀ := by
  unfold curvatureDerivativesControlled
  refine forall_congr' fun p => forall_congr' fun w => ?_
  have key : (∀ r : ℝ, 0 < r → w₀ ≤ w → w < euclideanThreeUnitBallVolume →
      ENNReal.ofReal r < curvatureRadius (scaleMetric c hc g) p →
      ENNReal.ofReal (w * r ^ 3) ≤ ballVolume (scaleMetric c hc g) p r →
      ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf (scaleMetric c hc g) p r,
        curvatureDerivativeNorm (scaleMetric c hc g) k q ≤ A w * (r ^ (k + 2))⁻¹) ↔
      (∀ t : ℝ, 0 < t → w₀ ≤ w → w < euclideanThreeUnitBallVolume →
      ENNReal.ofReal t < curvatureRadius g p →
      ENNReal.ofReal (w * t ^ 3) ≤ ballVolume g p t →
      ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf g p t,
        curvatureDerivativeNorm g k q ≤ A w * (t ^ (k + 2))⁻¹) := by
    refine forall_pos_iff_of_mul (Real.sqrt_pos.mpr hc) fun t _ => ?_
    rw [ofReal_mul_lt_curvatureRadius_scaleMetric_iff, le_ballVolume_scaleMetric_iff hdim,
      riemannianBallOf_scaleMetric]
    simp only [curvatureDerivativeNorm_scaleMetric_le_iff]
  constructor
  · intro h t hw₀ hw ht
    exact key.mp (fun r hr hw₀' hw' => h r hw₀' hw' hr) t ht hw₀ hw
  · intro h r hw₀ hw hr
    exact key.mpr (fun t ht hw₀' hw' => h t hw₀' hw' ht) r hr hw₀ hw

end DifferentialGeometry.Geometry.Collapse
