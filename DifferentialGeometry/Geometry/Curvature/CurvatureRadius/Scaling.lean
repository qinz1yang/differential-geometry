module

public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBoundScaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormBridge
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaleGeometry
public import DifferentialGeometry.Geometry.Metric.Scaling.Volume
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open Set
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Geometry.Collapse

section ChartSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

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

omit [SigmaCompactSpace M] in
private theorem sectionalBoundedBelowAt_scaleMetric_iff {c : ℝ} (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {x : M} {K : ℝ} :
    SectionalBoundedBelowAt (scaleMetric c hc g) x K ↔ SectionalBoundedBelowAt g x (K * c) := by
  constructor
  · intro h v w
    have h1 := h v w
    simp only [scaleMetric_inner,
      DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale c hc g x v w w v] at h1
    have heq : K * (c * g.inner x v v * (c * g.inner x w w) - (c * g.inner x v w) ^ 2) =
        c * (K * c * (g.inner x v v * g.inner x w w - g.inner x v w ^ 2)) := by
      ring
    rw [heq] at h1
    exact le_of_mul_le_mul_left h1 hc
  · intro h
    have h1 := DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelowAt.scaleMetric h c hc
    rwa [mul_div_cancel_right₀ K hc.ne'] at h1

end ChartSpace

section Rescaled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem radialScaled_sectional_bound (g : SmoothRiemannianMetric I M) {p : M} {R κ r : ℝ}
    (hR : 0 < R)
    (hsec : ∀ z ∈ Metric.ball p (r * R), SectionalBoundedBelowAt g z (-(κ / R) ^ 2)) :
    letI := m.rescale R⁻¹ (inv_pos.mpr hR)
    ∀ z ∈ Metric.ball p r,
      SectionalBoundedBelowAt (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g) z
        (-κ ^ 2) := by
  intro z hz
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have hz' : R⁻¹ * dist z p < r := hz
  rw [sectionalBoundedBelowAt_scaleMetric_iff]
  have he : -κ ^ 2 * R⁻¹ ^ 2 = -(κ / R) ^ 2 := by ring
  rw [he]
  apply hsec z
  change dist z p < r * R
  rw [← div_eq_inv_mul, div_lt_iff₀ hR] at hz'
  exact hz'

theorem sectionalBoundedBelowAt_rescaled_ball (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (p : M) {ρ L : ℝ} (hρ : 0 < ρ)
    (hsec : ∀ y ∈ riemannianBallOf g p (L * ρ),
      SectionalBoundedBelowAt g y (-((L * ρ) ^ 2)⁻¹))
    (y : M)
    (hy : y ∈ @Metric.ball M (m.rescale ρ⁻¹ (inv_pos.mpr hρ)).toPseudoMetricSpace p L) :
    SectionalBoundedBelowAt (scaleMetric (ρ⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρ) 2) g) y
      (-(L ^ 2)⁻¹) := by
  rw [sectionalBoundedBelowAt_scaleMetric_iff]
  have hy' : y ∈ riemannianBallOf g p (L * ρ) := by
    rw [@Metric.mem_ball, MetricSpace.rescale_dist] at hy
    change riemannianEDistOf g p y < ENNReal.ofReal (L * ρ)
    rw [hmetric, dist_comm]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr ?_
    rwa [inv_mul_lt_iff₀ hρ, mul_comm] at hy
  have h := hsec y hy'
  have heq : -(L ^ 2)⁻¹ * ρ⁻¹ ^ 2 = -((L * ρ) ^ 2)⁻¹ := by
    rw [mul_pow, mul_inv, inv_pow]
    ring
  rwa [heq]

end Rescaled

section ChartSpace2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem volumeCollapsedAtCurvatureScale_scaleMetric_iff (hdim : Module.finrank ℝ E = 3) (c : ℝ)
    (hc : 0 < c) {g : SmoothRiemannianMetric I M} {w : ℝ} {p : M} :
    volumeCollapsedAtCurvatureScale (scaleMetric c hc g) w p ↔
      volumeCollapsedAtCurvatureScale g w p := by
  unfold volumeCollapsedAtCurvatureScale
  refine forall_pos_iff_of_mul (Real.sqrt_pos.mpr hc) fun t _ => ?_
  have hcr : curvatureRadius (scaleMetric c hc g) p = ENNReal.ofReal (Real.sqrt c * t) ↔
      curvatureRadius g p = ENNReal.ofReal t := by
    rw [curvatureRadius_scaleMetric, ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
    exact ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
      ENNReal.ofReal_ne_top
  rw [hcr, ballVolume_scaleMetric_le_iff hdim]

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
    have hcr : ENNReal.ofReal (Real.sqrt c * t) < curvatureRadius (scaleMetric c hc g) p ↔
        ENNReal.ofReal t < curvatureRadius g p := by
      rw [curvatureRadius_scaleMetric, ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
      exact ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
        ENNReal.ofReal_ne_top
    rw [hcr, le_ballVolume_scaleMetric_iff hdim, riemannianBallOf_scaleMetric]
    simp only [curvatureDerivativeNorm_scaleMetric_le_iff]
  constructor
  · intro h t hw₀ hw ht
    exact key.mp (fun r hr hw₀' hw' => h r hw₀' hw' hr) t ht hw₀ hw
  · intro h r hw₀ hw hr
    exact key.mpr (fun t ht hw₀' hw' => h t hw₀' hw' ht) r hr hw₀ hw

end ChartSpace2

end DifferentialGeometry.Geometry.Collapse
