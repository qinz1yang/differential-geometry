module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.LocalRegularity.Defs
public import DifferentialGeometry.Analysis.Calculus.GrowthBounds

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem curveShorteningRegularityLambda_inner_eq_add (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda x t : ℝ)
    (v w : TangentSpace I (c.projection.lift x t) × ℝ) :
    c.inner g lambda x t v w = c.inner g 0 x t v w + lambda ^ 2 * v.2 * w.2 := by
  simp only [ProductCurve.inner, pow_two, mul_assoc, mul_zero, zero_mul, add_zero]

theorem curveShorteningRegularityLambda_normSq_eq_add (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda x t : ℝ) (V : c.Field (I := I)) :
    c.normSq g lambda V x t = c.normSq g 0 V x t + lambda ^ 2 * (V x t).2 ^ 2 := by
  simp only [ProductCurve.normSq, ProductCurve.inner, pow_two, mul_assoc, mul_zero, zero_mul,
    add_zero]

theorem curveShorteningRegularityLambda_inner_self_mono (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) {lambda₁ lambda₂ : ℝ} (h₀ : 0 ≤ lambda₁)
    (h₁₂ : lambda₁ ≤ lambda₂) (x t : ℝ)
    (v : TangentSpace I (c.projection.lift x t) × ℝ) :
    c.inner g lambda₁ x t v v ≤ c.inner g lambda₂ x t v v := by
  simp only [ProductCurve.inner, mul_assoc]
  have hs : lambda₁ ^ 2 ≤ lambda₂ ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self h₀ h₁₂
  have h2 : lambda₁ ^ 2 * (v.2 * v.2) ≤ lambda₂ ^ 2 * (v.2 * v.2) :=
    mul_le_mul_of_nonneg_right hs (mul_self_nonneg v.2)
  linarith only [h2]

theorem curveShorteningRegularityLambda_inner_self_lt (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) {lambda₁ lambda₂ : ℝ} (h₀ : 0 ≤ lambda₁)
    (h₁₂ : lambda₁ < lambda₂) (x t : ℝ)
    (v : TangentSpace I (c.projection.lift x t) × ℝ) (hv : v.2 ≠ 0) :
    c.inner g lambda₁ x t v v < c.inner g lambda₂ x t v v := by
  simp only [ProductCurve.inner, mul_assoc]
  have hs : lambda₁ ^ 2 < lambda₂ ^ 2 := by
    simpa only [pow_two] using mul_self_lt_mul_self h₀ h₁₂
  have h2 : lambda₁ ^ 2 * (v.2 * v.2) < lambda₂ ^ 2 * (v.2 * v.2) :=
    mul_lt_mul_of_pos_right hs (mul_self_pos.mpr hv)
  linarith only [h2]

theorem curveShorteningRegularityLambda_normSq_mono (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) {lambda₁ lambda₂ : ℝ} (h₀ : 0 ≤ lambda₁)
    (h₁₂ : lambda₁ ≤ lambda₂) (V : c.Field (I := I)) (x t : ℝ) :
    c.normSq g lambda₁ V x t ≤ c.normSq g lambda₂ V x t := by
  simp only [ProductCurve.normSq, ProductCurve.inner, mul_assoc]
  have hs : lambda₁ ^ 2 ≤ lambda₂ ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self h₀ h₁₂
  have h2 : lambda₁ ^ 2 * ((V x t).2 * (V x t).2) ≤ lambda₂ ^ 2 * ((V x t).2 * (V x t).2) :=
    mul_le_mul_of_nonneg_right hs (mul_self_nonneg (V x t).2)
  linarith only [h2]

theorem curveShorteningRegularityLambda_normSq_le_one (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) {lambda : ℝ} (h₀ : 0 ≤ lambda) (h₁ : lambda ≤ 1)
    (V : c.Field (I := I)) (x t : ℝ) :
    c.normSq g lambda V x t ≤ c.normSq g 1 V x t :=
  curveShorteningRegularityLambda_normSq_mono c g h₀ h₁ V x t

theorem curveShorteningRegularityLambda_speed_mono (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) {lambda₁ lambda₂ : ℝ} (h₀ : 0 ≤ lambda₁)
    (h₁₂ : lambda₁ ≤ lambda₂) (x t : ℝ) :
    c.speed g lambda₁ x t ≤ c.speed g lambda₂ x t := by
  simp only [ProductCurve.speed]
  exact Real.sqrt_le_sqrt
    (curveShorteningRegularityLambda_inner_self_mono c g h₀ h₁₂ x t (c.X x t))

theorem curveShorteningRegularityLambda_speed_le_one (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) {lambda : ℝ} (h₀ : 0 ≤ lambda) (h₁ : lambda ≤ 1)
    (x t : ℝ) : c.speed g lambda x t ≤ c.speed g 1 x t :=
  curveShorteningRegularityLambda_speed_mono c g h₀ h₁ x t

theorem curveShorteningRegularityLambdaEstimateAt_of_lambdaOne_field_bound (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (F : ℝ → c.Field (I := I)) (A : ℕ → ℝ) (m : ℕ)
    (tstar : ℝ)
    (h : ∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 → ∀ x t, tstar < t →
      c.normSq g 1 (F lambda) x t ≤ A m * (t - tstar) ^ (-((m : ℤ) + 1))) :
    ∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 → ∀ x t, tstar < t →
      c.normSq g lambda (F lambda) x t ≤ A m * (t - tstar) ^ (-((m : ℤ) + 1)) := by
  intro lambda h₀ h₁ x t ht
  exact (curveShorteningRegularityLambda_normSq_le_one c g h₀.le h₁ (F lambda) x t).trans
    (h lambda h₀ h₁ x t ht)

theorem curveShorteningRegularityLambda_zero_field_bound (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda tstar : ℝ) (A : ℕ → ℝ) (m : ℕ)
    (hA : 0 < A m) {x t : ℝ} (ht : tstar < t) :
    c.normSq g lambda (fun _ _ => (0, 0)) x t ≤ A m * (t - tstar) ^ (-((m : ℤ) + 1)) := by
  have hz : c.normSq g lambda (fun _ _ => (0, 0)) x t = 0 := by
    simp only [ProductCurve.normSq, ProductCurve.inner, map_zero, mul_zero, zero_add]
  rw [hz]
  exact le_of_lt (mul_pos hA (zpow_pos (by linarith only [ht] : (0 : ℝ) < t - tstar) _))

variable [FiniteDimensional ℝ E] [CompleteSpace E] [t2M : T2Space M]
variable {D : RealTimeInterval} {a b : ℝ}
end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
