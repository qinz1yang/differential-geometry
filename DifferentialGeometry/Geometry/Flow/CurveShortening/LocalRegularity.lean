module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Evolution
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Product
public import DifferentialGeometry.Geometry.Flow.CurveShortening.LocalRegularity.Defs
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space
public import DifferentialGeometry.Geometry.Curvature.ArcLengthEnergy

public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

omit [CompleteSpace E] in
theorem sliceRegularity [I.Boundaryless] (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M)
    (J : Set ℝ)
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J) (t : ℝ) (ht : t ∈ J) :
    c.SliceRegularity g t where
  speed_continuous := (c.speed_contDiff g J hc hi t ht).continuous
  curvatureSq_continuous := (c.curvatureSq_contDiff g J hc hi t ht).continuous
  curvatureSq_speed_periodic := c.curvatureSq_speed_periodic g J hc hi t ht

end CurveMap

variable [SigmaCompactSpace M] [t2M : T2Space M]

omit [CompleteSpace E] [SigmaCompactSpace M] t2M in
theorem arc_totalCurvature_le_sqrt [I.Boundaryless] (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (p q t : ℝ) (hpq : p ≤ q) (hqp : q ≤ p + 1)
    (ht : t ∈ J) :
    c.arcTotalCurvature g p q t ≤ Real.sqrt (c.arcLength g p q t * c.arcEnergy g p q t) ∧
    c.arcEnergy g p q t ≤ c.energy g t := by
  have hslice := c.sliceRegularity g J hc hi t ht
  constructor
  · exact DifferentialGeometry.Geometry.arcTotalCurvature_le_sqrt_arcLength_mul_arcEnergy
      (g t) (fun x => c.lift x t) hslice.speed_continuous hslice.curvatureSq_continuous hpq
  · exact DifferentialGeometry.Geometry.arcEnergy_le_energy_of_periodic
      (g t) (fun x => c.lift x t) hslice.speed_continuous hslice.curvatureSq_continuous
      hslice.curvatureSq_speed_periodic hqp

private theorem zpow_neg_le_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    y ^ (-(n : ℤ)) ≤ x ^ (-(n : ℤ)) := by
  rw [zpow_neg, zpow_neg]
  exact (inv_le_inv₀ (pow_pos (lt_of_lt_of_le hx hxy) n) (pow_pos hx n)).2
    (pow_le_pow_left₀ hx.le hxy n)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem productCurve_normSq_nonneg (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (V : c.Field (I := I)) (x t : ℝ) :
    0 ≤ c.normSq g lambda V x t := by
  rw [ProductCurve.normSq, ProductCurve.inner]
  refine add_nonneg (DifferentialGeometry.metric_inner_self_nonneg (g t) (c.projection.lift x t) (V x t).1) ?_
  nlinarith [sq_nonneg (V x t).2, sq_nonneg lambda]

omit [CompleteSpace E] [SigmaCompactSpace M] t2M in
theorem productCurve_energy_nonneg (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda t : ℝ) : 0 ≤ c.energy g lambda t :=
  intervalIntegral.integral_nonneg zero_le_one fun x _ =>
    mul_nonneg (productCurve_normSq_nonneg c g lambda (c.curvatureVector g lambda) x t)
      (c.speed_nonneg g lambda x t)

omit [CompleteSpace E] [SigmaCompactSpace M] t2M in
theorem productCurve_arcTotalCurvature_le_sqrt (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (c : ProductCurve M) {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (p q t : ℝ) (hpq : p ≤ q) (hqp : q ≤ p + 1)
    (ht : t ∈ J)
    (hslice : c.SmoothOn (I := I) J → c.ImmersedOn (I := I) J → t ∈ J →
      c.SliceRegularity g lambda t) :
    c.arcTotalCurvature g lambda p q t ≤
      Real.sqrt (c.arcLength g lambda p q t * c.arcEnergy g lambda p q t) ∧
    c.arcEnergy g lambda p q t ≤ c.energy g lambda t := by
  have hslice' := hslice hc hi ht
  constructor
  · have h := DifferentialGeometry.Geometry.intervalIntegral_sqrt_mul_le_sqrt_mul
      hslice'.speed_continuous hslice'.curvatureSq_continuous
      (fun x => c.speed_nonneg g lambda x t)
      (fun x => productCurve_normSq_nonneg c g lambda (c.curvatureVector g lambda) x t) hpq
    simpa only [ProductCurve.arcTotalCurvature, ProductCurve.arcLength, ProductCurve.arcEnergy,
      ProductCurve.curvature, mul_comm] using h
  · have h := DifferentialGeometry.Geometry.intervalIntegral_le_integral_zero_one_of_periodic
      hslice'.curvatureSq_speed_periodic
      (hslice'.curvatureSq_continuous.mul hslice'.speed_continuous |>.intervalIntegrable 0 1)
      (fun x => mul_nonneg
        (productCurve_normSq_nonneg c g lambda (c.curvatureVector g lambda) x t)
        (c.speed_nonneg g lambda x t)) hqp
    simpa only [ProductCurve.arcEnergy, ProductCurve.energy, ProductCurve.integral] using h

private theorem zpow_neg_one_half_eq (d : ℝ) (hd : d ≠ 0) : (d / 2) ^ (-(1 : ℤ)) = 2 / d := by
  rw [zpow_neg_one]
  field_simp

omit [CompleteSpace E] [SigmaCompactSpace M] t2M in
theorem productCurve_iteratedDs_zero (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (V : c.Field (I := I)) :
    c.iteratedDs g lambda 0 V = V := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] t2M in
theorem productCurve_curvature_le_of_window {c : ProductCurve M}
    (g : ℝ → SmoothRiemannianMetric I M) (lambda x t w A d : ℝ) (hd : 0 < d) (hA : 0 ≤ A)
    (hlo : d / 2 ≤ t - w)
    (hbound : c.normSq g lambda (c.curvatureVector g lambda) x t ≤ A * (t - w) ^ (-(1 : ℤ))) :
    c.curvature g lambda x t ≤ Real.sqrt (2 * A / d) := by
  have hz : (t - w) ^ (-(1 : ℤ)) ≤ (d / 2) ^ (-(1 : ℤ)) :=
    zpow_neg_le_of_le (by linarith) hlo 1
  have h1 : A * (t - w) ^ (-(1 : ℤ)) ≤ A * (d / 2) ^ (-(1 : ℤ)) :=
    mul_le_mul_of_nonneg_left hz hA
  have h2 : (d / 2) ^ (-(1 : ℤ)) = 2 / d := zpow_neg_one_half_eq d (by linarith)
  have h3 : A * (2 / d) = 2 * A / d := by ring
  exact Real.sqrt_le_sqrt (hbound.trans (h1.trans_eq (by rw [h2, h3])))

variable [compactM : CompactSpace M] [nonemptyM : Nonempty M] [hBoundary : I.Boundaryless]
include t2M compactM nonemptyM hBoundary
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}


omit [CompleteSpace E] [SigmaCompactSpace M] compactM nonemptyM t2M in
theorem good_time_arc_bound (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) {δ r B : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hB : 0 < B) (hrB : r ≤ δ ^ 2 / B)
    (t : ℝ) (ht : t ∈ J) (hE : c.energy g t ≤ B) :
    ∀ p q : ℝ, p ≤ q → q ≤ p + 1 → c.arcLength g p q t = r →
      c.arcTotalCurvature g p q t ≤ δ := by
  intro p q hpq hqp hlen
  obtain ⟨hcs, he⟩ := arc_totalCurvature_le_sqrt g c hc hi p q t hpq hqp ht
  have hprod : c.arcLength g p q t * c.arcEnergy g p q t ≤ δ ^ 2 := by
    rw [hlen]
    exact (mul_le_mul_of_nonneg_left (he.trans hE) hr.le).trans
      ((le_div_iff₀ hB).mp hrB)
  exact hcs.trans ((Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq hδ.le))

end DifferentialGeometry.Geometry.Flow.CurveShortening
