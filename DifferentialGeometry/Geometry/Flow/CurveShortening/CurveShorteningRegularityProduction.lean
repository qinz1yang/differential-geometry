module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.LocalRegularity.Defs
public import DifferentialGeometry.Analysis.SpecialFunctions.Pow.ZPow

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

structure CurveShorteningRegularityData where
  delta : ℝ
  radius : ℝ
  coefficient : ℕ → ℝ
  delta_pos : 0 < delta
  delta_lt_one : delta < 1
  radius_pos : 0 < radius
  radius_le_one : radius ≤ 1

omit [CompleteSpace E] [T2Space M] in
theorem curveShorteningRegularity_arcTotalCurvature_nonneg (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) {p q : ℝ} (hpq : p ≤ q) :
    0 ≤ c.arcTotalCurvature g p q t :=
  intervalIntegral.integral_nonneg hpq fun x _ =>
    mul_nonneg (c.curvature_nonneg g x t) (c.speed_nonneg g x t)

omit [CompleteSpace E] [T2Space M] in
theorem curveShorteningRegularity_productArcTotalCurvature_nonneg (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda t : ℝ) {p q : ℝ} (hpq : p ≤ q) :
    0 ≤ c.arcTotalCurvature g lambda p q t :=
  intervalIntegral.integral_nonneg hpq fun x _ =>
    mul_nonneg (c.curvature_nonneg g lambda x t) (c.speed_nonneg g lambda x t)

omit [CompleteSpace E] [T2Space M] in
theorem curveShorteningRegularity_arcTotalCurvature_not_le_of_delta_neg (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) {p q : ℝ} (hpq : p ≤ q) {delta : ℝ}
    (hdelta : delta < 0) :
    ¬ (c.arcTotalCurvature g p q t ≤ delta) :=
  not_le.mpr (lt_of_lt_of_le hdelta (curveShorteningRegularity_arcTotalCurvature_nonneg c g t hpq))

def CurveShorteningRegularityData.unit : CurveShorteningRegularityData where
  delta := 1 / 2
  radius := 1
  coefficient := fun _ => 1
  delta_pos := half_pos zero_lt_one
  delta_lt_one := half_lt_self zero_lt_one
  radius_pos := zero_lt_one
  radius_le_one := le_refl 1

end DifferentialGeometry.Geometry.Flow.CurveShortening
