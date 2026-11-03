module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Topology.Manifold.Background
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Analysis.Calculus.CanonicalScale
public import DifferentialGeometry.Geometry.Metric.ThresholdLocalization
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.LeastEigenvalue
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

theorem scalar_le_of_threshold_points {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (p : M) {ρ q K : ℝ} (hρ : 0 < ρ)
    (hp : metricScalarAt g p ≤ q)
    (hE : ∀ y ∈ riemannianBallOf g p ρ, metricScalarAt g y = q →
      ∀ z ∈ riemannianBallOf g y (2 * ρ), metricScalarAt g z ≤ K * q) :
    ∀ z ∈ riemannianBallOf g p ρ, metricScalarAt g z ≤ max q (K * q) := by
  have hmain : ∀ z : M, riemannianEDistOf g p z < ENNReal.ofReal ρ →
      metricScalarAt g z ≤ max q (K * q) := by
    refine DifferentialGeometry.Geometry.Metric.le_max_of_level_set_local_bound
      (X := M) (d := fun x y => riemannianEDistOf g x y)
      (fun x => riemannianEDistOf_self g x)
      (fun x y => riemannianEDistOf_comm g x y)
      (fun x y z => riemannianEDistOf_triangle g x y z)
      (p := p) (ρ := ρ) (q := q) (K := K) hρ ?_ ?_ hp ?_
    · exact isPathConnected_riemannianBallOf g p hρ
    · exact (metricScalar_smooth g).continuous.continuousOn
    · intro y hy hyq z hz
      exact hE y hy hyq z hz
  intro z hz
  exact hmain z hz

theorem canonicalScale_of_small_radius {ρ : ℝ → ℝ} (hanti : AntitoneOn ρ (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < ρ t) {K₁ T t r : ℝ} (hK₁ : 0 < K₁) (hT : 0 < T)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hr : 0 < r)
    (hrt : r ≤ (Real.sqrt (K₁ / T) * ρ T) * Real.sqrt t) :
    (ρ t ^ 2)⁻¹ ≤ K₁ * (r ^ 2)⁻¹ := by
  have hrt' : r ≤ (K₁ / T) ^ (1 / 2 : ℝ) * ρ T * t ^ (1 / 2 : ℝ) := by
    simpa only [Real.sqrt_eq_rpow, mul_assoc] using hrt
  have hgen := DifferentialGeometry.Analysis.inv_rpow_le_mul_inv_rpow_of_antitone
    (ρ := ρ) hanti hpos (p := 2) (K := K₁) (T := T) (t := t) (r := r)
    (by norm_num) hK₁ hT ht0 htT hr hrt'
  have hρt : 0 < ρ t := hpos t ht0
  have hρpow : Real.rpow (ρ t) (-2) = (ρ t ^ 2)⁻¹ := by
    simpa only [Real.rpow_eq_pow, Real.rpow_two] using
      (Real.rpow_neg (x := ρ t) (y := 2) hρt.le)
  have hrpow : Real.rpow r (-2) = (r ^ 2)⁻¹ := by
    simpa only [Real.rpow_eq_pow, Real.rpow_two] using
      (Real.rpow_neg (x := r) (y := 2) hr.le)
  rw [hρpow, hrpow] at hgen
  exact hgen

end DifferentialGeometry.RicciFlow.LongTime
