module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.StandingSequence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormScaling
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CurvatureScaleGeometry
public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovBoundaryBuffer
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingAttainment
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolumeApplications
public import DifferentialGeometry.Topology.MetricSpace.LipschitzEnvelope

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

omit [CompleteSpace E] in
theorem normalizedCenterMetric_sectional_of_standing (g : SmoothRiemannianMetric I M) (p : M)
    {n w' ρ : ℝ} (hn : 0 < n)
    (hstand : ENNReal.ofReal (2 * n * Comparison.Volume.firstVolumeScale g p n⁻¹) < CurvatureRadius.curvatureRadius g p)
    (hwn : n⁻¹ ≤ w') (hρ : 0 < ρ) (hρu : ρ ≤ 2 * Comparison.Volume.firstVolumeScale g p w') :
    ∀ y ∈ riemannianBallOf (normalizedCenterMetric g ρ hρ) p (n / 4),
      Comparison.SectionalBoundedBelowAt (normalizedCenterMetric g ρ hρ) y (-((n / 4) ^ 2)⁻¹) := by
  have hu : 0 < Comparison.Volume.firstVolumeScale g p w' := by linarith
  exact normalizedCenterMetric_sectional_buffer g p hn hu hρ hρu
    (DifferentialGeometry.Geometry.Metric.ofReal_mul_firstVolumeScale_le_of_curvatureRadius_bound g p hn hstand hwn).le

theorem normalizedCenterMetric_derivative_bounds_of_standing
    (g : SmoothRiemannianMetric I M) (p : M) {K : ℕ} {A : ℝ → ℝ} {δ n w' ρ : ℝ}
    (hderiv : curvatureDerivativesControlled g K A δ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w)
    (hn : 1 < n) (hδn : δ * n ^ 4 ≤ 1)
    (hstand : ENNReal.ofReal (2 * n * Comparison.Volume.firstVolumeScale g p n⁻¹) < CurvatureRadius.curvatureRadius g p)
    (hwn : n⁻¹ ≤ w') (hwc : w' < euclideanThreeUnitBallVolume)
    (hρ : 0 < ρ) (hρu : ρ ≤ 2 * Comparison.Volume.firstVolumeScale g p w') :
    ∀ R, 0 < R → 2 * R + 2 < n → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (normalizedCenterMetric g ρ hρ) p R,
        curvatureDerivativeNorm (normalizedCenterMetric g ρ hρ) k y ≤
          (2 : ℝ) ^ (K + 2) * boundaryDerivativeConstant A K (2 * R + 2) w' := by
  have hu : 0 < Comparison.Volume.firstVolumeScale g p w' := by linarith
  have hnpos : 0 < n := zero_lt_one.trans hn
  have hw' : 0 < w' := (inv_pos.mpr hnpos).trans_le hwn
  have hAnn : ∀ C, 0 < C → 0 ≤ boundaryDerivativeConstant A K C w' := by
    intro C _
    have hD1 : 1 ≤ max 1 C := le_max_left _ _
    have hD3 : 0 < (max 1 C) ^ 3 := by positivity
    have harg : 0 < ((max 1 C) ^ 3)⁻¹ * w' := by positivity
    have hargc : ((max 1 C) ^ 3)⁻¹ * w' < euclideanThreeUnitBallVolume :=
      (mul_le_of_le_one_left hw'.le (inv_le_one_of_one_le₀ (one_le_pow₀ hD1))).trans_lt hwc
    have hterm : 0 ≤ A (((max 1 C) ^ 3)⁻¹ * w') * ((max 1 C) ^ (0 + 2))⁻¹ :=
      mul_nonneg (hA _ harg hargc).le (by positivity)
    exact hterm.trans (Finset.le_sup'
      (fun j => A (((max 1 C) ^ 3)⁻¹ * w') * ((max 1 C) ^ (j + 2))⁻¹)
      (Finset.mem_range.mpr (Nat.succ_pos K)))
  exact normalizedCenterMetric_derivative_bounds g p K
    (fun C => boundaryDerivativeConstant A K C w') hu hρ hρu hAnn
    (fun C _ hCn => curvatureDerivativeNorm_le_on_firstVolumeScale_ball g hderiv hn hδn
      hstand hCn hwn hwc)

end General

section Carrier

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem volume_lower_at_modified_scale_of_standing (p : W.Carrier) {n w' ρ : ℝ}
    (hn : 1 ≤ n)
    (hstand : ENNReal.ofReal (2 * n * Comparison.Volume.firstVolumeScale g p n⁻¹) < CurvatureRadius.curvatureRadius g p)
    (hwn : n⁻¹ ≤ w') (hρ : 0 < ρ) (hρu : ρ ≤ 2 * Comparison.Volume.firstVolumeScale g p w')
    (hdepth : ENNReal.ofReal (Comparison.Volume.firstVolumeScale g p w') < distanceToBoundary W g p) :
    0 < w' / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
      w' / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g p ρ).toReal / ρ ^ 3 := by
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  have hw' : 0 < w' := (inv_pos.mpr hnpos).trans_le hwn
  have hu : 0 < Comparison.Volume.firstVolumeScale g p w' := by linarith
  have hscale : ENNReal.ofReal (Comparison.Volume.firstVolumeScale g p w') < CurvatureRadius.curvatureRadius g p := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans_lt
      (DifferentialGeometry.Geometry.Metric.ofReal_mul_firstVolumeScale_le_of_curvatureRadius_bound g p hnpos hstand hwn)
    nlinarith
  exact Comparison.Volume.BishopGromovBoundaryBuffer.volume_lower_at_modified_scale_of_distanceToBoundary W g p hw' hu hρ hρu hdepth
    (Comparison.Volume.ballVolume_firstVolumeScale_eq_of_pos g p hw' hu)
    (fun q hq => CurvatureRadius.sectionalBoundedBelowAt_of_lt_curvatureRadius g hscale hq)

theorem volume_lower_at_modified_scale_of_standing_of_ten_lt (p : W.Carrier) {n w' ρ : ℝ}
    (hn : 1 ≤ n)
    (hstand : ENNReal.ofReal (2 * n * Comparison.Volume.firstVolumeScale g p n⁻¹) < CurvatureRadius.curvatureRadius g p)
    (hwn : n⁻¹ ≤ w') (hρ : 0 < ρ) (hρu : ρ ≤ 2 * Comparison.Volume.firstVolumeScale g p w')
    (hd : ENNReal.ofReal 10 < distanceToBoundary W g p)
    (hR : CurvatureRadius.curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3) :
    0 < w' / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
      w' / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g p ρ).toReal / ρ ^ 3 := by
  refine volume_lower_at_modified_scale_of_standing W g p hn hstand hwn hρ hρu ?_
  by_cases htop : distanceToBoundary W g p = ⊤
  · rw [htop]
    exact ENNReal.ofReal_lt_top
  set D := (distanceToBoundary W g p).toReal with hDdef
  have hDeq : distanceToBoundary W g p = ENNReal.ofReal D := (ENNReal.ofReal_toReal htop).symm
  rw [hDeq] at hd hR ⊢
  have hD : 10 < D := (ENNReal.ofReal_lt_ofReal_iff'.mp hd).1
  rw [← ENNReal.ofReal_add (by linarith) (by norm_num)] at hR
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  have h2 : 2 * n * Comparison.Volume.firstVolumeScale g p n⁻¹ < D + 3 :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp (hstand.trans_le hR)
  have hle := Comparison.Volume.firstVolumeScale_anti_of_le g p (inv_pos.mpr hnpos) hwn
  apply (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
  have h0 := Comparison.Volume.firstVolumeScale_nonneg g p w'
  nlinarith

end Carrier

end DifferentialGeometry.Geometry.Collapse
