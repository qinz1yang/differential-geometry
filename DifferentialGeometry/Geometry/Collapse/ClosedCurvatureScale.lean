module

public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.RiemannianBallVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeComparison
public import DifferentialGeometry.Topology.Manifold.ClosedOriented
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Scaling
public import DifferentialGeometry.Geometry.Curvature.Metric.CurvatureDerivativeNorm
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Metric.Scaling.Volume
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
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
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale

public section

set_option autoImplicit false

noncomputable section

section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Curvature.CurvatureRadius

universe u

theorem closedManifold_curvatureScale_ballVolume_bounds
    (N : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N.Carrier)
    (hneg : ¬ Comparison.SectionalBoundedBelow g 0) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3)
    (p : N.Carrier) :
    curvatureRadius g p ≠ ⊤ ∧ 0 < (curvatureRadius g p).toReal ∧ 0 < Comparison.Volume.firstVolumeScale g p w ∧
      (DifferentialGeometry.Geometry.Measure.ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
        4 * Real.pi * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 ∧
      ((curvatureRadius g p).toReal < Comparison.Volume.firstVolumeScale g p w →
        w < (DifferentialGeometry.Geometry.Measure.ballVolume g p (curvatureRadius g p).toReal).toReal /
          (curvatureRadius g p).toReal ^ 3) ∧
      (Comparison.Volume.firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (DifferentialGeometry.Geometry.Measure.ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
          (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w) ∧
      (Comparison.Volume.firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (curvatureRadius g p).toReal ≤ 2 * Comparison.Volume.firstVolumeScale g p w →
        w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
          (DifferentialGeometry.Geometry.Measure.ballVolume g p (curvatureRadius g p).toReal).toReal /
            (curvatureRadius g p).toReal ^ 3) :=
  curvatureScale_ballVolume_bounds g (by simp) hneg hw hwc p

theorem compactCarrier_curvatureScale_ballVolume_bounds (W : DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.{u})
    [W.model.Boundaryless] [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (hneg : ¬ Comparison.SectionalBoundedBelow g 0) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3)
    (p : W.Carrier) :
    curvatureRadius g p ≠ ⊤ ∧ 0 < (curvatureRadius g p).toReal ∧ 0 < Comparison.Volume.firstVolumeScale g p w ∧
      (DifferentialGeometry.Geometry.Measure.ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
        4 * Real.pi * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 ∧
      ((curvatureRadius g p).toReal < Comparison.Volume.firstVolumeScale g p w →
        w < (DifferentialGeometry.Geometry.Measure.ballVolume g p (curvatureRadius g p).toReal).toReal /
          (curvatureRadius g p).toReal ^ 3) ∧
      (Comparison.Volume.firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (DifferentialGeometry.Geometry.Measure.ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
          (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w) ∧
      (Comparison.Volume.firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (curvatureRadius g p).toReal ≤ 2 * Comparison.Volume.firstVolumeScale g p w →
        w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
          (DifferentialGeometry.Geometry.Measure.ballVolume g p (curvatureRadius g p).toReal).toReal /
            (curvatureRadius g p).toReal ^ 3) :=
  curvatureScale_ballVolume_bounds g (by simp) hneg hw hwc p

end DifferentialGeometry.Geometry.Collapse

end

section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

theorem compactCarrier_exists_bound_curvDerivNorm (W : DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, k ≤ K → ∀ x : W.Carrier,
      CurvatureOperator.Derivatives.curvDerivNorm k g x ≤ B := by
  obtain ⟨B, hB, hbound⟩ := exists_bound_curvatureDerivativeNorm_of_compactSpace g K
  exact ⟨B, hB, fun k hk x => curvatureDerivativeNorm_eq_curvDerivNorm g k x ▸ hbound k hk x⟩

theorem compactCarrier_normalized_curvatureScale (W : DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) :
    ∃ ρ : ℝ, ∃ hρ : 0 < ρ,
      (∀ p : W.Carrier, 1 ≤ curvatureRadius (scaleMetric (ρ ^ 2)⁻¹ (by positivity) g) p) ∧
      (∀ (w : ℝ) (p : W.Carrier),
        volumeCollapsedAtCurvatureScale (scaleMetric (ρ ^ 2)⁻¹ (by positivity) g) w p ↔
          volumeCollapsedAtCurvatureScale g w p) ∧
      (∀ (K : ℕ) (A : ℝ → ℝ) (w₀ : ℝ),
        curvatureDerivativesControlled (scaleMetric (ρ ^ 2)⁻¹ (by positivity) g) K A w₀ ↔
          curvatureDerivativesControlled g K A w₀) ∧
      ∀ (k : ℕ) (x : W.Carrier),
        curvatureDerivativeNorm (scaleMetric (ρ ^ 2)⁻¹ (by positivity) g) k x =
          ρ ^ (k + 2) * curvatureDerivativeNorm g k x := by
  obtain ⟨ρ, hρ, hfloor⟩ := exists_pos_le_curvatureRadius g
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hc : 0 < (ρ ^ 2)⁻¹ := by positivity
  have hsqrt : Real.sqrt (ρ ^ 2)⁻¹ = ρ⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq hρ.le]
  refine ⟨ρ, hρ, fun p => ?_, fun w p => volumeCollapsedAtCurvatureScale_scaleMetric_iff hdim _ hc,
    fun K A w₀ => curvatureDerivativesControlled_scaleMetric_iff hdim _ hc, fun k x => ?_⟩
  · rw [curvatureRadius_scaleMetric, hsqrt]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hρ.le), inv_mul_cancel₀ hρ.ne',
            _root_.ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal ρ⁻¹ * curvatureRadius g p := mul_le_mul' le_rfl (hfloor p)
  · rw [curvatureDerivativeNorm_scaleMetric_div, hsqrt, div_eq_mul_inv, mul_inv, inv_inv, inv_pow,
      inv_inv, pow_add]
    ring

end DifferentialGeometry.Geometry.Collapse

end
