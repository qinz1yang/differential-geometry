module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.AnalyticData
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.NegativePlane
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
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

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

section Carrier

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem boundary_standing_normalized_data {K : ℕ} {A : ℝ → ℝ} {n δ w' ρ : ℝ}
    (hn : 3 ≤ n) (hδ : 0 ≤ δ) (hδn : δ * (16 * n ^ 4) ≤ 1)
    (hcoll : boundaryVolumeCollapsed W g δ)
    (hderiv : curvatureDerivativesControlled g K A δ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w)
    (hnear : ∀ p, distanceToBoundary W g p ≤ ENNReal.ofReal 10 →
      1 ≤ CurvatureRadius.curvatureRadius g p ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
        DifferentialGeometry.Geometry.Measure.ballVolume g p a ≤ ENNReal.ofReal (1000 * δ ^ 2 * a))
    (hwn : n⁻¹ ≤ w') (hwc : w' < euclideanThreeUnitBallVolume)
    (p : W.Carrier) (hρ : 0 < ρ) (hρu : ρ ≤ 2 * Comparison.Volume.firstVolumeScale g p w') :
    ENNReal.ofReal (2 * n * Comparison.Volume.firstVolumeScale g p n⁻¹) < CurvatureRadius.curvatureRadius g p ∧
      (∀ y ∈ riemannianBallOf (normalizedCenterMetric g ρ hρ) p (n / 4),
        Comparison.SectionalBoundedBelowAt (normalizedCenterMetric g ρ hρ) y (-((n / 4) ^ 2)⁻¹)) ∧
      ∀ R, 0 < R → 2 * R + 2 < n → ∀ k ≤ K,
        ∀ y ∈ riemannianBallOf (normalizedCenterMetric g ρ hρ) p R,
          curvatureDerivativeNorm (normalizedCenterMetric g ρ hρ) k y ≤
            (2 : ℝ) ^ (K + 2) * boundaryDerivativeConstant A K (2 * R + 2) w' := by
  have hstand := ofReal_two_mul_firstVolumeScale_lt_curvatureRadius_of_boundary_data W g hn hδ
    hδn hcoll hnear p
  have hδn' : δ * n ^ 4 ≤ 1 := by linarith only [hδn]
  exact ⟨hstand,
    normalizedCenterMetric_sectional_of_standing g p (by linarith only [hn]) hstand hwn hρ hρu,
    normalizedCenterMetric_derivative_bounds_of_standing g p hderiv hA
      (by linarith only [hn]) hδn'
      hstand hwn hwc hρ hρu⟩

theorem scaled_ball_subset_interior_of_negative_plane {p q : W.Carrier} {D n u ρ B : ℝ}
    (hDp : distanceToBoundary W g p = ENNReal.ofReal D) (hD : 10 < D)
    (hq : riemannianEDistOf g p q ≤ ENNReal.ofReal (D + 101 / 100))
    (v w : TangentSpace W.model q)
    (hgram : 0 < g.inner q v v * g.inner q w w - g.inner q v w ^ 2)
    (hneg : metricRm04StandardAt g q v w w v ≤
      -(1 / 8) * (g.inner q v v * g.inner q w w - g.inner q v w ^ 2))
    (hstand : ENNReal.ofReal (2 * n * u) < CurvatureRadius.curvatureRadius g p)
    (hρ : 0 < ρ) (hρu : ρ ≤ 2 * u) (hB : B ≤ n / 2) :
    riemannianBallOf g p (B * ρ) ⊆ W.model.interior W.Carrier := by
  have hR := curvatureRadius_le_add_three_of_negative_plane g (by linarith) hq v w hgram hneg
  apply riemannianBallOf_scaled_subset_interior W g (by
    rw [hDp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hD) _ hstand hρ hρu hB
  rw [hDp, ← ENNReal.ofReal_add (by linarith) (by norm_num)]
  exact hR

end Carrier

end DifferentialGeometry.Geometry.Collapse
