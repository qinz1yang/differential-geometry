module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Covering
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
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
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature.CurvatureRadius
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

theorem compactCarrier_curvatureScale_floor (W : DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : W.Carrier,
      0 < curvatureRadius g p ∧ ENNReal.ofReal ρ ≤ curvatureRadius g p ∧
        ∀ q ∈ riemannianBallOf g p (ρ / 2),
          Comparison.SectionalBoundedBelowAt g q (-((ρ / 2) ^ 2)⁻¹) := by
  obtain ⟨ρ, hρ, hfloor⟩ := exists_pos_le_curvatureRadius g
  refine ⟨ρ, hρ, fun p => ⟨curvatureRadius_pos g p, hfloor p, ?_⟩⟩
  have hlt : ENNReal.ofReal (ρ / 2) < curvatureRadius g p :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr (half_lt_self hρ)) (hfloor p)
  exact fun q hq => sectionalBoundedBelowAt_of_lt_curvatureRadius g hlt hq

theorem compactCarrier_scaleMetric_curvatureScale_floor (W : DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (c : ℝ) (hc : 0 < c) (p : W.Carrier),
      ENNReal.ofReal (Real.sqrt c * ρ) ≤ curvatureRadius (scaleMetric c hc g) p := by
  obtain ⟨ρ, hρ, hfloor⟩ := exists_pos_le_curvatureRadius g
  refine ⟨ρ, hρ, fun c hc p => ?_⟩
  rw [curvatureRadius_scaleMetric g c hc p, ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  exact mul_le_mul' le_rfl (hfloor p)

theorem compactCarrier_curvatureScale_finite_lipschitz (W : DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.{u})
    [ConnectedSpace W.Carrier] (g : SmoothRiemannianMetric W.model W.Carrier)
    (hneg : ¬ Comparison.SectionalBoundedBelow g 0) :
    (∀ p : W.Carrier, curvatureRadius g p ≠ ⊤) ∧
      (∃ ρ : ℝ, 0 < ρ ∧ ∀ p : W.Carrier, ρ ≤ (curvatureRadius g p).toReal) ∧
      (∀ p q : W.Carrier,
        |(curvatureRadius g p).toReal - (curvatureRadius g q).toReal| ≤
          (riemannianEDistOf (I := W.model) g p q).toReal) ∧
      ∀ p : W.Carrier, ∀ q ∈ riemannianBallOf g p (curvatureRadius g p).toReal,
        Comparison.SectionalBoundedBelowAt g q (-(((curvatureRadius g p).toReal) ^ 2)⁻¹) := by
  have hfin : ∀ p : W.Carrier, curvatureRadius g p ≠ ⊤ :=
    fun p htop => hneg ((curvatureRadius_eq_top_iff p).mp htop)
  obtain ⟨ρ, hρ, hfloor⟩ := exists_pos_le_curvatureRadius g
  refine ⟨hfin, ⟨ρ, hρ, fun p => ?_⟩,
    fun p q => by simpa only [one_mul] using abs_curvatureScale_sub_le g hfin zero_le_one p q,
    fun p => sectionalBoundedBelowAt_of_curvatureRadius_ne_top g (hfin p)⟩
  have h := ENNReal.toReal_mono (hfin p) (hfloor p)
  rwa [ENNReal.toReal_ofReal hρ.le] at h

end DifferentialGeometry.Geometry.Collapse
