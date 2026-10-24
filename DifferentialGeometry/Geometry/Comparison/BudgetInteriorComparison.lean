import DifferentialGeometry.Geometry.Comparison.ComparisonRadius
import DifferentialGeometry.Geometry.Comparison.EndpointEnlargement
import DifferentialGeometry.Topology.MetricSpace.BudgetAlmostMinimum
import DifferentialGeometry.Topology.MetricSpace.IsometricBufferSegment
import Mathlib.Tactic.Linarith
import DifferentialGeometry.Geometry.Comparison.RefinedBudgetInteriorComparison

set_option autoImplicit false

open Set Metric Filter Topology

namespace Metric.MinimizingHinge

open DifferentialGeometry.Geometry.Comparison.Toponogov

theorem modelSide_ge_dist_of_complete_budget_buffer
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] {κ : ℝ} (hκ : 0 ≤ κ)
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (hlocal : ∀ z : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω)
    {p q : X} {L : ℝ} (hcomplete : IsComplete (closedBall p L))
    (H : MinimizingHinge p q) (hsum : dist H.center p + dist H.center q < 3 * L / 11) :
    dist p q ≤ H.modelSide κ :=
  modelSide_ge_dist_of_complete_refined_budget_buffer hκ hcurves hlocal hcomplete H
    (by
      have hnonneg : 0 ≤ dist H.center p + dist H.center q := by positivity
      nlinarith [hsum, hnonneg])

end Metric.MinimizingHinge

namespace Metric.MinimizingHinge

open DifferentialGeometry.Geometry.Comparison.Toponogov

theorem comparisonAngle_le_of_complete_budget_buffer
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] {κ : ℝ} (hκ : 0 ≤ κ)
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (hlocal : ∀ z : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω)
    {p q : X} {L : ℝ} (hcomplete : IsComplete (closedBall p L))
    (H : MinimizingHinge p q) (hsum : dist H.center p + dist H.center q < 3 * L / 11)
    (ha : 0 < dist H.center p) (hb : 0 < dist H.center q) :
    comparisonAngleNegCurvature κ (dist H.center p) (dist H.center q) (dist p q) ≤ H.germAngle κ :=
  comparisonAngle_le_of_complete_refined_budget_buffer hκ hcurves hlocal hcomplete H
    (by
      have hnonneg : 0 ≤ dist H.center p + dist H.center q := by positivity
      nlinarith [hsum, hnonneg]) ha hb

end Metric.MinimizingHinge

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem endpointHingeComparison_of_complete_budget_buffer
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] {κ : ℝ} (hκ : 0 ≤ κ)
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (hlocal : ∀ z : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω)
    {p : X} {L : ℝ} (hcomplete : IsComplete (closedBall p L)) :
    endpointHingeComparison κ p (3 * L / 11) := by
  intro x R S γ β hR hS hsum hγend hγrad hβrad hγmin hβmin
  exact endpointHingeComparison_of_complete_refined_budget_buffer hκ hcurves hlocal hcomplete
    x R S γ β hR hS (by nlinarith [hsum, hR.le, hS.le]) hγend hγrad hβrad hγmin hβmin

end DifferentialGeometry.Geometry.Comparison.Toponogov
