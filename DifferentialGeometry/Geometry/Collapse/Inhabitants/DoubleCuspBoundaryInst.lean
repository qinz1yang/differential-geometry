module

public import DifferentialGeometry.Geometry.Collapse.Inhabitants.SmallBoundaryGeometry
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem exists_standardCuspTorus_diameter :
    ∃ D : ℝ, 0 < D ∧ ∀ x y : Topology.Torus,
      riemannianEDistOf standardCuspTorusMetric x y ≤ ENNReal.ofReal D := by
  obtain ⟨D, hD, hd⟩ := exists_uniform_riemannianEDistOf_bound_of_compact_preconnected
    standardCuspTorusMetric (ContinuousMap.id Topology.Torus) (1, 1)
  refine ⟨D + D + 1, by linarith, fun x y => ?_⟩
  have hy : riemannianEDistOf standardCuspTorusMetric (1, 1) y ≤ ENNReal.ofReal D := by
    rw [riemannianEDistOf_comm]
    exact hd y
  refine (riemannianEDistOf_triangle standardCuspTorusMetric x (1, 1) y).trans
    ((add_le_add (hd x) hy).trans ?_)
  rw [← ENNReal.ofReal_add hD hD]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem exists_doubleCuspScale {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a * D ≤ δ := by
  refine ⟨min 1 (δ / D), lt_min one_pos (div_pos hδ hD), min_le_left _ _, ?_⟩
  calc min 1 (δ / D) * D ≤ δ / D * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
    _ = δ := div_mul_cancel₀ δ hD.ne'

theorem exists_doubleCuspNearlyCuspidalBoundary (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, ∃ ha : 0 < a, a ≤ 1 ∧
      ∃ B : NearlyCuspidalBoundary annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) K δ,
        ∃ hc : B.count = 2, (∀ i, B.component i = Collapse.cuspTruncationBoundaryComponent.{u} (Fin.cast hc i)) ∧
        (∀ i, (B.collar i).cusp = doubleCuspReference a ha) ∧
        ∀ i (k : ℕ) (p : CuspHalfSpace), p ∈ cuspDomain →
          iteratedMetricCovariantDerivative (B.collar i).cusp.metric 2
            (cuspMetricError (W := annulusCircleCarrier.{u}) (doubleCuspMetric.{u} a ha)
              (B.collar i).cusp (B.collar i).toFun) k p = 0 := by
  obtain ⟨D, hD, hdiam⟩ := exists_standardCuspTorus_diameter
  obtain ⟨a, ha, ha1, haD⟩ := exists_doubleCuspScale hD hδ
  refine ⟨a, ha, ha1, doubleCuspNearlyCuspidalBoundaryAt.{u} a ha D hD.le hdiam K δ haD, rfl,
    fun _ => rfl, fun _ => rfl, fun i k p hp => ?_⟩
  exact doubleCuspMetricError_iterated_zero.{u} a ha i k hp

end DifferentialGeometry.Geometry.Collapse
