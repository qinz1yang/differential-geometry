module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspProductUpperDistance
public import DifferentialGeometry.Geometry.Metric.Approximation.ProductComparisonSplitting

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u v

theorem NearlyCuspidalBoundary.riemannianEDistOf_le_frozen_product {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (i : Fin B.count) {p p' : CuspHalfSpace} {z₀ a : ℝ}
    (hlow : a < z₀) (hup : z₀ + a < 100) (hp : |p.2.val 0 - z₀| ≤ a)
    (hp' : |p'.2.val 0 - z₀| ≤ a) :
    riemannianEDistOf g ((B.collar i).toFun p) ((B.collar i).toFun p') ≤
      ENNReal.ofReal (Real.sqrt ((1 + δ) * Real.exp a * ((p'.2.val 0 - p.2.val 0) ^ 2 +
        Real.exp (-z₀) * (riemannianEDistOf (B.collar i).cusp.torusMetric p.1 p'.1).toReal ^ 2))) :=
  (B.collar i).riemannianEDistOf_le_frozen_product hlow hup hp hp'

theorem hasEuclideanSplitting_one_withLp_prod {Y : Type u} [MetricSpace Y] (y₀ : Y) {β : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, u} (WithLp.toLp 2 ((0 : ℝ), y₀)) 1 β := by
  refine hasEuclideanSplitting_one_of_bilipschitz_product hβ hβ1 le_rfl zero_lt_one
    (by simpa using (by positivity : (0 : ℝ) < β / 4)) id rfl
    (fun x x' _ _ => by simp) (fun y hy => ⟨y, ?_, by simpa using hβ⟩)
  have h4 : 0 ≤ β / 4 := by positivity
  linarith

end DifferentialGeometry.Geometry.Collapse
