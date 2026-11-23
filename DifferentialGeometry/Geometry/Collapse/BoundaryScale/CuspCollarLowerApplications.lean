module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFirstExit
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspProductLowerApplications
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarBounds
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspProductUpperDistance

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem NearlyCuspidalBoundary.frozen_le_riemannianEDistOf {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (i : Fin B.count) {p p' : CuspHalfSpace} {z₀ a : ℝ}
    (hup : z₀ + a < cuspDepth) (hp : |p.2.val 0 - z₀| ≤ a / 2) (hp' : |p'.2.val 0 - z₀| ≤ a / 2)
    (hd : riemannianEDistOf g ((B.collar i).toFun p) ((B.collar i).toFun p') <
      ENNReal.ofReal (Real.sqrt (1 - δ) * (a / 2))) :
    ENNReal.ofReal (Real.sqrt (1 - δ) * (Real.exp (-a / 2) *
        Real.sqrt ((p'.2.val 0 - p.2.val 0) ^ 2 + Real.exp (-z₀) *
          (riemannianEDistOf (B.collar i).cusp.torusMetric p.1 p'.1).toReal ^ 2))) ≤
      riemannianEDistOf g ((B.collar i).toFun p) ((B.collar i).toFun p') :=
  (B.collar i).frozen_le_riemannianEDistOf hup hp hp' hd

theorem CuspEmbedding.frozen_two_sided {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {p p' : CuspHalfSpace} {z₀ a : ℝ} (hlow : a / 2 < z₀)
    (hup : z₀ + a < cuspDepth) (hp : |p.2.val 0 - z₀| ≤ a / 2) (hp' : |p'.2.val 0 - z₀| ≤ a / 2)
    (hd : riemannianEDistOf g (e.toFun p) (e.toFun p') <
      ENNReal.ofReal (Real.sqrt (1 - δ) * (a / 2))) :
    ENNReal.ofReal (Real.sqrt (1 - δ) * (Real.exp (-a / 2) *
        Real.sqrt ((p'.2.val 0 - p.2.val 0) ^ 2 + Real.exp (-z₀) *
          (riemannianEDistOf e.cusp.torusMetric p.1 p'.1).toReal ^ 2))) ≤
      riemannianEDistOf g (e.toFun p) (e.toFun p') ∧
    riemannianEDistOf g (e.toFun p) (e.toFun p') ≤ ENNReal.ofReal (Real.sqrt
      ((1 + δ) * Real.exp (a / 2) * ((p'.2.val 0 - p.2.val 0) ^ 2 +
        Real.exp (-z₀) * (riemannianEDistOf e.cusp.torusMetric p.1 p'.1).toReal ^ 2))) := by
  have ha : 0 ≤ a := by have := (abs_nonneg _).trans hp; linarith
  have hup' : z₀ + a / 2 < 100 := by
    have : z₀ + a / 2 ≤ z₀ + a := by linarith
    exact lt_of_le_of_lt this hup
  exact ⟨e.frozen_le_riemannianEDistOf hup hp hp' hd,
    e.riemannianEDistOf_le_frozen_product hlow hup' hp hp'⟩

end DifferentialGeometry.Geometry.Collapse
