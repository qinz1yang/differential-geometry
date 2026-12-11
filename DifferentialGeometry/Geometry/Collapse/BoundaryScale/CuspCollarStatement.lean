module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.BoundaryRowBindings
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspHeightHessian

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem second_fundamental_form {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} (hK : 1 ≤ K) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 100) (B : NearlyCuspidalBoundary W g K δ) (i : Fin B.count) :
    ∀ y ∈ B.component i, ∀ v u : TangentSpace W.model y,
      mvfderiv W.model (fun y => (Function.invFunOn (B.collar i).toFun cuspDomain y).2.val 0) y v = 0 →
      g.inner y v v / 4 *
          |mvfderiv W.model (fun y => (Function.invFunOn (B.collar i).toFun cuspDomain y).2.val 0)
            y u| ≤
        -((CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
          (fun y => (Function.invFunOn (B.collar i).toFun cuspDomain y).2.val 0) y v v) *
          Real.sqrt (g.inner y u u) :=
  (B.collar i).inner_div_four_mul_abs_le_neg_hessian_height hK hδ0 hδ

theorem row :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
      (K : ℕ) (δ : ℝ), 2 ≤ K → 0 ≤ δ → δ ≤ δStar → ∀ B : NearlyCuspidalBoundary W g K δ,
      (∀ (i : Fin B.count), ∀ y ∈ B.component i, ∀ v u : TangentSpace W.model y,
        mvfderiv W.model (fun y => (Function.invFunOn (B.collar i).toFun cuspDomain y).2.val 0) y v = 0 →
        g.inner y v v / 4 *
            |mvfderiv W.model (fun y => (Function.invFunOn (B.collar i).toFun cuspDomain y).2.val 0)
              y u| ≤
          -((CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
            (fun y => (Function.invFunOn (B.collar i).toFun cuspDomain y).2.val 0) y v v) *
            Real.sqrt (g.inner y u u)) ∧
      (∀ (i : Fin B.count), ∀ q ∈ cuspDomain, q.2.val 0 ≤ 98 →
        ∀ u w : TangentSpace W.model ((B.collar i).toFun q),
          -(1 / 2) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2) ≤
              metricRm04StandardAt g ((B.collar i).toFun q) u w w u ∧
            metricRm04StandardAt g ((B.collar i).toFun q) u w w u ≤
              -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2)) ∧
      (∀ (i : Fin B.count), ∀ q ∈ cuspDomain,
        (∀ u : TangentSpace W.model ((B.collar i).toFun q),
          |(show ℝ from mfderiv W.model 𝓘(ℝ, ℝ)
            (fun y => (Function.invFunOn (B.collar i).toFun cuspDomain y).2.val 0)
            ((B.collar i).toFun q) u)| ≤ 1.01 * Real.sqrt (g.inner _ u u)) ∧
        ∃ u : TangentSpace W.model ((B.collar i).toFun q),
          (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ)
            (fun y => (Function.invFunOn (B.collar i).toFun cuspDomain y).2.val 0)
            ((B.collar i).toFun q) u) = 1 ∧ Real.sqrt (g.inner _ u u) ≤ 1.01) ∧
      (∀ (i : Fin B.count) (p : CuspHalfSpace), p.2.val 0 ≤ 96 →
        (∀ r : ℝ, r ≤ 1 → riemannianBallOf g ((B.collar i).toFun p) r ⊆
            (B.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 98}) ∧
        (∀ r : ℝ, r ≤ 1 →
          DifferentialGeometry.Geometry.Measure.ballVolume g ((B.collar i).toFun p) r ≤ ENNReal.ofReal (1000 * δ ^ 2 * r)) ∧
        1 ≤ CurvatureRadius.curvatureRadius g ((B.collar i).toFun p) ∧
          CurvatureRadius.curvatureRadius g ((B.collar i).toFun p) < 3) ∧
      (∀ p, distanceToBoundary W g p ≤ ENNReal.ofReal 10 →
        ∃ i, ∃ x : Topology.Torus, ∃ z₁ : ℝ, 0 ≤ z₁ ∧ z₁ < 11 ∧
          (B.collar i).toFun (x, halfSpaceOneLift z₁) = p) ∧
      (ConnectedSpace W.Carrier → ∀ p, distanceToBoundary W g p < ⊤ ∧
        CurvatureRadius.curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3) ∧
      (∀ (i : Fin B.count) (x y : Topology.Torus),
        riemannianEDistOf (B.collar i).cusp.torusMetric x y ≤ ENNReal.ofReal (2 * δ)) ∧
      ∀ i : Fin B.count, (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure torusModel Topology.Torus
        (B.collar i).cusp.torusMetric univ).toReal ≤ 4 * Real.pi * δ ^ 2 := by
  obtain ⟨δS, hδS, h⟩ := collar_pinching_and_volume_bounds.{u}
  refine ⟨min δS (1 / 100), lt_min hδS (by norm_num), ?_⟩
  intro W g K δ hK hδ0 hδ B
  have hδS' : δ ≤ δS := hδ.trans (min_le_left _ _)
  have hδc : δ ≤ 1 / 100 := hδ.trans (min_le_right _ _)
  refine And.intro ?_ (h W g K δ hK hδ0 hδS' B)
  intro i
  exact @second_fundamental_form.{u} W g K δ
    (Nat.le_trans (Nat.le_succ 1) hK) hδ0 hδc B i

end DifferentialGeometry.Geometry.Collapse
