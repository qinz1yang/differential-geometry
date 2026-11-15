module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueLocalKernel
public import DifferentialGeometry.Geometry.Comparison.MicroGlueVolumeTest

@[expose] public section

open DifferentialGeometry.Geometry.Comparison

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem scalar_bound_at_distance_of_local_volume_test_for_profile {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hP4 : hasExplicitConeToleranceBound Hp) (κ : ℝ) (hκ : 0 < κ) (Ctime Cgrad : ℝ≥0) {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) :
    ∀ A : ℝ, 0 < A → ∀ Cq : ℝ,
      ∃ Q Λ : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ (H : RetainedCoreHistory.{u})
        (_ : H.time (Fin.last H.eventCount) = H.horizon) {t : ℝ}
        (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) t)
        (_ : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount))
        (y : (H.stage (Fin.last H.eventCount)).Carrier) (q ρ : ℝ),
        0 < q → q ≤ Cq * S.flow.scalar t y → Λ ≤ S.flow.scalar t y →
        H.time (Fin.last H.eventCount) ≤ t - Λ / S.flow.scalar t y →
        (∀ x, q < S.flow.scalar t x →
          ∃ W : Geometry.Neck.SpatialCanonicalWitness (S.flow.base.metric t) Hp.epsilon Hp.C1 Hp.C2 x,
            W.capTubeHasNeckChart Hp.epsilon) →
        H.EventSlabsDerivative Ctime q (Fin.last H.eventCount) →
        (S.restrictIncoming le_rfl S.lt le_rfl).DerivativeBoundBefore Ctime q t →
        (S.restrictIncoming le_rfl S.lt le_rfl).GradientBoundBefore Cgrad q t →
        H.EventSlabsPinched phi →
        Perelman.PhiAlmostNonnegative (S.restrictIncoming le_rfl S.lt le_rfl).flow
          (Ico (H.time (Fin.last H.eventCount)) t) phi →
        (∀ z : (H.stage (Fin.last H.eventCount)).Carrier,
          riemannianEDistOf (S.flow.base.metric t) y z < ENNReal.ofReal ρ →
          ∀ b : ℝ, 0 < b → b ≤ ρ →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure ThreeModel (H.stage (Fin.last H.eventCount)).Carrier
                (S.flow.base.metric t) (riemannianBallOf (S.flow.base.metric t) z b)) →
        Λ ≤ ρ * Real.sqrt (S.flow.scalar t y) →
        ∀ z ∈ riemannianBallOf (S.flow.base.metric t) y (A / Real.sqrt (S.flow.scalar t y)),
          S.flow.scalar t z ≤ Q * S.flow.scalar t y :=
  scalar_bound_at_distance_of_local_volume_test.{u} κ Hp.C1 Hp.C2 hκ Ctime Cgrad hphi Hp.epsilon hP4

theorem scalar_bound_of_local_volume_test (w : ℝ) (hw : 0 < w) (C1 C2 : ℝ)
    (Ctime Cgrad : ℝ≥0) {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) :
    ∀ ε : ℝ, ε ≤ Surgery.Topology.coneAccuracy → ∀ A : ℝ, 0 < A → ∀ Cq : ℝ,
      ∃ Q Λ : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ (H : RetainedCoreHistory.{u})
        (_ : H.time (Fin.last H.eventCount) = H.horizon) {t : ℝ}
        (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) t)
        (_ : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount))
        (p y : (H.stage (Fin.last H.eventCount)).Carrier) (r q : ℝ), 0 < r →
        (∀ x ∈ riemannianBallOf (S.flow.base.metric t) p r,
          SectionalBoundedBelowAt (S.flow.base.metric t) x (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤
          riemannianVolumeMeasure ThreeModel (H.stage (Fin.last H.eventCount)).Carrier
            (S.flow.base.metric t) (riemannianBallOf (S.flow.base.metric t) p r) →
        y ∈ riemannianBallOf (S.flow.base.metric t) p (r / 8) →
        0 < q → q ≤ Cq * S.flow.scalar t y → Λ ≤ S.flow.scalar t y →
        H.time (Fin.last H.eventCount) ≤ t - Λ / S.flow.scalar t y →
        (∀ x, q < S.flow.scalar t x →
          ∃ W : Geometry.Neck.SpatialCanonicalWitness (S.flow.base.metric t) ε C1 C2 x,
            W.capTubeHasNeckChart ε) →
        H.EventSlabsDerivative Ctime q (Fin.last H.eventCount) →
        (S.restrictIncoming le_rfl S.lt le_rfl).DerivativeBoundBefore Ctime q t →
        (S.restrictIncoming le_rfl S.lt le_rfl).GradientBoundBefore Cgrad q t →
        H.EventSlabsPinched phi →
        Perelman.PhiAlmostNonnegative (S.restrictIncoming le_rfl S.lt le_rfl).flow
          (Ico (H.time (Fin.last H.eventCount)) t) phi →
        Λ ≤ r / 8 * Real.sqrt (S.flow.scalar t y) →
        ∀ z ∈ riemannianBallOf (S.flow.base.metric t) y (A / Real.sqrt (S.flow.scalar t y)),
          S.flow.scalar t z ≤ Q * S.flow.scalar t y := by
  obtain ⟨κ, hκ, hvolκ⟩ := exists_local_ball_volume_lower_bound_of_volume_test.{u} w hw
  intro ε hε A hA Cq
  obtain ⟨Q, Λ, hQ, hΛ, hker⟩ :=
    scalar_bound_at_distance_of_local_volume_test.{u} κ C1 C2 hκ Ctime Cgrad hphi ε hε A hA Cq
  refine ⟨Q, Λ, hQ, hΛ, ?_⟩
  intro H hend t S hS p y r q hr hsec hvol hy hq hqy hΛy hwin hW hderiv hfinal hgrad hpinch
    hpinchF hρ
  exact hker H hend S hS y q (r / 8) hq hqy hΛy hwin hW hderiv hfinal hgrad hpinch hpinchF
    (hvolκ (H.stage (Fin.last H.eventCount)).Carrier (S.flow.base.metric t) p r hr hsec hvol y hy)
    hρ

end DifferentialGeometry.RicciFlow.LongTime
