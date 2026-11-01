import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.TerminalBallProtection
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.TerminalScalarBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Metric.MovingBall

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem OrientedThreeStage.ClosedSlab.scalar_le_six_mul_on_ball_of_gradient_bound_on_region
    {P : OrientedThreeStage.{u}} {a T : ℝ} (A : P.ClosedSlab a T)
    (C : ℝ≥0) {q Mb : ℝ} (hMb : 0 < Mb) (hqMb : q ≤ Mb) (U : Set P.Carrier)
    (hgradient : ∀ y ∈ U, ∀ t ∈ Ioo a T, q < A.flow.scalar t y →
      ∀ v : TangentSpace ThreeModel y,
        |scalarDifferential (A.restrictIncoming le_rfl A.lt le_rfl).flow t y v| ≤
          C * A.flow.scalar t y * Real.sqrt (A.flow.scalar t y) *
            Real.sqrt ((A.flow.base.metric t).inner y v v))
    (p : P.Carrier)
    (hUt : ∀ᶠ t in 𝓝[<] T, riemannianBallOf (A.flow.base.metric t) p
      (2 * (localPropagationRadius C / Real.sqrt (2 * Mb))) ⊆ U)
    (hp : A.flow.scalar T p ≤ Mb) :
    ∀ z ∈ riemannianBallOf (A.flow.base.metric T) p
      (localPropagationRadius C / (2 * Real.sqrt (2 * Mb))), A.flow.scalar T z ≤ 6 * Mb := by
  intro z hz
  have hU : ∀ w : P.Carrier, w ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen := by
    intro w
    change w ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion
    rw [A.terminalRegularRegion_eq_univ P]
    trivial
  have hL (w : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) :
      metricScalarAt (A.endpointTerminalLimitMetric P).metric w = A.flow.scalar T w.val :=
    metricScalarAt_restrictOpen _ _ _
  have h := (A.endpointTerminalLimitMetric P).scalar_le_on_small_ball_of_gradient_bound_local C hMb
    hqMb U hgradient ⟨p, hU p⟩ hUt (by rw [hL]; exact hp) ⟨z, hU z⟩ (by
      change riemannianEDistOf _ _ _ ≤ _
      rw [A.riemannianEDistOf_endpointTerminalLimitMetric]
      exact hz.le)
  rwa [hL] at h

theorem OrientedThreeStage.ClosedSlab.eventually_moving_ball_subset_of_terminal_ball
    {P : OrientedThreeStage.{u}} {a T : ℝ} (A : P.ClosedSlab a T) (U : Set P.Carrier)
    (p : P.Carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (hUT : riemannianBallOf (A.flow.base.metric T) p (2 * ρ) ⊆ U) :
    ∀ᶠ t in 𝓝[<] T, riemannianBallOf (A.flow.base.metric t) p ρ ⊆ U := by
  have hleft : (RealTimeInterval.closed a T A.lt.le).carrier ∈ 𝓝[<] T := by
    refine mem_of_superset (Ioo_mem_nhdsLT A.lt) ?_
    intro t ht
    exact ⟨ht.1.le, ht.2.le⟩
  exact DifferentialGeometry.Geometry.Metric.eventually_ball_subset_of_terminal_ball
    (g := A.flow.base.metric) (J := (RealTimeInterval.closed a T A.lt.le).carrier)
    ⟨A.lt.le, le_rfl⟩ hleft A.equation.smoothMetric.metricTensor_cont p U hρ (by linarith)
    ((isClosed_le (Geometry.Riemannian.continuous_riemannianEDist (A.flow.base.metric T) p)
      continuous_const).isCompact) hUT

theorem OrientedThreeStage.ClosedSlab.scalar_le_six_mul_on_ball_of_gradient_bound_static
    {P : OrientedThreeStage.{u}} {a T : ℝ} (A : P.ClosedSlab a T)
    (C : ℝ≥0) {q Mb : ℝ} (hMb : 0 < Mb) (hqMb : q ≤ Mb) (U : Set P.Carrier)
    (hgradient : ∀ y ∈ U, ∀ t ∈ Ioo a T, q < A.flow.scalar t y →
      ∀ v : TangentSpace ThreeModel y,
        |scalarDifferential (A.restrictIncoming le_rfl A.lt le_rfl).flow t y v| ≤
          C * A.flow.scalar t y * Real.sqrt (A.flow.scalar t y) *
            Real.sqrt ((A.flow.base.metric t).inner y v v))
    (p : P.Carrier)
    (hUT : riemannianBallOf (A.flow.base.metric T) p
      (2 * (2 * (localPropagationRadius C / Real.sqrt (2 * Mb)))) ⊆ U)
    (hp : A.flow.scalar T p ≤ Mb) :
    ∀ z ∈ riemannianBallOf (A.flow.base.metric T) p
      (localPropagationRadius C / (2 * Real.sqrt (2 * Mb))), A.flow.scalar T z ≤ 6 * Mb :=
  A.scalar_le_six_mul_on_ball_of_gradient_bound_on_region C hMb hqMb U hgradient p
    (A.eventually_moving_ball_subset_of_terminal_ball U p
      (by have := localPropagationRadius_pos C.coe_nonneg; positivity) hUT) hp

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

end DifferentialGeometry.RicciFlow.Surgery.Topology
