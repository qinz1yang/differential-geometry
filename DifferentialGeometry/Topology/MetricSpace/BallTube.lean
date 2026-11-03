module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem exists_eball_subset_of_closedEBall_subset {X : Type*} [PseudoEMetricSpace X]
    [CompactSpace X] (p : X) {r : ℝ} (hr : 0 < r) {U : Set X} (hU : IsOpen U)
    (hsub : Metric.closedEBall p (ENNReal.ofReal r) ⊆ U) :
    ∃ r' : ℝ, r < r' ∧ Metric.eball p (ENNReal.ofReal r') ⊆ U := by
  by_cases hne : (Uᶜ).Nonempty
  · have hcont : Continuous fun y : X => edist p y := by
      exact continuous_edist.comp (continuous_const.prodMk continuous_id)
    obtain ⟨x, hxC, hmin⟩ :=
      hU.isClosed_compl.isCompact.exists_isMinOn hne hcont.continuousOn
    have hx : ENNReal.ofReal r < edist p x := by
      by_contra hle
      refine hxC (hsub ?_)
      rw [Metric.mem_closedEBall, edist_comm]
      exact not_lt.mp hle
    obtain ⟨r', hr'0, hr'1, hr'2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx
    refine ⟨r', (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hr'1, ?_⟩
    intro y hy
    by_contra hyU
    have hminy : edist p x ≤ edist p y := hmin hyU
    have hy' : edist p y < ENNReal.ofReal r' := by
      rwa [Metric.mem_eball, edist_comm] at hy
    exact ((hminy.trans_lt hy')).not_ge hr'2.le
  · refine ⟨r + 1, by linarith, ?_⟩
    intro y _
    by_contra hyU
    exact hne ⟨y, hyU⟩

theorem exists_ball_subset_of_closedBall_subset {X : Type*} [MetricSpace X] [CompactSpace X]
    (p : X) {r : ℝ} (hr : 0 < r) {U : Set X} (hU : IsOpen U)
    (hsub : Metric.closedBall p r ⊆ U) :
    ∃ r' : ℝ, r < r' ∧ Metric.ball p r' ⊆ U := by
  have hsub' : Metric.closedEBall p (ENNReal.ofReal r) ⊆ U := by
    rwa [Metric.closedEBall_ofReal hr.le]
  obtain ⟨r', hr', hball⟩ :=
    exists_eball_subset_of_closedEBall_subset p hr hU hsub'
  exact ⟨r', hr', by rwa [Metric.eball_ofReal] at hball⟩

end DifferentialGeometry.Topology
