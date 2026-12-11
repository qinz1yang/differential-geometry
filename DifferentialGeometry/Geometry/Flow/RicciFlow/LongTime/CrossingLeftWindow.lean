module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.SurgeryNoShortcut

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_left_window_of_protected_crossing
    (H : ObservedHistory.{u}) (e : Fin H.eventCount)
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {Dc εc : ℝ} {mc : ℕ}
    (S : ∀ b : (H.event e).RetainedBoundaryIndex,
      (H.event e).PresentedStaticCap fixed Dc mc εc b)
    (hOld : (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : εc ≤ 1 / 2)
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Dc)
    {pm qm : (H.stage e.castSucc).Carrier} {pp qp : (H.stage e.succ).Carrier}
    (hp : (H.event e).RegularCrossing pm pp) (hq : (H.event e).RegularCrossing qm qp)
    (hpprot : ∀ b, pp ∉ (S b).window ''
      {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dc | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hqprot : ∀ b, qp ∉ (S b).window ''
      {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dc | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    {X : ℝ≥0∞}
    (hpost : riemannianEDistOf (H.stageMetric e.succ (H.time e.succ)) pp qp < X) :
    ∃ d ∈ Ico (H.time e.castSucc) (H.time e.succ), ∀ u ∈ Ioo d (H.time e.succ),
      riemannianEDistOf (H.stageMetric e.castSucc u) pm qm < X := by
  obtain ⟨η, hη, hmargin⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hpost
  have hηreal : 0 < (η : ℝ) := by exact_mod_cast hη
  have hnear := H.surgery_no_shortcut e S hOld hcanonical hε hD hp hq
    hpprot hqprot hηreal
  have hstrict : ∀ᶠ u in 𝓝[<] H.time e.succ,
      riemannianEDistOf (H.stageMetric e.castSucc u) pm qm < X := by
    filter_upwards [hnear] with u hu
    exact hu.trans_lt (by simpa only [ENNReal.ofReal_coe_nnreal] using hmargin)
  exact (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset
    (H.time_strictMono e.castSucc_lt_succ)).mp hstrict

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
