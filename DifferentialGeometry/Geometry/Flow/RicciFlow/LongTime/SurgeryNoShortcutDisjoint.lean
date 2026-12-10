module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.SurgeryNoShortcut
public import DifferentialGeometry.Analysis.Real.CosineInterpolation
public import DifferentialGeometry.Analysis.InnerProductSpace.Interpolation
public import DifferentialGeometry.Geometry.Neck.StandardCapMetric
public import DifferentialGeometry.Geometry.Geodesic.CompleteMetricMinimizingCurve
public import DifferentialGeometry.Analysis.InnerProductSpace.AnnulusPath
public import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventCapNoShortcut

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology (terminal_distance_le_of_interior_curve edist_le_elength)

universe u

namespace MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.exists_protected_push (E : EventData.MetricCutCapEvent P Q a s)
    {fixed : Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b) {Cp : ℝ}
    (hCp : 0 ≤ Cp)
    (hpush : ∀ (u : E.old) (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
      Neck.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ Neck.transitionEnd + 10 →
      (S b₀).window x = E.oldOutput u →
      ∃ u' : E.old, (∀ b, E.oldOutput u' ∉ (S b).window ''
          {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∧
        ∃ γ : ℝ → Q.Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
          γ 0 = E.oldOutput u ∧ γ 1 = E.oldOutput u' ∧
          MapsTo γ (Icc (0 : ℝ) 1) (interior (range E.oldOutput)) ∧
          riemannianCurveELength E.outputMetric γ 0 1 ≤
            ENNReal.ofReal (Cp / Real.sqrt (S b₀).neck.scale))
    (u : E.old)
    (hu : (∀ b, E.oldOutput u ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = E.oldOutput u) :
    ∃ (u' : E.old) (L : ℝ), 0 ≤ L ∧
      (∀ b, E.oldOutput u' ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∧
      riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal u') ≤
        ENNReal.ofReal L ∧
      riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput u') ≤ ENNReal.ofReal L ∧
      (L = 0 ∨ ∃ (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = E.oldOutput u ∧ L = Cp / Real.sqrt (S b₀).neck.scale) := by
  rcases hu with hprot | ⟨b₀, x, hx1, hx2, hxu⟩
  · refine ⟨u, 0, le_rfl, hprot, ?_, ?_, Or.inl rfl⟩
    · rw [riemannianEDistOf_self]
      exact bot_le
    · rw [riemannianEDistOf_self]
      exact bot_le
  · obtain ⟨u', hprot', γ, hγ, hγ0, hγ1, hmap, hlen⟩ := hpush u b₀ x hx1 hx2 hxu
    have hL : 0 ≤ Cp / Real.sqrt (S b₀).neck.scale := div_nonneg hCp (Real.sqrt_nonneg _)
    refine ⟨u', Cp / Real.sqrt (S b₀).neck.scale, hL, hprot', ?_, ?_,
      Or.inr ⟨b₀, x, hx1, hx2, hxu, rfl⟩⟩
    · exact (terminal_distance_le_of_interior_curve E u u' γ hγ hγ0 hγ1 hmap).trans hlen
    · have h := edist_le_elength E.outputMetric zero_le_one
        (fun t _ => (hγ.contMDiffAt.of_le (by simp)).contMDiffWithinAt)
      rw [hγ0, hγ1] at h
      exact h.trans hlen

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.push_length_le {Cp c L D sc : ℝ} (hc : 0 < c) (hCp : 0 ≤ Cp)
    (hL : L = 0 ∨ L = Cp / Real.sqrt sc) (hD : 0 ≤ D)
    (hfar : L = Cp / Real.sqrt sc → c / Real.sqrt sc ≤ D) :
    L ≤ Cp / c * D := by
  rcases hL with h0 | hL
  · rw [h0]
    exact mul_nonneg (div_nonneg hCp hc.le) hD
  · have hid : Cp / Real.sqrt sc = Cp / c * (c / Real.sqrt sc) := by
      rw [div_mul_div_comm, mul_comm Cp c, mul_div_mul_left Cp (Real.sqrt sc) hc.ne']
    rw [hL, hid]
    exact mul_le_mul_of_nonneg_left (hfar hL) (div_nonneg hCp hc.le)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.oldTerminal_edist_le_mul_of_buffer (E : EventData.MetricCutCapEvent P Q a s)
    {fixed : Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : ε ≤ 1 / 2)
    (hD : Neck.transitionEnd + 10 < D)
    {Cp c Cs : ℝ} (hCp : 0 ≤ Cp) (hc : 0 < c)
    (hpush : ∀ (u : E.old) (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
      Neck.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ Neck.transitionEnd + 10 →
      (S b₀).window x = E.oldOutput u →
      ∃ u' : E.old, (∀ b, E.oldOutput u' ∉ (S b).window ''
          {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∧
        ∃ γ : ℝ → Q.Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
          γ 0 = E.oldOutput u ∧ γ 1 = E.oldOutput u' ∧
          MapsTo γ (Icc (0 : ℝ) 1) (interior (range E.oldOutput)) ∧
          riemannianCurveELength E.outputMetric γ 0 1 ≤
            ENNReal.ofReal (Cp / Real.sqrt (S b₀).neck.scale))
    (hshort : ∀ (u w : E.old) (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
      Neck.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ Neck.transitionEnd + 10 →
      (S b₀).window x = E.oldOutput u →
      riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w) <
        ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale) →
      ∃ γ : ℝ → Q.Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
        γ 0 = E.oldOutput u ∧ γ 1 = E.oldOutput w ∧
        MapsTo γ (Icc (0 : ℝ) 1) (interior (range E.oldOutput)) ∧
        riemannianCurveELength E.outputMetric γ 0 1 ≤
          ENNReal.ofReal Cs * riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w))
    (u w : E.old)
    (hu : (∀ b, E.oldOutput u ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = E.oldOutput u)
    (hw : (∀ b, E.oldOutput w ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = E.oldOutput w) :
    riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal w) ≤
      ENNReal.ofReal (max (1 + 4 * (Cp / c)) Cs) *
        riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w) := by
  classical
  set Cb : ℝ := max (1 + 4 * (Cp / c)) Cs with hCb
  have hCb1 : 1 ≤ Cb := by
    have : 0 ≤ 4 * (Cp / c) := mul_nonneg (by norm_num) (div_nonneg hCp hc.le)
    exact (by linarith : (1 : ℝ) ≤ 1 + 4 * (Cp / c)).trans (le_max_left _ _)
  set dout := riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w) with hdout
  by_cases htop : dout = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hCb1)).ne']
    exact le_top
  by_cases hnear : (∃ (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
      Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
      (S b₀).window x = E.oldOutput u ∧
      dout < ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale)) ∨
    (∃ (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
      Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
      (S b₀).window x = E.oldOutput w ∧
      dout < ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale))
  · have hCsCb : ENNReal.ofReal Cs ≤ ENNReal.ofReal Cb :=
      ENNReal.ofReal_le_ofReal (le_max_right _ _)
    rcases hnear with ⟨b₀, x, hx1, hx2, hxu, hlt⟩ | ⟨b₀, x, hx1, hx2, hxw, hlt⟩
    · obtain ⟨γ, hγ, hγ0, hγ1, hmap, hlen⟩ := hshort u w b₀ x hx1 hx2 hxu hlt
      exact (terminal_distance_le_of_interior_curve E u w γ hγ hγ0 hγ1 hmap).trans
        (hlen.trans (mul_le_mul' hCsCb le_rfl))
    · have hlt' : riemannianEDistOf E.outputMetric (E.oldOutput w) (E.oldOutput u) <
          ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale) := by
        rw [DifferentialGeometry.riemannianEDistOf_comm]
        exact hlt
      obtain ⟨γ, hγ, hγ0, hγ1, hmap, hlen⟩ := hshort w u b₀ x hx1 hx2 hxw hlt'
      have h := (terminal_distance_le_of_interior_curve E w u γ hγ hγ0 hγ1 hmap).trans hlen
      rw [DifferentialGeometry.riemannianEDistOf_comm E.terminal.metric,
        DifferentialGeometry.riemannianEDistOf_comm E.outputMetric] at h
      exact h.trans (mul_le_mul' hCsCb le_rfl)
  simp only [not_or, not_exists, not_and, not_lt] at hnear
  obtain ⟨hfarU, hfarW⟩ := hnear
  set Dr : ℝ := dout.toReal with hDr
  have hDr0 : 0 ≤ Dr := ENNReal.toReal_nonneg
  have hdoutDr : dout = ENNReal.ofReal Dr := (ENNReal.ofReal_toReal htop).symm
  obtain ⟨u', Lu, hLu0, hprotU, htermU, houtU, hLuform⟩ :=
    EventData.MetricCutCapEvent.exists_protected_push E S hCp hpush u hu
  obtain ⟨w', Lw, hLw0, hprotW, htermW, houtW, hLwform⟩ :=
    EventData.MetricCutCapEvent.exists_protected_push E S hCp hpush w hw
  have hLu : Lu ≤ Cp / c * Dr := by
    rcases hLuform with h0 | ⟨b₀, x, hx1, hx2, hxu, hLeq⟩
    · rw [h0]
      exact mul_nonneg (div_nonneg hCp hc.le) hDr0
    · refine EventData.MetricCutCapEvent.push_length_le hc hCp (Or.inr hLeq) hDr0 (fun _ => ?_)
      have h := hfarU b₀ x hx1 hx2 hxu
      rw [hdoutDr] at h
      exact (ENNReal.ofReal_le_ofReal_iff hDr0).mp h
  have hLw : Lw ≤ Cp / c * Dr := by
    rcases hLwform with h0 | ⟨b₀, x, hx1, hx2, hxw, hLeq⟩
    · rw [h0]
      exact mul_nonneg (div_nonneg hCp hc.le) hDr0
    · refine EventData.MetricCutCapEvent.push_length_le hc hCp (Or.inr hLeq) hDr0 (fun _ => ?_)
      have h := hfarW b₀ x hx1 hx2 hxw
      rw [hdoutDr] at h
      exact (ENNReal.ofReal_le_ofReal_iff hDr0).mp h
  have hmid := E.oldTerminal_edist_le_of_outside_canonical_cap_windows S hOld hcanonical hε hD
    u' w' hprotU hprotW
  have hout' : riemannianEDistOf E.outputMetric (E.oldOutput u') (E.oldOutput w') ≤
      ENNReal.ofReal (Lu + Dr + Lw) := by
    calc riemannianEDistOf E.outputMetric (E.oldOutput u') (E.oldOutput w')
        ≤ riemannianEDistOf E.outputMetric (E.oldOutput u') (E.oldOutput u) +
            riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w') :=
          DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _
      _ ≤ riemannianEDistOf E.outputMetric (E.oldOutput u') (E.oldOutput u) +
            (riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w) +
              riemannianEDistOf E.outputMetric (E.oldOutput w) (E.oldOutput w')) :=
          add_le_add le_rfl (DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _)
      _ ≤ ENNReal.ofReal Lu + (ENNReal.ofReal Dr + ENNReal.ofReal Lw) := by
          refine add_le_add ?_ (add_le_add hdoutDr.le houtW)
          rw [DifferentialGeometry.riemannianEDistOf_comm]
          exact houtU
      _ = ENNReal.ofReal (Lu + Dr + Lw) := by
          rw [← ENNReal.ofReal_add hDr0 hLw0, ← ENNReal.ofReal_add hLu0 (add_nonneg hDr0 hLw0),
            add_assoc]
  have hterm : riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal w) ≤
      ENNReal.ofReal (Lu + (Lu + Dr + Lw) + Lw) := by
    calc riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal w)
        ≤ riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal u') +
            riemannianEDistOf E.terminal.metric (E.oldTerminal u') (E.oldTerminal w) :=
          DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _
      _ ≤ riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal u') +
            (riemannianEDistOf E.terminal.metric (E.oldTerminal u') (E.oldTerminal w') +
              riemannianEDistOf E.terminal.metric (E.oldTerminal w') (E.oldTerminal w)) :=
          add_le_add le_rfl (DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _)
      _ ≤ ENNReal.ofReal Lu + (ENNReal.ofReal (Lu + Dr + Lw) + ENNReal.ofReal Lw) := by
          refine add_le_add htermU (add_le_add (hmid.trans hout') ?_)
          rw [DifferentialGeometry.riemannianEDistOf_comm]
          exact htermW
      _ = ENNReal.ofReal (Lu + (Lu + Dr + Lw) + Lw) := by
          have h1 : 0 ≤ Lu + Dr + Lw := by linarith
          rw [← ENNReal.ofReal_add h1 hLw0, ← ENNReal.ofReal_add hLu0 (add_nonneg h1 hLw0)]
          congr 1
          ring
  refine hterm.trans ?_
  rw [hdoutDr, ← ENNReal.ofReal_mul (zero_le_one.trans hCb1)]
  apply ENNReal.ofReal_le_ofReal
  have hCbge : 1 + 4 * (Cp / c) ≤ Cb := le_max_left _ _
  have hmul : (1 + 4 * (Cp / c)) * Dr ≤ Cb * Dr := mul_le_mul_of_nonneg_right hCbge hDr0
  nlinarith [hLu, hLw, hmul]

end MetricCutCapEvent

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.surgery_no_shortcut_buffer (H : EventData.ObservedHistory.{u}) (e : Fin H.eventCount)
    {fixed : Neck.StaticCap.StaticCapScaffold} {Dc εc : ℝ} {mc : ℕ}
    (S : ∀ b : (H.event e).RetainedBoundaryIndex,
      (H.event e).PresentedStaticCap fixed Dc mc εc b)
    (hOld : (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : εc ≤ 1 / 2)
    (hD : Neck.transitionEnd + 10 < Dc)
    {Cp c Cs : ℝ} (hCp : 0 ≤ Cp) (hc : 0 < c)
    (hpush : ∀ (u : (H.event e).old) (b₀ : (H.event e).RetainedBoundaryIndex)
      (x : Neck.StaticCap.standardCapWindow Dc),
      Neck.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ Neck.transitionEnd + 10 →
      (S b₀).window x = (H.event e).oldOutput u →
      ∃ u' : (H.event e).old, (∀ b, (H.event e).oldOutput u' ∉ (S b).window ''
          {y : Neck.StaticCap.standardCapWindow Dc | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∧
        ∃ γ : ℝ → (H.stage e.succ).Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
          γ 0 = (H.event e).oldOutput u ∧ γ 1 = (H.event e).oldOutput u' ∧
          MapsTo γ (Icc (0 : ℝ) 1) (interior (range (H.event e).oldOutput)) ∧
          riemannianCurveELength (H.event e).outputMetric γ 0 1 ≤
            ENNReal.ofReal (Cp / Real.sqrt (S b₀).neck.scale))
    (hshort : ∀ (u w : (H.event e).old) (b₀ : (H.event e).RetainedBoundaryIndex)
      (x : Neck.StaticCap.standardCapWindow Dc),
      Neck.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ Neck.transitionEnd + 10 →
      (S b₀).window x = (H.event e).oldOutput u →
      riemannianEDistOf (H.event e).outputMetric ((H.event e).oldOutput u)
          ((H.event e).oldOutput w) <
        ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale) →
      ∃ γ : ℝ → (H.stage e.succ).Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
        γ 0 = (H.event e).oldOutput u ∧ γ 1 = (H.event e).oldOutput w ∧
        MapsTo γ (Icc (0 : ℝ) 1) (interior (range (H.event e).oldOutput)) ∧
        riemannianCurveELength (H.event e).outputMetric γ 0 1 ≤
          ENNReal.ofReal Cs * riemannianEDistOf (H.event e).outputMetric
            ((H.event e).oldOutput u) ((H.event e).oldOutput w))
    {pm qm : (H.stage e.castSucc).Carrier} {pp qp : (H.stage e.succ).Carrier}
    (hp : (H.event e).RegularCrossing pm pp) (hq : (H.event e).RegularCrossing qm qp)
    (hpb : (∀ b, pp ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow Dc | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow Dc),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = pp)
    (hqb : (∀ b, qp ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow Dc | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow Dc),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = qp)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] H.time e.succ,
      riemannianEDistOf (H.stageMetric e.castSucc t) pm qm ≤
        ENNReal.ofReal (max (1 + 4 * (Cp / c)) Cs) *
          riemannianEDistOf (H.stageMetric e.succ (H.time e.succ)) pp qp + ENNReal.ofReal δ := by
  obtain ⟨u, -, hu1, hu2⟩ := hp
  obtain ⟨w, -, hw1, hw2⟩ := hq
  subst hu1 hw1 hu2 hw2
  have hD4 := (H.event e).oldTerminal_edist_le_mul_of_buffer S hOld hcanonical hε hD
    hCp hc hpush hshort u w hpb hqb
  have hout : H.stageMetric e.succ (H.time e.succ) = (H.event e).outputMetric := by
    rw [H.stageMetric_initial, H.event_output]
  rw [hout]
  filter_upwards [terminal_edist_approx (H.event e).terminal ((H.event e).oldTerminal u)
    ((H.event e).oldTerminal w) hδ] with t ht
  rw [stageMetric_castSucc_apply]
  rw [(H.event e).oldTerminal_eq u, (H.event e).oldTerminal_eq w] at ht
  exact ht.trans (add_le_add hD4 le_rfl)

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime

end


set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology (exceptional_mem_inner_window actual_window_quad_bounds)

universe u

namespace MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.hpush_of_disjoint_windows (E : EventData.MetricCutCapEvent P Q a s)
    {fixed : Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : ε ≤ 1 / 2)
    (hD : Neck.transitionEnd + 10 < D)
    (hdisj : ∀ b b' : E.RetainedBoundaryIndex, b ≠ b' → ∀ y z : Neck.StaticCap.standardCapWindow D,
      ‖z.val‖ ≤ Neck.transitionEnd + 10 → (S b).window y ≠ (S b').window z) :
    ∀ (u : E.old) (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
      Neck.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ Neck.transitionEnd + 10 →
      (S b₀).window x = E.oldOutput u →
      ∃ u' : E.old, (∀ b, E.oldOutput u' ∉ (S b).window ''
          {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∧
        ∃ γ : ℝ → Q.Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
          γ 0 = E.oldOutput u ∧ γ 1 = E.oldOutput u' ∧
          MapsTo γ (Icc (0 : ℝ) 1) (interior (range E.oldOutput)) ∧
          riemannianCurveELength E.outputMetric γ 0 1 ≤
            ENNReal.ofReal (22 / Real.sqrt (S b₀).neck.scale) := by
  intro u b₀ x hx1 hx2 hxu
  have hTE := Neck.transitionEnd_pos
  set A : ℝ := ‖x.val‖ with hA
  have hA0 : 0 < A := hTE.trans hx1
  set μ : ℝ := min 1 ((D - (Neck.transitionEnd + 10)) / 2) with hμ
  have hμ0 : 0 < μ := lt_min one_pos (by linarith)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμ2 : μ ≤ (D - (Neck.transitionEnd + 10)) / 2 := min_le_right _ _
  set Rs : ℝ := Neck.transitionEnd + 10 + μ with hRs
  have hRsA : A < Rs := by linarith
  have hRsD : Rs < D := by linarith
  have hRsA11 : Rs - A ≤ 11 := by linarith
  set e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := A⁻¹ • x.val with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, Real.norm_of_nonneg hA0.le, ← hA,
      inv_mul_cancel₀ hA0.ne']
  let ρ : ℝ → ℝ := fun t => A + (1 - Real.cos (Real.pi * t)) / 2 * (Rs - A)
  have hσ0 (t : ℝ) : 0 ≤ (1 - Real.cos (Real.pi * t)) / 2 := by
    have := Real.cos_le_one (Real.pi * t)
    linarith
  have hσ1 (t : ℝ) : (1 - Real.cos (Real.pi * t)) / 2 ≤ 1 := by
    have := Real.neg_one_le_cos (Real.pi * t)
    linarith
  have hρA (t : ℝ) : A ≤ ρ t := by
    have := mul_nonneg (hσ0 t) (sub_nonneg.mpr hRsA.le)
    change A ≤ A + (1 - Real.cos (Real.pi * t)) / 2 * (Rs - A)
    linarith
  have hρR (t : ℝ) : ρ t ≤ Rs := by
    have := mul_le_mul_of_nonneg_right (hσ1 t) (sub_nonneg.mpr hRsA.le)
    change A + (1 - Real.cos (Real.pi * t)) / 2 * (Rs - A) ≤ Rs
    linarith
  let p : ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := fun t => ρ t • e
  have hpnorm (t : ℝ) : ‖p t‖ = ρ t := by
    change ‖ρ t • e‖ = ρ t
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (hA0.le.trans (hρA t))]
  have hpmem (t : ℝ) : p t ∈ Neck.StaticCap.standardCapWindow D := by
    change ‖p t‖ < D + 1
    rw [hpnorm]
    linarith [hρR t]
  let η : ℝ → Neck.StaticCap.standardCapWindow D := fun t => ⟨p t, hpmem t⟩
  have hpderiv (t : ℝ) : HasDerivAt p
      ((Real.pi * Real.sin (Real.pi * t) / 2 * (Rs - A)) • e) t :=
    (DifferentialGeometry.Analysis.hasDerivAt_radialParam A Rs t).smul_const e
  have hpsmooth : ContDiff ℝ ∞ p := by
    have hc : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (Real.pi * t)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    exact ((contDiff_const.add (((contDiff_const.sub hc).div_const 2).mul contDiff_const)).smul
      contDiff_const)
  have hη : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ η :=
    (ContMDiff.subtypeVal_comp_iff (Neck.StaticCap.standardCapWindow D) η).mp hpsmooth.contMDiff
  let γ : ℝ → Q.Carrier := (S b₀).window ∘ η
  have hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ := (S b₀).window_smooth.contMDiff.comp hη
  have hinj := (S b₀).window_smooth.isEmbedding.injective
  have hηnorm (t : ℝ) : ‖(η t).val‖ = ρ t := hpnorm t
  have hη0 : η 0 = x := by
    apply Subtype.ext
    change ρ 0 • e = x.val
    have hρ0 : ρ 0 = A := by
      change A + (1 - Real.cos (Real.pi * 0)) / 2 * (Rs - A) = A
      simp
    rw [hρ0, he_def, smul_smul, mul_inv_cancel₀ hA0.ne', one_smul]
  have hρ1 : ρ 1 = Rs := by
    change A + (1 - Real.cos (Real.pi * 1)) / 2 * (Rs - A) = Rs
    rw [mul_one, Real.cos_pi]
    ring
  have hint (t : ℝ) : γ t ∈ interior (range E.oldOutput) := by
    by_contra hnot
    obtain ⟨b, z, hz, hzt⟩ := exceptional_mem_inner_window E S hOld hcanonical hnot
    by_cases hb : b = b₀
    · subst hb
      have hzη : z = η t := hinj hzt
      have h1 : ‖z.val‖ = ρ t := by rw [hzη]; exact hηnorm t
      linarith [hρA t]
    · exact hdisj b₀ b (Ne.symm hb) (η t) z (by linarith) hzt.symm
  obtain ⟨u', hu'⟩ := interior_subset (hint 1)
  refine ⟨u', ?_, γ, hγ, ?_, hu'.symm, fun t _ => hint t, ?_⟩
  · rintro b ⟨z, hz, hzeq⟩
    by_cases hb : b = b₀
    · subst hb
      have hzη : z = η 1 := hinj (hzeq.trans hu')
      have h1 : ‖z.val‖ = Rs := by rw [hzη, hηnorm, hρ1]
      change ‖z.val‖ ≤ Neck.transitionEnd + 10 at hz
      linarith
    · exact hdisj b₀ b (Ne.symm hb) (η 1) z hz (hzeq.trans hu').symm
  · change (S b₀).window (η 0) = E.oldOutput u
    rw [hη0, hxu]
  · have hscale := (S b₀).neck.scale_pos
    have hspeed (t : ℝ) : riemannianCurveSpeed E.outputMetric γ t ≤
        22 / Real.sqrt (S b₀).neck.scale := by
      have hD' := mfderiv_comp t ((S b₀).window_smooth.contMDiff.mdifferentiableAt (by simp))
        (hη.mdifferentiableAt (by simp) (x := t))
      have hvalD := mfderiv_comp t
        ((contMDiff_subtype_val (U := Neck.StaticCap.standardCapWindow D) (n := ∞)).mdifferentiableAt
          (by simp)) (hη.mdifferentiableAt (by simp) (x := t))
      rw [DifferentialGeometry.mfderiv_subtype_val] at hvalD
      let v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel η t 1
      let c : ℝ := Real.pi * Real.sin (Real.pi * t) / 2 * (Rs - A)
      have hpD : mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Subtype.val ∘ η) t 1 = c • e := by
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) p t 1 = c • e
        rw [mfderiv_eq_fderiv]
        exact (hpderiv t).deriv
      have hv : v = c • e := by
        have := congrArg (fun L : ℝ →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => L 1) hvalD
        exact this.symm.trans hpD
      have hγD : (mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel γ t 1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
          mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (S b₀).window (η t) v :=
        congrArg (fun L : ℝ →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => L 1) hD'
      have hnorm_e : NormedSpace.normalize (V := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (η t).val = e := by
        change NormedSpace.normalize (V := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (ρ t • e) = e
        rw [NormedSpace.normalize, norm_smul, he, mul_one,
          Real.norm_of_nonneg (hA0.le.trans (hρA t)), smul_smul,
          inv_mul_cancel₀ (hA0.trans_le (hρA t)).ne', one_smul]
      have hne : (η t).val ≠ 0 := by
        intro h0
        have h1 := hηnorm t
        rw [h0, norm_zero] at h1
        linarith only [hρA t, h1, hA0]
      have hunit := DifferentialGeometry.Geometry.Neck.metric_inner_unit_radial hne
      rw [hnorm_e] at hunit
      have hX : DifferentialGeometry.Geometry.Neck.metric.inner (η t).val v v = c * c := by
        have h1 : ∀ w : TangentSpace (𝓡 3) (η t).val,
            DifferentialGeometry.Geometry.Neck.metric.inner (η t).val (c • w) (c • w) =
              c * c * DifferentialGeometry.Geometry.Neck.metric.inner (η t).val w w := by
          intro w
          rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          ring
        rw [hv]
        exact (h1 e).trans (by rw [hunit, mul_one])
      have hlt : ‖(η t).val‖ < D := by rw [hηnorm]; linarith only [hρR t, hRsD]
      have hquad := (actual_window_quad_bounds (S b₀) (hcanonical b₀) hε (η t) hlt v).2
      rw [hX] at hquad
      have hR0 : 0 ≤ Rs - A := sub_nonneg.mpr hRsA.le
      have hR2 : (Rs - A) ^ 2 ≤ 121 := by
        have := pow_le_pow_left₀ hR0 hRsA11 2
        norm_num at this ⊢
        exact this
      have hsin := Real.sin_sq_le_one (Real.pi * t)
      have hprod : Real.sin (Real.pi * t) ^ 2 * (Rs - A) ^ 2 ≤ 121 := by
        calc Real.sin (Real.pi * t) ^ 2 * (Rs - A) ^ 2 ≤ 1 * 121 :=
              mul_le_mul hsin hR2 (sq_nonneg _) zero_le_one
          _ = 121 := by norm_num
      have hcc : c * c = Real.pi ^ 2 / 4 * (Real.sin (Real.pi * t) ^ 2 * (Rs - A) ^ 2) := by
        change Real.pi * Real.sin (Real.pi * t) / 2 * (Rs - A) *
          (Real.pi * Real.sin (Real.pi * t) / 2 * (Rs - A)) = _
        ring
      have hc2 : c * c ≤ Real.pi ^ 2 / 4 * 121 := by
        rw [hcc]
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
      have hpi2 : Real.pi ^ 2 ≤ (3.15 : ℝ) ^ 2 :=
        pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
      have hsp : riemannianCurveSpeed E.outputMetric γ t =
          Real.sqrt (E.outputMetric.inner ((S b₀).window (η t))
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (S b₀).window (η t) v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (S b₀).window (η t) v)) :=
        congrArg Real.sqrt (congrArg (fun w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace =>
          E.outputMetric.inner ((S b₀).window (η t)) w w) hγD)
      rw [hsp]
      generalize E.outputMetric.inner ((S b₀).window (η t))
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (S b₀).window (η t) v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (S b₀).window (η t) v) = Y at hquad ⊢
      have hYle : Y ≤ 484 / (S b₀).neck.scale := by
        rw [le_div_iff₀ hscale]
        have hk : (3 : ℝ) / 2 * (Real.pi ^ 2 / 4 * 121) ≤ 484 := by
          have : (3 : ℝ) / 2 * ((3.15 : ℝ) ^ 2 / 4 * 121) ≤ 484 := by norm_num
          linarith only [this, hpi2]
        have h3 : (S b₀).neck.scale * Y ≤ 484 := by
          linarith only [hquad, hc2, hk]
        linarith only [h3, mul_comm Y (S b₀).neck.scale]
      calc Real.sqrt Y ≤ Real.sqrt (484 / (S b₀).neck.scale) := Real.sqrt_le_sqrt hYle
        _ = 22 / Real.sqrt (S b₀).neck.scale := by
          rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 484)]
          congr 1
          rw [show (484 : ℝ) = 22 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hle : riemannianCurveELength E.outputMetric γ 0 1 ≤
        ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (22 / Real.sqrt (S b₀).neck.scale) := by
      unfold riemannianCurveELength
      exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal (hspeed t)
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, _root_.ENNReal.ofReal_one, mul_one] at hle
    exact hle

end MetricCutCapEvent

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.surgery_no_shortcut_buffer_disjoint (H : EventData.ObservedHistory.{u}) (e : Fin H.eventCount)
    {fixed : Neck.StaticCap.StaticCapScaffold} {Dc εc : ℝ} {mc : ℕ}
    (S : ∀ b : (H.event e).RetainedBoundaryIndex,
      (H.event e).PresentedStaticCap fixed Dc mc εc b)
    (hOld : (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : εc ≤ 1 / 2)
    (hD : Neck.transitionEnd + 10 < Dc)
    {c Cs : ℝ} (hc : 0 < c)
    (hdisj : ∀ b b' : (H.event e).RetainedBoundaryIndex, b ≠ b' →
      ∀ y z : Neck.StaticCap.standardCapWindow Dc, ‖z.val‖ ≤ Neck.transitionEnd + 10 →
        (S b).window y ≠ (S b').window z)
    (hshort : ∀ (u w : (H.event e).old) (b₀ : (H.event e).RetainedBoundaryIndex)
      (x : Neck.StaticCap.standardCapWindow Dc),
      Neck.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ Neck.transitionEnd + 10 →
      (S b₀).window x = (H.event e).oldOutput u →
      riemannianEDistOf (H.event e).outputMetric ((H.event e).oldOutput u)
          ((H.event e).oldOutput w) <
        ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale) →
      ∃ γ : ℝ → (H.stage e.succ).Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
        γ 0 = (H.event e).oldOutput u ∧ γ 1 = (H.event e).oldOutput w ∧
        MapsTo γ (Icc (0 : ℝ) 1) (interior (range (H.event e).oldOutput)) ∧
        riemannianCurveELength (H.event e).outputMetric γ 0 1 ≤
          ENNReal.ofReal Cs * riemannianEDistOf (H.event e).outputMetric
            ((H.event e).oldOutput u) ((H.event e).oldOutput w))
    {pm qm : (H.stage e.castSucc).Carrier} {pp qp : (H.stage e.succ).Carrier}
    (hp : (H.event e).RegularCrossing pm pp) (hq : (H.event e).RegularCrossing qm qp)
    (hpb : (∀ b, pp ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow Dc | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow Dc),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = pp)
    (hqb : (∀ b, qp ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow Dc | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow Dc),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = qp)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] H.time e.succ,
      riemannianEDistOf (H.stageMetric e.castSucc t) pm qm ≤
        ENNReal.ofReal (max (1 + 4 * (22 / c)) Cs) *
          riemannianEDistOf (H.stageMetric e.succ (H.time e.succ)) pp qp + ENNReal.ofReal δ :=
  surgery_no_shortcut_buffer H e S hOld hcanonical hε hD (by norm_num) hc
    ((H.event e).hpush_of_disjoint_windows S hOld hcanonical hε hD hdisj) hshort hp hq
    hpb hqb hδ

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime

end


set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold TopologicalSpace Bundle MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology (exceptional_mem_inner_window actual_window_quad_bounds exists_window_exit exists_window_smooth_lift edist_le_elength window_radial_change_le_length)

universe u

local instance instContinuousSMulThreeSpace : ContinuousSMul ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
  IsBoundedSMul.continuousSMul


local notation "𝒯" => Neck.transitionEnd

theorem exists_collarPath {x z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} {R m : ℝ}
    (hxR : ‖x‖ ≤ R) (hzR : ‖z‖ ≤ R) (hm1 : 1 ≤ m) (hmx : m ≤ ‖x‖) (hmz : m ≤ ‖z‖)
    (hh : ‖z - x‖ ≤ 1) :
    ∃ p : ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, ContDiff ℝ ∞ p ∧ p 0 = x ∧ p 1 = z ∧
      ∀ t, m ≤ ‖p t‖ ∧ ‖p t‖ ≤ (1 + ‖z - x‖ ^ 2 / 4) * R ∧
        ∃ V : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, HasDerivAt p V t ∧ ‖V‖ ≤ Real.pi / 2 * (‖z - x‖ * (R + 2)) := by
  exact exists_contDiff_path_in_annulus hxR hzR hm1 hmx hmz hh

theorem speed_arith {sc S h K T c₀ : ℝ} (hsc : 0 < sc) (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hS0 : 0 ≤ S) (hh2 : h ^ 2 ≤ 4 * (K ^ 2 * (sc * c₀ ^ 2)))
    (hS : sc * S ^ 2 ≤ 3 / 2 * (Real.pi / 2 * (h * T)) ^ 2) :
    S ≤ 4 * K * T * c₀ := by
  have hpi2' : (Real.pi / 2) ^ 2 ≤ 5 / 2 := by
    have h := Real.pi_lt_d2
    have h0 := Real.pi_pos
    nlinarith
  have e1 : sc * S ^ 2 ≤ 3 / 2 * ((Real.pi / 2) ^ 2 * (h ^ 2 * T ^ 2)) := by
    rw [mul_pow, mul_pow] at hS
    exact hS
  have e2 : (Real.pi / 2) ^ 2 * (h ^ 2 * T ^ 2) ≤ 5 / 2 * (4 * (K ^ 2 * (sc * c₀ ^ 2)) * T ^ 2) :=
    mul_le_mul hpi2' (mul_le_mul_of_nonneg_right hh2 (sq_nonneg _)) (by positivity)
      (by norm_num)
  have e3 : sc * S ^ 2 ≤ sc * (4 * K * T * c₀) ^ 2 := by
    have h : sc * (4 * K * T * c₀) ^ 2 = 16 * (K ^ 2 * (sc * c₀ ^ 2) * T ^ 2) := by ring
    rw [h]
    have hP : 0 ≤ K ^ 2 * (sc * c₀ ^ 2) * T ^ 2 := by positivity
    linarith
  exact (pow_le_pow_iff_left₀ hS0 (by positivity) two_ne_zero).mp (le_of_mul_le_mul_left e3 hsc)

namespace MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.lift_deriv_norm_le {E : EventData.MetricCutCapEvent P Q a s}
    {fixed : Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b₀ : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b₀) (hcanonical : S.hasCanonicalWindow)
    (hε : ε ≤ 1 / 2) {γ : ℝ → Q.Carrier} {η : ℝ → Neck.StaticCap.standardCapWindow D} {t c₀ K : ℝ}
    (hspeed : riemannianCurveSpeed E.outputMetric γ t = c₀)
    (hηC : ContMDiffAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ η t)
    (hnear : S.window ∘ η =ᶠ[𝓝 t] γ) (hpoint : S.window (η t) = γ t)
    (hK : ‖(η t).val‖ ≤ K) (hKpi : Real.pi / 2 ≤ K) (hD : ‖(η t).val‖ < D) :
    HasDerivAt (fun r => (η r).val) (mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel η t 1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t ∧
      ‖(mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel η t 1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ ≤
        2 * K * (Real.sqrt S.neck.scale * c₀) := by
  have hsc : 0 < S.neck.scale := S.neck.scale_pos
  have hσsq : Real.sqrt S.neck.scale ^ 2 = S.neck.scale := Real.sq_sqrt hsc.le
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hδC : ContMDiffAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Subtype.val ∘ η) t :=
    (contMDiff_subtype_val (U := Neck.StaticCap.standardCapWindow D)).contMDiffAt.comp t hηC
  have hvalD := mfderiv_comp t
    ((contMDiff_subtype_val (U := Neck.StaticCap.standardCapWindow D) (n := ∞)).mdifferentiableAt (by simp))
    (hηC.mdifferentiableAt (by simp))
  rw [DifferentialGeometry.mfderiv_subtype_val] at hvalD
  let v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel η t 1
  have hδD : (mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Subtype.val ∘ η) t 1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = v :=
    congrArg (fun A : ℝ →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => A 1) hvalD
  have hdiff : DifferentiableAt ℝ (Subtype.val ∘ η) t :=
    mdifferentiableAt_iff_differentiableAt.mp (hδC.mdifferentiableAt (by simp))
  have hderiv : deriv (Subtype.val ∘ η) t = v := by
    rw [← hδD, mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv).symm
  refine ⟨?_, ?_⟩
  · have h := hdiff.hasDerivAt
    rw [hderiv] at h
    exact h
  · have hD' := (hnear.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)).symm
    rw [mfderiv_comp t (S.window_smooth.contMDiff.mdifferentiableAt (by simp))
      (hηC.mdifferentiableAt (by simp))] at hD'
    have hγD : (mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel γ t 1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
        mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window (η t) v :=
      congrArg (fun A : ℝ →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => A 1) hD'
    have hγspeed : riemannianCurveSpeed E.outputMetric γ t =
        Real.sqrt (E.outputMetric.inner (S.window (η t))
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window (η t) v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window (η t) v)) :=
      congrArg Real.sqrt (congrArg₂
        (fun (p : Q.Carrier) (v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) => E.outputMetric.inner p v v)
        hpoint.symm hγD)
    have hquad := (actual_window_quad_bounds S hcanonical hε (η t) hD v).1
    have hlow := Neck.norm_sq_le_metric (v := v) hK hKpi
    have hY0 := metric_inner_self_nonneg E.outputMetric (S.window (η t))
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window (η t) v)
    rw [hspeed] at hγspeed
    generalize E.outputMetric.inner (S.window (η t))
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window (η t) v)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window (η t) v) = Y at hquad hγspeed hY0
    have hYc : c₀ ^ 2 = Y := by
      have h := Real.sq_sqrt hY0
      rw [← hγspeed] at h
      exact h
    have hsq : ‖v‖ ^ 2 ≤ (2 * K * (Real.sqrt S.neck.scale * c₀)) ^ 2 := by
      have hA : 0 ≤ K ^ 2 * (S.neck.scale * c₀ ^ 2) := by positivity
      have h1 : K ^ 2 * DifferentialGeometry.Geometry.Neck.metric.inner (η t).val v v ≤
          K ^ 2 * (2 * (S.neck.scale * c₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by rw [hYc]; linarith) (sq_nonneg _)
      have h2 : (2 * K * (Real.sqrt S.neck.scale * c₀)) ^ 2 =
          4 * K ^ 2 * (Real.sqrt S.neck.scale ^ 2 * c₀ ^ 2) := by ring
      rw [h2, hσsq]
      linarith
    have h := Real.sqrt_le_sqrt hsq
    have hc0 : 0 ≤ c₀ := by rw [hγspeed]; exact Real.sqrt_nonneg _
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.short_lift (E : EventData.MetricCutCapEvent P Q a s)
    {fixed : Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b₀ : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b₀) (hcanonical : S.hasCanonicalWindow)
    (hε : ε ≤ 1 / 2) {x : Neck.StaticCap.standardCapWindow D} {q : Q.Carrier} {c : ℝ}
    (hc0 : 0 < c) (hx2 : ‖x.val‖ ≤ 𝒯 + 10) (hRD : 𝒯 + 10 + 2 * c < D) (h4c : 4 * c ≤ 1)
    (hlt : riemannianEDistOf E.outputMetric (S.window x) q <
      ENNReal.ofReal (c / Real.sqrt S.neck.scale)) :
    ∃ (c₀ : ℝ) (z : Neck.StaticCap.standardCapWindow D), 0 ≤ c₀ ∧
      riemannianEDistOf E.outputMetric (S.window x) q = ENNReal.ofReal c₀ ∧
      Real.sqrt S.neck.scale * c₀ < c ∧ S.window z = q ∧ ‖z.val‖ ≤ 𝒯 + 10 + 2 * c ∧
      ‖z.val - x.val‖ ≤ 2 * (𝒯 + 11) * (Real.sqrt S.neck.scale * c₀) := by
  have hTE0 := Neck.transitionEnd_pos
  have hpi2 : Real.pi / 2 ≤ 𝒯 + 11 := by linarith [Real.pi_lt_d2]
  have hsc : 0 < S.neck.scale := S.neck.scale_pos
  have hσ : 0 < Real.sqrt S.neck.scale := Real.sqrt_pos.mpr hsc
  have hfin : riemannianEDistOf E.outputMetric (S.window x) q ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨γ, c₀, hc₀, hγ, hγ0, hγ1, hspeed, hlen, hseg⟩ :=
    DifferentialGeometry.Geometry.Geodesic.exists_minimizing_curve_constant_speed Q E.outputMetric (S.window x) q hfin
  have hd : riemannianEDistOf E.outputMetric (S.window x) q = ENNReal.ofReal c₀ := by
    have h := hseg 0 1 le_rfl zero_le_one le_rfl
    rw [hγ0, hγ1, sub_zero, mul_one] at h
    exact h
  have hσc : Real.sqrt S.neck.scale * c₀ < c := by
    rw [hd] at hlt
    have h := (ENNReal.ofReal_lt_ofReal_iff (div_pos hc0 hσ)).mp hlt
    rw [lt_div_iff₀ hσ] at h
    linarith
  have hxR : ‖x.val‖ < 𝒯 + 10 + 2 * c := by linarith
  have hstay : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S.window ''
      {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ 𝒯 + 10 + 2 * c} := by
    intro t ht
    by_contra hout
    have ht0 : 0 < t := by
      rcases ht.1.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hout
        rw [← h, hγ0]
        exact ⟨x, hxR.le, rfl⟩
    obtain ⟨τ, hτ, hτstay, y, hyR, hyτ⟩ := exists_window_exit S
      (by linarith : 𝒯 + 10 + 2 * c < D + 1) ht0 γ hγ.continuous.continuousOn x hxR hγ0 hout
    have hmap : MapsTo γ (Icc 0 τ) (S.window '' {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ < D}) := by
      intro t' ht'
      obtain ⟨y', hy', hy'e⟩ := hτstay t' ht'
      exact ⟨y', lt_of_le_of_lt hy' hRD, hy'e⟩
    have hrad := window_radial_change_le_length S hcanonical hε γ hγ hτ.1.le hmap
      x y hγ0.symm hyτ
    have hτ1 : τ ≤ 1 := hτ.2.trans ht.2
    rw [hlen 0 τ hτ.1.le, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
        (mul_nonneg hc₀ (by linarith [hτ.1])))] at hrad
    have hab := le_abs_self (‖y.val‖ - ‖x.val‖)
    have hτm : Real.sqrt S.neck.scale * c₀ * τ ≤ Real.sqrt S.neck.scale * c₀ :=
      mul_le_of_le_one_right (mul_nonneg hσ.le hc₀) hτ1
    linarith
  obtain ⟨η, hη⟩ := exists_window_smooth_lift S γ hγ x
  have hinj := S.window_smooth.isEmbedding.injective
  have hrange : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ range S.window := by
    intro t ht
    obtain ⟨y, _, hy⟩ := hstay t ht
    exact ⟨y, hy⟩
  have hpoint : ∀ t ∈ Icc (0 : ℝ) 1, S.window (η t) = γ t :=
    fun t ht => (hη t (hrange t ht)).2
  have hηR : ∀ t ∈ Icc (0 : ℝ) 1, ‖(η t).val‖ ≤ 𝒯 + 10 + 2 * c := by
    intro t ht
    obtain ⟨y, hy, hyt⟩ := hstay t ht
    have h : η t = y := hinj ((hpoint t ht).trans hyt.symm)
    rw [h]
    exact hy
  have hη0 : η 0 = x := hinj ((hpoint 0 ⟨le_rfl, zero_le_one⟩).trans hγ0)
  have hJ := DifferentialGeometry.Topology.Manifold.isOpenEmbedding_of_injective_immersion
    S.window S.window_smooth.contMDiff S.window_smooth.isEmbedding.injective
    (fun y => (S.window_smooth.isImmersion.isImmersionAt y).mfderiv_injective (by simp)) rfl
  have hU : IsOpen (γ ⁻¹' range S.window) := hJ.isOpen_range.preimage hγ.continuous
  have hδ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => (η r).val) (mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel η t 1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t ∧
      ‖(mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel η t 1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ ≤
        2 * (𝒯 + 11) * (Real.sqrt S.neck.scale * c₀) := by
    intro t ht
    have hnear : S.window ∘ η =ᶠ[𝓝 t] γ := by
      filter_upwards [hU.mem_nhds (hrange t ht)] with r hr
      exact (hη r hr).2
    exact EventData.MetricCutCapEvent.lift_deriv_norm_le S hcanonical hε (hspeed t) (hη t (hrange t ht)).1 hnear
      (hpoint t ht) ((hηR t ht).trans (by linarith)) hpi2 (lt_of_le_of_lt (hηR t ht) hRD)
  have hdisp : ‖(η 1).val - x.val‖ ≤ 2 * (𝒯 + 11) * (Real.sqrt S.neck.scale * c₀) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := 1)
      (f := fun r => (η r).val)
      (f' := fun r => (mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel η r 1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
      (fun r hr => (hδ r hr).1.hasDerivWithinAt)
      (fun r hr => (hδ r (Ico_subset_Icc_self hr)).2) 1 ⟨zero_le_one, le_rfl⟩
    simpa only [hη0, sub_zero, mul_one] using h
  exact ⟨c₀, η 1, hc₀, hd, hσc, (hpoint 1 ⟨zero_le_one, le_rfl⟩).trans hγ1,
    hηR 1 ⟨zero_le_one, le_rfl⟩, hdisp⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.window_curve_of_path (E : EventData.MetricCutCapEvent P Q a s)
    {fixed : Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : ε ≤ 1 / 2)
    (hdisj : ∀ b b' : E.RetainedBoundaryIndex, b ≠ b' → ∀ y z : Neck.StaticCap.standardCapWindow D,
      ‖z.val‖ ≤ Neck.transitionEnd + 10 → (S b).window y ≠ (S b').window z)
    (b₀ : E.RetainedBoundaryIndex) {p : ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} {L : ℝ} (hp : ContDiff ℝ ∞ p)
    (hlo : ∀ t, 𝒯 < ‖p t‖) (hhi : ∀ t, ‖p t‖ < D)
    (hder : ∀ t, ∃ V : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, HasDerivAt p V t ∧ ‖V‖ ≤ L)
    (y₀ y₁ : Neck.StaticCap.standardCapWindow D) (h0 : p 0 = y₀.val) (h1 : p 1 = y₁.val) :
    ∃ γ : ℝ → Q.Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
      γ 0 = (S b₀).window y₀ ∧ γ 1 = (S b₀).window y₁ ∧
      MapsTo γ (Icc (0 : ℝ) 1) (interior (range E.oldOutput)) ∧
      ∀ t, (S b₀).neck.scale * riemannianCurveSpeed E.outputMetric γ t ^ 2 ≤ 3 / 2 * L ^ 2 := by
  have hmem (t : ℝ) : p t ∈ Neck.StaticCap.standardCapWindow D := by
    change ‖p t‖ < D + 1
    linarith [hhi t]
  let η : ℝ → Neck.StaticCap.standardCapWindow D := fun t => ⟨p t, hmem t⟩
  have hη : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ η :=
    (ContMDiff.subtypeVal_comp_iff (Neck.StaticCap.standardCapWindow D) η).mp hp.contMDiff
  have hinj := (S b₀).window_smooth.isEmbedding.injective
  refine ⟨(S b₀).window ∘ η, (S b₀).window_smooth.contMDiff.comp hη, ?_, ?_, ?_, ?_⟩
  · change (S b₀).window (η 0) = _
    congr 1
    exact Subtype.ext h0
  · change (S b₀).window (η 1) = _
    congr 1
    exact Subtype.ext h1
  · intro t _
    by_contra hnot
    obtain ⟨b, z', hz', hzt⟩ := exceptional_mem_inner_window E S hOld hcanonical hnot
    by_cases hb : b = b₀
    · subst hb
      have hzη : z' = η t := hinj hzt
      have h1' : ‖z'.val‖ = ‖p t‖ := by rw [hzη]
      linarith [hlo t]
    · exact hdisj b₀ b (Ne.symm hb) (η t) z' (by linarith) hzt.symm
  · intro t
    obtain ⟨V, hV, hVn⟩ := hder t
    have hD' := mfderiv_comp t ((S b₀).window_smooth.contMDiff.mdifferentiableAt (by simp))
      (hη.mdifferentiableAt (by simp) (x := t))
    have hvalD := mfderiv_comp t
      ((contMDiff_subtype_val (U := Neck.StaticCap.standardCapWindow D) (n := ∞)).mdifferentiableAt
        (by simp)) (hη.mdifferentiableAt (by simp) (x := t))
    rw [DifferentialGeometry.mfderiv_subtype_val] at hvalD
    let v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel η t 1
    have hpD : mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Subtype.val ∘ η) t 1 = V := by
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) p t 1 = V
      rw [mfderiv_eq_fderiv]
      exact hV.deriv
    have hv : v = V := by
      have := congrArg (fun L : ℝ →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => L 1) hvalD
      exact this.symm.trans hpD
    have hγD : (mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((S b₀).window ∘ η) t 1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
        mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (S b₀).window (η t) v :=
      congrArg (fun L : ℝ →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => L 1) hD'
    have hX : DifferentialGeometry.Geometry.Neck.metric.inner (η t).val v v ≤ L ^ 2 := by
      rw [hv]
      exact (DifferentialGeometry.Geometry.Neck.metric_inner_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hVn 2)
    have hquad := (actual_window_quad_bounds (S b₀) (hcanonical b₀) hε (η t) (hhi t) v).2
    have hY0 := metric_inner_self_nonneg E.outputMetric ((S b₀).window (η t))
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (S b₀).window (η t) v)
    have hsp : riemannianCurveSpeed E.outputMetric ((S b₀).window ∘ η) t =
        Real.sqrt (E.outputMetric.inner ((S b₀).window (η t))
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (S b₀).window (η t) v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (S b₀).window (η t) v)) :=
      congrArg Real.sqrt (congrArg (fun w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace =>
        E.outputMetric.inner ((S b₀).window (η t)) w w) hγD)
    rw [hsp, Real.sq_sqrt hY0]
    linarith

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.hshort_of_collar (E : EventData.MetricCutCapEvent P Q a s)
    {fixed : Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : ε ≤ 1 / 2)
    (hD : Neck.transitionEnd + 10 < D)
    (hdisj : ∀ b b' : E.RetainedBoundaryIndex, b ≠ b' → ∀ y z : Neck.StaticCap.standardCapWindow D,
      ‖z.val‖ ≤ Neck.transitionEnd + 10 → (S b).window y ≠ (S b').window z) :
    ∀ (u w : E.old) (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
      Neck.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ Neck.transitionEnd + 10 →
      (S b₀).window x = E.oldOutput u →
      ((∀ b, E.oldOutput w ∉ (S b).window ''
          {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
        ∃ (b₁ : E.RetainedBoundaryIndex) (x' : Neck.StaticCap.standardCapWindow D),
          Neck.transitionEnd < ‖x'.val‖ ∧ ‖x'.val‖ ≤ Neck.transitionEnd + 10 ∧
          (S b₁).window x' = E.oldOutput w) →
      riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w) <
        ENNReal.ofReal (min (1 / (2 * (Neck.transitionEnd + 11)))
          ((D - (Neck.transitionEnd + 10)) / (Neck.transitionEnd + 11) ^ 2) /
            Real.sqrt (S b₀).neck.scale) →
      ∃ γ : ℝ → Q.Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
        γ 0 = E.oldOutput u ∧ γ 1 = E.oldOutput w ∧
        MapsTo γ (Icc (0 : ℝ) 1) (interior (range E.oldOutput)) ∧
        riemannianCurveELength E.outputMetric γ 0 1 ≤
          ENNReal.ofReal (4 * (Neck.transitionEnd + 11) *
            (Neck.transitionEnd + 13)) *
            riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w) := by
  intro u w b₀ x hx1 hx2 hxu hw hlt
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (1 / (2 * (𝒯 + 11))) ((D - (𝒯 + 10)) / (𝒯 + 11) ^ 2) :=
    ⟨_, rfl⟩
  rw [← hcdef] at hlt
  have hTE0 := Neck.transitionEnd_pos
  have hTE1 : 1 < 𝒯 := by
    have h := Neck.transitionStart_pos
    have h' : 𝒯 = DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapShift + 1 := rfl
    linarith only [h, h']
  have hKpos : 0 < 𝒯 + 11 := by linarith only [hTE0]
  have hD0 : 0 < D - (𝒯 + 10) := by linarith only [hD]
  have hc0 : 0 < c := by
    rw [hcdef]
    exact lt_min (by positivity) (by positivity)
  have hcle1 : c ≤ 1 / (2 * (𝒯 + 11)) := by
    rw [hcdef]
    exact min_le_left _ _
  have hcle2 : c ≤ (D - (𝒯 + 10)) / (𝒯 + 11) ^ 2 := by
    rw [hcdef]
    exact min_le_right _ _
  have hc1 : 2 * (𝒯 + 11) * c ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (𝒯 + 11))).mp hcle1
    linarith only [h]
  have hc2 : (𝒯 + 11) ^ 2 * c ≤ D - (𝒯 + 10) := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (𝒯 + 11) ^ 2)).mp hcle2
    linarith only [h]
  have h4c1 : 4 * c ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [hTE0] : (2 : ℝ) ≤ 𝒯 + 11) hc0.le
    linarith only [h, hc1]
  have h4c2 : 4 * c ≤ D - (𝒯 + 10) := by
    have h4 : (4 : ℝ) ≤ (𝒯 + 11) ^ 2 := by nlinarith only [hTE0]
    have h := mul_le_mul_of_nonneg_right h4 hc0.le
    linarith only [h, hc2]
  have hRD : 𝒯 + 10 + 2 * c < D := by linarith only [hc0, h4c2]
  have hsc : 0 < (S b₀).neck.scale := (S b₀).neck.scale_pos
  have hσ : 0 < Real.sqrt (S b₀).neck.scale := Real.sqrt_pos.mpr hsc
  have hσsq : Real.sqrt (S b₀).neck.scale ^ 2 = (S b₀).neck.scale := Real.sq_sqrt hsc.le
  rw [← hxu] at hlt ⊢
  obtain ⟨c₀, z, hc₀, hd, hσc, hη1, hzR, hdisp⟩ :=
    EventData.MetricCutCapEvent.short_lift E (S b₀) (hcanonical b₀) hε hc0 hx2 hRD h4c1 hlt
  have hinj := (S b₀).window_smooth.isEmbedding.injective
  have hzTE : 𝒯 < ‖z.val‖ := by
    rcases hw with hprot | ⟨b₁, x', hx'1, _, hx'w⟩
    · by_contra hle
      exact hprot b₀ ⟨z, (by change ‖z.val‖ ≤ 𝒯 + 10; linarith only [not_lt.mp hle]), hη1⟩
    · by_cases hb : b₁ = b₀
      · subst hb
        have h : x' = z := hinj (hx'w.trans hη1.symm)
        rw [← h]
        exact hx'1
      · by_contra hle
        exact hdisj b₁ b₀ hb x' z (by linarith only [not_lt.mp hle]) (hx'w.trans hη1.symm)
  have hKσ : 2 * (𝒯 + 11) * (Real.sqrt (S b₀).neck.scale * c₀) < 2 * (𝒯 + 11) * c :=
    mul_lt_mul_of_pos_left hσc (by positivity)
  have hhK : ‖z.val - x.val‖ < 2 * (𝒯 + 11) * c := lt_of_le_of_lt hdisp hKσ
  have hh1 : ‖z.val - x.val‖ ≤ 1 := by linarith only [hhK, hc1]
  have hm1 : 1 ≤ min ‖x.val‖ ‖z.val‖ := le_min (by linarith only [hTE1, hx1]) (by linarith only [hTE1, hzTE])
  obtain ⟨p, hp, hp0, hp1, hpb⟩ := exists_collarPath (R := 𝒯 + 10 + 2 * c)
    (by linarith only [hx2, hc0]) hzR hm1 (min_le_left _ _) (min_le_right _ _) hh1
  have hRK : 𝒯 + 10 + 2 * c ≤ 𝒯 + 11 := by linarith only [h4c1]
  have hphi (t : ℝ) : ‖p t‖ < D := by
    have h1 := (hpb t).2.1
    have hhh : ‖z.val - x.val‖ ^ 2 ≤ ‖z.val - x.val‖ := by
      nlinarith only [norm_nonneg (z.val - x.val), hh1]
    have h2 : ‖z.val - x.val‖ ^ 2 * (𝒯 + 10 + 2 * c) ≤ ‖z.val - x.val‖ * (𝒯 + 11) :=
      mul_le_mul hhh hRK (by linarith only [hTE0, hc0]) (norm_nonneg _)
    have h3 : ‖z.val - x.val‖ * (𝒯 + 11) < 2 * (𝒯 + 11) * c * (𝒯 + 11) :=
      mul_lt_mul_of_pos_right hhK hKpos
    have h4 : 2 * (𝒯 + 11) * c * (𝒯 + 11) ≤ 2 * (D - (𝒯 + 10)) := by linarith only [hc2]
    linarith only [h1, h2, h3, h4, h4c2]
  have hder (t : ℝ) : ∃ V : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, HasDerivAt p V t ∧
      ‖V‖ ≤ Real.pi / 2 * (‖z.val - x.val‖ * (𝒯 + 13)) := by
    obtain ⟨V, hV, hVn⟩ := (hpb t).2.2
    refine ⟨V, hV, hVn.trans ?_⟩
    have h2 : ‖z.val - x.val‖ * (𝒯 + 10 + 2 * c + 2) ≤ ‖z.val - x.val‖ * (𝒯 + 13) :=
      mul_le_mul_of_nonneg_left (by linarith only [h4c1]) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  obtain ⟨γ, hγ, hγ0, hγ1, hmap, hspeed⟩ := EventData.MetricCutCapEvent.window_curve_of_path E S hOld hcanonical hε
    hdisj b₀ hp (fun t => lt_of_lt_of_le (lt_min hx1 hzTE) (hpb t).1) hphi hder x z
    hp0 hp1
  refine ⟨γ, hγ, hγ0, hγ1.trans hη1, hmap, ?_⟩
  have hh2 : ‖z.val - x.val‖ ^ 2 ≤ 4 * ((𝒯 + 11) ^ 2 * ((S b₀).neck.scale * c₀ ^ 2)) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hdisp 2
    have h2 : (2 * (𝒯 + 11) * (Real.sqrt (S b₀).neck.scale * c₀)) ^ 2 =
        4 * (𝒯 + 11) ^ 2 * (Real.sqrt (S b₀).neck.scale ^ 2 * c₀ ^ 2) := by ring
    rw [h2, hσsq] at h
    linarith only [h]
  have hspeed' (t : ℝ) : riemannianCurveSpeed E.outputMetric γ t ≤
      4 * (𝒯 + 11) * (𝒯 + 13) * c₀ := by
    exact speed_arith hsc hc₀ hKpos.le (by linarith only [hTE0]) (riemannianCurveSpeed_nonneg _ _ _)
      hh2 (hspeed t)
  have hle : riemannianCurveELength E.outputMetric γ 0 1 ≤
      ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (4 * (𝒯 + 11) * (𝒯 + 13) * c₀) := by
    unfold riemannianCurveELength
    exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal (hspeed' t)
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, _root_.ENNReal.ofReal_one, mul_one] at hle
  rw [hd, ← ENNReal.ofReal_mul (by positivity)]
  exact hle

end MetricCutCapEvent

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hshort_of_collar_history (H : EventData.ObservedHistory.{u}) (e : Fin H.eventCount)
    {fixed : Neck.StaticCap.StaticCapScaffold} {Dc εc : ℝ} {mc : ℕ}
    (S : ∀ b : (H.event e).RetainedBoundaryIndex,
      (H.event e).PresentedStaticCap fixed Dc mc εc b)
    (hOld : (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : εc ≤ 1 / 2)
    (hD : Neck.transitionEnd + 10 < Dc)
    (hdisj : ∀ b b' : (H.event e).RetainedBoundaryIndex, b ≠ b' →
      ∀ y z : Neck.StaticCap.standardCapWindow Dc, ‖z.val‖ ≤ Neck.transitionEnd + 10 →
        (S b).window y ≠ (S b').window z) :
    ∀ (u w : (H.event e).old) (b₀ : (H.event e).RetainedBoundaryIndex)
      (x : Neck.StaticCap.standardCapWindow Dc),
      Neck.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ Neck.transitionEnd + 10 →
      (S b₀).window x = (H.event e).oldOutput u →
      ((∀ b, (H.event e).oldOutput w ∉ (S b).window ''
          {y : Neck.StaticCap.standardCapWindow Dc | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
        ∃ (b₁ : (H.event e).RetainedBoundaryIndex) (x' : Neck.StaticCap.standardCapWindow Dc),
          Neck.transitionEnd < ‖x'.val‖ ∧ ‖x'.val‖ ≤ Neck.transitionEnd + 10 ∧
          (S b₁).window x' = (H.event e).oldOutput w) →
      riemannianEDistOf (H.event e).outputMetric ((H.event e).oldOutput u)
          ((H.event e).oldOutput w) <
        ENNReal.ofReal (min (1 / (2 * (Neck.transitionEnd + 11)))
          ((Dc - (Neck.transitionEnd + 10)) / (Neck.transitionEnd + 11) ^ 2) /
            Real.sqrt (S b₀).neck.scale) →
      ∃ γ : ℝ → (H.stage e.succ).Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
        γ 0 = (H.event e).oldOutput u ∧ γ 1 = (H.event e).oldOutput w ∧
        MapsTo γ (Icc (0 : ℝ) 1) (interior (range (H.event e).oldOutput)) ∧
        riemannianCurveELength (H.event e).outputMetric γ 0 1 ≤
          ENNReal.ofReal (4 * (Neck.transitionEnd + 11) *
            (Neck.transitionEnd + 13)) * riemannianEDistOf (H.event e).outputMetric
            ((H.event e).oldOutput u) ((H.event e).oldOutput w) :=
  (H.event e).hshort_of_collar S hOld hcanonical hε hD hdisj

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime

end


set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology (terminal_distance_le_of_interior_curve edist_le_elength)

universe u

namespace MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.oldTerminal_edist_le_mul_of_buffer_short (E : EventData.MetricCutCapEvent P Q a s)
    {fixed : Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : ε ≤ 1 / 2)
    (hD : Neck.transitionEnd + 10 < D)
    {Cp c Cs : ℝ} (hCp : 0 ≤ Cp) (hc : 0 < c)
    (hpush : ∀ (u : E.old) (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
      Neck.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ Neck.transitionEnd + 10 →
      (S b₀).window x = E.oldOutput u →
      ∃ u' : E.old, (∀ b, E.oldOutput u' ∉ (S b).window ''
          {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∧
        ∃ γ : ℝ → Q.Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
          γ 0 = E.oldOutput u ∧ γ 1 = E.oldOutput u' ∧
          MapsTo γ (Icc (0 : ℝ) 1) (interior (range E.oldOutput)) ∧
          riemannianCurveELength E.outputMetric γ 0 1 ≤
            ENNReal.ofReal (Cp / Real.sqrt (S b₀).neck.scale))
    (hshort' : ∀ (u w : E.old) (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
      Neck.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ Neck.transitionEnd + 10 →
      (S b₀).window x = E.oldOutput u →
      ((∀ b, E.oldOutput w ∉ (S b).window ''
          {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
        ∃ (b₁ : E.RetainedBoundaryIndex) (x' : Neck.StaticCap.standardCapWindow D),
          Neck.transitionEnd < ‖x'.val‖ ∧ ‖x'.val‖ ≤ Neck.transitionEnd + 10 ∧
          (S b₁).window x' = E.oldOutput w) →
      riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w) <
        ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale) →
      ∃ γ : ℝ → Q.Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
        γ 0 = E.oldOutput u ∧ γ 1 = E.oldOutput w ∧
        MapsTo γ (Icc (0 : ℝ) 1) (interior (range E.oldOutput)) ∧
        riemannianCurveELength E.outputMetric γ 0 1 ≤
          ENNReal.ofReal Cs * riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w))
    (u w : E.old)
    (hu : (∀ b, E.oldOutput u ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = E.oldOutput u)
    (hw : (∀ b, E.oldOutput w ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = E.oldOutput w) :
    riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal w) ≤
      ENNReal.ofReal (max (1 + 4 * (Cp / c)) Cs) *
        riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w) := by
  classical
  set Cb : ℝ := max (1 + 4 * (Cp / c)) Cs with hCb
  have hCb1 : 1 ≤ Cb := by
    have : 0 ≤ 4 * (Cp / c) := mul_nonneg (by norm_num) (div_nonneg hCp hc.le)
    exact (by linarith : (1 : ℝ) ≤ 1 + 4 * (Cp / c)).trans (le_max_left _ _)
  set dout := riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w) with hdout
  by_cases htop : dout = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hCb1)).ne']
    exact le_top
  by_cases hnear : (∃ (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
      Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
      (S b₀).window x = E.oldOutput u ∧
      dout < ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale)) ∨
    (∃ (b₀ : E.RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow D),
      Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
      (S b₀).window x = E.oldOutput w ∧
      dout < ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale))
  · have hCsCb : ENNReal.ofReal Cs ≤ ENNReal.ofReal Cb :=
      ENNReal.ofReal_le_ofReal (le_max_right _ _)
    rcases hnear with ⟨b₀, x, hx1, hx2, hxu, hlt⟩ | ⟨b₀, x, hx1, hx2, hxw, hlt⟩
    · obtain ⟨γ, hγ, hγ0, hγ1, hmap, hlen⟩ := hshort' u w b₀ x hx1 hx2 hxu hw hlt
      exact (terminal_distance_le_of_interior_curve E u w γ hγ hγ0 hγ1 hmap).trans
        (hlen.trans (mul_le_mul' hCsCb le_rfl))
    · have hlt' : riemannianEDistOf E.outputMetric (E.oldOutput w) (E.oldOutput u) <
          ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale) := by
        rw [DifferentialGeometry.riemannianEDistOf_comm]
        exact hlt
      obtain ⟨γ, hγ, hγ0, hγ1, hmap, hlen⟩ := hshort' w u b₀ x hx1 hx2 hxw hu hlt'
      have h := (terminal_distance_le_of_interior_curve E w u γ hγ hγ0 hγ1 hmap).trans hlen
      rw [DifferentialGeometry.riemannianEDistOf_comm E.terminal.metric,
        DifferentialGeometry.riemannianEDistOf_comm E.outputMetric] at h
      exact h.trans (mul_le_mul' hCsCb le_rfl)
  simp only [not_or, not_exists, not_and, not_lt] at hnear
  obtain ⟨hfarU, hfarW⟩ := hnear
  set Dr : ℝ := dout.toReal with hDr
  have hDr0 : 0 ≤ Dr := ENNReal.toReal_nonneg
  have hdoutDr : dout = ENNReal.ofReal Dr := (ENNReal.ofReal_toReal htop).symm
  obtain ⟨u', Lu, hLu0, hprotU, htermU, houtU, hLuform⟩ :=
    EventData.MetricCutCapEvent.exists_protected_push E S hCp hpush u hu
  obtain ⟨w', Lw, hLw0, hprotW, htermW, houtW, hLwform⟩ :=
    EventData.MetricCutCapEvent.exists_protected_push E S hCp hpush w hw
  have hLu : Lu ≤ Cp / c * Dr := by
    rcases hLuform with h0 | ⟨b₀, x, hx1, hx2, hxu, hLeq⟩
    · rw [h0]
      exact mul_nonneg (div_nonneg hCp hc.le) hDr0
    · refine EventData.MetricCutCapEvent.push_length_le hc hCp (Or.inr hLeq) hDr0 (fun _ => ?_)
      have h := hfarU b₀ x hx1 hx2 hxu
      rw [hdoutDr] at h
      exact (ENNReal.ofReal_le_ofReal_iff hDr0).mp h
  have hLw : Lw ≤ Cp / c * Dr := by
    rcases hLwform with h0 | ⟨b₀, x, hx1, hx2, hxw, hLeq⟩
    · rw [h0]
      exact mul_nonneg (div_nonneg hCp hc.le) hDr0
    · refine EventData.MetricCutCapEvent.push_length_le hc hCp (Or.inr hLeq) hDr0 (fun _ => ?_)
      have h := hfarW b₀ x hx1 hx2 hxw
      rw [hdoutDr] at h
      exact (ENNReal.ofReal_le_ofReal_iff hDr0).mp h
  have hmid := E.oldTerminal_edist_le_of_outside_canonical_cap_windows S hOld hcanonical hε hD
    u' w' hprotU hprotW
  have hout' : riemannianEDistOf E.outputMetric (E.oldOutput u') (E.oldOutput w') ≤
      ENNReal.ofReal (Lu + Dr + Lw) := by
    calc riemannianEDistOf E.outputMetric (E.oldOutput u') (E.oldOutput w')
        ≤ riemannianEDistOf E.outputMetric (E.oldOutput u') (E.oldOutput u) +
            riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w') :=
          DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _
      _ ≤ riemannianEDistOf E.outputMetric (E.oldOutput u') (E.oldOutput u) +
            (riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w) +
              riemannianEDistOf E.outputMetric (E.oldOutput w) (E.oldOutput w')) :=
          add_le_add le_rfl (DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _)
      _ ≤ ENNReal.ofReal Lu + (ENNReal.ofReal Dr + ENNReal.ofReal Lw) := by
          refine add_le_add ?_ (add_le_add hdoutDr.le houtW)
          rw [DifferentialGeometry.riemannianEDistOf_comm]
          exact houtU
      _ = ENNReal.ofReal (Lu + Dr + Lw) := by
          rw [← ENNReal.ofReal_add hDr0 hLw0, ← ENNReal.ofReal_add hLu0 (add_nonneg hDr0 hLw0),
            add_assoc]
  have hterm : riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal w) ≤
      ENNReal.ofReal (Lu + (Lu + Dr + Lw) + Lw) := by
    calc riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal w)
        ≤ riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal u') +
            riemannianEDistOf E.terminal.metric (E.oldTerminal u') (E.oldTerminal w) :=
          DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _
      _ ≤ riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal u') +
            (riemannianEDistOf E.terminal.metric (E.oldTerminal u') (E.oldTerminal w') +
              riemannianEDistOf E.terminal.metric (E.oldTerminal w') (E.oldTerminal w)) :=
          add_le_add le_rfl (DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _)
      _ ≤ ENNReal.ofReal Lu + (ENNReal.ofReal (Lu + Dr + Lw) + ENNReal.ofReal Lw) := by
          refine add_le_add htermU (add_le_add (hmid.trans hout') ?_)
          rw [DifferentialGeometry.riemannianEDistOf_comm]
          exact htermW
      _ = ENNReal.ofReal (Lu + (Lu + Dr + Lw) + Lw) := by
          have h1 : 0 ≤ Lu + Dr + Lw := by linarith
          rw [← ENNReal.ofReal_add h1 hLw0, ← ENNReal.ofReal_add hLu0 (add_nonneg h1 hLw0)]
          congr 1
          ring
  refine hterm.trans ?_
  rw [hdoutDr, ← ENNReal.ofReal_mul (zero_le_one.trans hCb1)]
  apply ENNReal.ofReal_le_ofReal
  have hCbge : 1 + 4 * (Cp / c) ≤ Cb := le_max_left _ _
  have hmul : (1 + 4 * (Cp / c)) * Dr ≤ Cb * Dr := mul_le_mul_of_nonneg_right hCbge hDr0
  nlinarith [hLu, hLw, hmul]

end MetricCutCapEvent

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.surgery_no_shortcut_buffer_short (H : EventData.ObservedHistory.{u}) (e : Fin H.eventCount)
    {fixed : Neck.StaticCap.StaticCapScaffold} {Dc εc : ℝ} {mc : ℕ}
    (S : ∀ b : (H.event e).RetainedBoundaryIndex,
      (H.event e).PresentedStaticCap fixed Dc mc εc b)
    (hOld : (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : εc ≤ 1 / 2)
    (hD : Neck.transitionEnd + 10 < Dc)
    {Cp c Cs : ℝ} (hCp : 0 ≤ Cp) (hc : 0 < c)
    (hpush : ∀ (u : (H.event e).old) (b₀ : (H.event e).RetainedBoundaryIndex)
      (x : Neck.StaticCap.standardCapWindow Dc),
      Neck.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ Neck.transitionEnd + 10 →
      (S b₀).window x = (H.event e).oldOutput u →
      ∃ u' : (H.event e).old, (∀ b, (H.event e).oldOutput u' ∉ (S b).window ''
          {y : Neck.StaticCap.standardCapWindow Dc | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∧
        ∃ γ : ℝ → (H.stage e.succ).Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
          γ 0 = (H.event e).oldOutput u ∧ γ 1 = (H.event e).oldOutput u' ∧
          MapsTo γ (Icc (0 : ℝ) 1) (interior (range (H.event e).oldOutput)) ∧
          riemannianCurveELength (H.event e).outputMetric γ 0 1 ≤
            ENNReal.ofReal (Cp / Real.sqrt (S b₀).neck.scale))
    (hshort' : ∀ (u w : (H.event e).old) (b₀ : (H.event e).RetainedBoundaryIndex)
      (x : Neck.StaticCap.standardCapWindow Dc),
      Neck.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ Neck.transitionEnd + 10 →
      (S b₀).window x = (H.event e).oldOutput u →
      ((∀ b, (H.event e).oldOutput w ∉ (S b).window ''
          {y : Neck.StaticCap.standardCapWindow Dc | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
        ∃ (b₁ : (H.event e).RetainedBoundaryIndex) (x' : Neck.StaticCap.standardCapWindow Dc),
          Neck.transitionEnd < ‖x'.val‖ ∧ ‖x'.val‖ ≤ Neck.transitionEnd + 10 ∧
          (S b₁).window x' = (H.event e).oldOutput w) →
      riemannianEDistOf (H.event e).outputMetric ((H.event e).oldOutput u)
          ((H.event e).oldOutput w) <
        ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale) →
      ∃ γ : ℝ → (H.stage e.succ).Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
        γ 0 = (H.event e).oldOutput u ∧ γ 1 = (H.event e).oldOutput w ∧
        MapsTo γ (Icc (0 : ℝ) 1) (interior (range (H.event e).oldOutput)) ∧
        riemannianCurveELength (H.event e).outputMetric γ 0 1 ≤
          ENNReal.ofReal Cs * riemannianEDistOf (H.event e).outputMetric
            ((H.event e).oldOutput u) ((H.event e).oldOutput w))
    {pm qm : (H.stage e.castSucc).Carrier} {pp qp : (H.stage e.succ).Carrier}
    (hp : (H.event e).RegularCrossing pm pp) (hq : (H.event e).RegularCrossing qm qp)
    (hpb : (∀ b, pp ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow Dc | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow Dc),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = pp)
    (hqb : (∀ b, qp ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow Dc | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow Dc),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = qp)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] H.time e.succ,
      riemannianEDistOf (H.stageMetric e.castSucc t) pm qm ≤
        ENNReal.ofReal (max (1 + 4 * (Cp / c)) Cs) *
          riemannianEDistOf (H.stageMetric e.succ (H.time e.succ)) pp qp + ENNReal.ofReal δ := by
  obtain ⟨u, -, hu1, hu2⟩ := hp
  obtain ⟨w, -, hw1, hw2⟩ := hq
  subst hu1 hw1 hu2 hw2
  have hD4 := (H.event e).oldTerminal_edist_le_mul_of_buffer_short S hOld hcanonical hε hD
    hCp hc hpush hshort' u w hpb hqb
  have hout : H.stageMetric e.succ (H.time e.succ) = (H.event e).outputMetric := by
    rw [H.stageMetric_initial, H.event_output]
  rw [hout]
  filter_upwards [terminal_edist_approx (H.event e).terminal ((H.event e).oldTerminal u)
    ((H.event e).oldTerminal w) hδ] with t ht
  rw [stageMetric_castSucc_apply]
  rw [(H.event e).oldTerminal_eq u, (H.event e).oldTerminal_eq w] at ht
  exact ht.trans (add_le_add hD4 le_rfl)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.surgery_no_shortcut_buffer_of_disj (H : EventData.ObservedHistory.{u}) (e : Fin H.eventCount)
    {fixed : Neck.StaticCap.StaticCapScaffold} {Dc εc : ℝ} {mc : ℕ}
    (S : ∀ b : (H.event e).RetainedBoundaryIndex,
      (H.event e).PresentedStaticCap fixed Dc mc εc b)
    (hOld : (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : εc ≤ 1 / 2)
    (hD : Neck.transitionEnd + 10 < Dc)
    (hdisj : ∀ b b' : (H.event e).RetainedBoundaryIndex, b ≠ b' →
      ∀ y z : Neck.StaticCap.standardCapWindow Dc, ‖z.val‖ ≤ Neck.transitionEnd + 10 →
        (S b).window y ≠ (S b').window z)
    {pm qm : (H.stage e.castSucc).Carrier} {pp qp : (H.stage e.succ).Carrier}
    (hp : (H.event e).RegularCrossing pm pp) (hq : (H.event e).RegularCrossing qm qp)
    (hpb : (∀ b, pp ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow Dc | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow Dc),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = pp)
    (hqb : (∀ b, qp ∉ (S b).window ''
        {y : Neck.StaticCap.standardCapWindow Dc | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow Dc),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (S b₀).window x = qp)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] H.time e.succ,
      riemannianEDistOf (H.stageMetric e.castSucc t) pm qm ≤
        ENNReal.ofReal (max (1 + 4 * (22 / min (1 / (2 * (Neck.transitionEnd + 11)))
          ((Dc - (Neck.transitionEnd + 10)) / (Neck.transitionEnd + 11) ^ 2)))
          (4 * (Neck.transitionEnd + 11) * (Neck.transitionEnd + 13))) *
          riemannianEDistOf (H.stageMetric e.succ (H.time e.succ)) pp qp + ENNReal.ofReal δ := by
  have hTE := Neck.transitionEnd_pos
  have hc : 0 < min (1 / (2 * (Neck.transitionEnd + 11)))
      ((Dc - (Neck.transitionEnd + 10)) / (Neck.transitionEnd + 11) ^ 2) :=
    lt_min (by positivity) (div_pos (by linarith) (by positivity))
  exact surgery_no_shortcut_buffer_short H e S hOld hcanonical hε hD (by norm_num) hc
    ((H.event e).hpush_of_disjoint_windows S hOld hcanonical hε hD hdisj)
    (hshort_of_collar_history H e S hOld hcanonical hε hD hdisj) hp hq hpb hqb hδ

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime
