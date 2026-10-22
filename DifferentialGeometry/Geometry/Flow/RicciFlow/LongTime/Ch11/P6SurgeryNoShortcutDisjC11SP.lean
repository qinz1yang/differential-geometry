import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CapPushC11SP
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CollarShortCurveC11SP

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open private terminal_distance_le_of_interior_curve edist_le_elength from
  DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventCapNoShortcut

universe u

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ}

theorem oldTerminal_edist_le_mul_of_buffer_short_C11SP (E : MetricCutCapEvent P Q a s)
    {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : ε ≤ 1 / 2)
    (hD : StandardCap.transitionEnd + 10 < D)
    {Cp c Cs : ℝ} (hCp : 0 ≤ Cp) (hc : 0 < c)
    (hpush : ∀ (u : E.old) (b₀ : E.RetainedBoundaryIndex) (x : standardCapWindow D),
      StandardCap.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ StandardCap.transitionEnd + 10 →
      (S b₀).window x = E.oldOutput u →
      ∃ u' : E.old, (∀ b, E.oldOutput u' ∉ (S b).window ''
          {y : standardCapWindow D | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∧
        ∃ γ : ℝ → Q.Carrier, ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ γ ∧
          γ 0 = E.oldOutput u ∧ γ 1 = E.oldOutput u' ∧
          MapsTo γ (Icc (0 : ℝ) 1) (interior (range E.oldOutput)) ∧
          riemannianCurveELength E.outputMetric γ 0 1 ≤
            ENNReal.ofReal (Cp / Real.sqrt (S b₀).neck.scale))
    (hshort' : ∀ (u w : E.old) (b₀ : E.RetainedBoundaryIndex) (x : standardCapWindow D),
      StandardCap.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ StandardCap.transitionEnd + 10 →
      (S b₀).window x = E.oldOutput u →
      ((∀ b, E.oldOutput w ∉ (S b).window ''
          {y : standardCapWindow D | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
        ∃ (b₁ : E.RetainedBoundaryIndex) (x' : standardCapWindow D),
          StandardCap.transitionEnd < ‖x'.val‖ ∧ ‖x'.val‖ ≤ StandardCap.transitionEnd + 10 ∧
          (S b₁).window x' = E.oldOutput w) →
      riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w) <
        ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale) →
      ∃ γ : ℝ → Q.Carrier, ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ γ ∧
        γ 0 = E.oldOutput u ∧ γ 1 = E.oldOutput w ∧
        MapsTo γ (Icc (0 : ℝ) 1) (interior (range E.oldOutput)) ∧
        riemannianCurveELength E.outputMetric γ 0 1 ≤
          ENNReal.ofReal Cs * riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w))
    (u w : E.old)
    (hu : (∀ b, E.oldOutput u ∉ (S b).window ''
        {y : standardCapWindow D | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
      ∃ (b₀ : E.RetainedBoundaryIndex) (x : standardCapWindow D),
        StandardCap.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        (S b₀).window x = E.oldOutput u)
    (hw : (∀ b, E.oldOutput w ∉ (S b).window ''
        {y : standardCapWindow D | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
      ∃ (b₀ : E.RetainedBoundaryIndex) (x : standardCapWindow D),
        StandardCap.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ StandardCap.transitionEnd + 10 ∧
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
  by_cases hnear : (∃ (b₀ : E.RetainedBoundaryIndex) (x : standardCapWindow D),
      StandardCap.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ StandardCap.transitionEnd + 10 ∧
      (S b₀).window x = E.oldOutput u ∧
      dout < ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale)) ∨
    (∃ (b₀ : E.RetainedBoundaryIndex) (x : standardCapWindow D),
      StandardCap.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ StandardCap.transitionEnd + 10 ∧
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
        rw [DifferentialGeometry.Toponogov.riemannianEDistOf_comm]
        exact hlt
      obtain ⟨γ, hγ, hγ0, hγ1, hmap, hlen⟩ := hshort' w u b₀ x hx1 hx2 hxw hu hlt'
      have h := (terminal_distance_le_of_interior_curve E w u γ hγ hγ0 hγ1 hmap).trans hlen
      rw [DifferentialGeometry.Toponogov.riemannianEDistOf_comm E.terminal.metric,
        DifferentialGeometry.Toponogov.riemannianEDistOf_comm E.outputMetric] at h
      exact h.trans (mul_le_mul' hCsCb le_rfl)
  simp only [not_or, not_exists, not_and, not_lt] at hnear
  obtain ⟨hfarU, hfarW⟩ := hnear
  set Dr : ℝ := dout.toReal with hDr
  have hDr0 : 0 ≤ Dr := ENNReal.toReal_nonneg
  have hdoutDr : dout = ENNReal.ofReal Dr := (ENNReal.ofReal_toReal htop).symm
  obtain ⟨u', Lu, hLu0, hprotU, htermU, houtU, hLuform⟩ :=
    exists_protected_push_C11SP E S hCp hpush u hu
  obtain ⟨w', Lw, hLw0, hprotW, htermW, houtW, hLwform⟩ :=
    exists_protected_push_C11SP E S hCp hpush w hw
  have hLu : Lu ≤ Cp / c * Dr := by
    rcases hLuform with h0 | ⟨b₀, x, hx1, hx2, hxu, hLeq⟩
    · rw [h0]
      exact mul_nonneg (div_nonneg hCp hc.le) hDr0
    · refine push_length_le_C11SP hc hCp (Or.inr hLeq) hDr0 (fun _ => ?_)
      have h := hfarU b₀ x hx1 hx2 hxu
      rw [hdoutDr] at h
      exact (ENNReal.ofReal_le_ofReal_iff hDr0).mp h
  have hLw : Lw ≤ Cp / c * Dr := by
    rcases hLwform with h0 | ⟨b₀, x, hx1, hx2, hxw, hLeq⟩
    · rw [h0]
      exact mul_nonneg (div_nonneg hCp hc.le) hDr0
    · refine push_length_le_C11SP hc hCp (Or.inr hLeq) hDr0 (fun _ => ?_)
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
          DifferentialGeometry.Toponogov.riemannianEDistOf_triangle _ _ _ _
      _ ≤ riemannianEDistOf E.outputMetric (E.oldOutput u') (E.oldOutput u) +
            (riemannianEDistOf E.outputMetric (E.oldOutput u) (E.oldOutput w) +
              riemannianEDistOf E.outputMetric (E.oldOutput w) (E.oldOutput w')) :=
          add_le_add le_rfl (DifferentialGeometry.Toponogov.riemannianEDistOf_triangle _ _ _ _)
      _ ≤ ENNReal.ofReal Lu + (ENNReal.ofReal Dr + ENNReal.ofReal Lw) := by
          refine add_le_add ?_ (add_le_add hdoutDr.le houtW)
          rw [DifferentialGeometry.Toponogov.riemannianEDistOf_comm]
          exact houtU
      _ = ENNReal.ofReal (Lu + Dr + Lw) := by
          rw [← ENNReal.ofReal_add hDr0 hLw0, ← ENNReal.ofReal_add hLu0 (add_nonneg hDr0 hLw0),
            add_assoc]
  have hterm : riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal w) ≤
      ENNReal.ofReal (Lu + (Lu + Dr + Lw) + Lw) := by
    calc riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal w)
        ≤ riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal u') +
            riemannianEDistOf E.terminal.metric (E.oldTerminal u') (E.oldTerminal w) :=
          DifferentialGeometry.Toponogov.riemannianEDistOf_triangle _ _ _ _
      _ ≤ riemannianEDistOf E.terminal.metric (E.oldTerminal u) (E.oldTerminal u') +
            (riemannianEDistOf E.terminal.metric (E.oldTerminal u') (E.oldTerminal w') +
              riemannianEDistOf E.terminal.metric (E.oldTerminal w') (E.oldTerminal w)) :=
          add_le_add le_rfl (DifferentialGeometry.Toponogov.riemannianEDistOf_triangle _ _ _ _)
      _ ≤ ENNReal.ofReal Lu + (ENNReal.ofReal (Lu + Dr + Lw) + ENNReal.ofReal Lw) := by
          refine add_le_add htermU (add_le_add (hmid.trans hout') ?_)
          rw [DifferentialGeometry.Toponogov.riemannianEDistOf_comm]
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

theorem surgery_no_shortcut_buffer_short_C11SP (H : ObservedHistory.{u}) (e : Fin H.eventCount)
    {fixed : StaticCapScaffold} {Dc εc : ℝ} {mc : ℕ}
    (S : ∀ b : (H.event e).RetainedBoundaryIndex,
      (H.event e).PresentedStaticCap fixed Dc mc εc b)
    (hOld : (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : εc ≤ 1 / 2)
    (hD : StandardCap.transitionEnd + 10 < Dc)
    {Cp c Cs : ℝ} (hCp : 0 ≤ Cp) (hc : 0 < c)
    (hpush : ∀ (u : (H.event e).old) (b₀ : (H.event e).RetainedBoundaryIndex)
      (x : standardCapWindow Dc),
      StandardCap.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ StandardCap.transitionEnd + 10 →
      (S b₀).window x = (H.event e).oldOutput u →
      ∃ u' : (H.event e).old, (∀ b, (H.event e).oldOutput u' ∉ (S b).window ''
          {y : standardCapWindow Dc | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∧
        ∃ γ : ℝ → (H.stage e.succ).Carrier, ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ γ ∧
          γ 0 = (H.event e).oldOutput u ∧ γ 1 = (H.event e).oldOutput u' ∧
          MapsTo γ (Icc (0 : ℝ) 1) (interior (range (H.event e).oldOutput)) ∧
          riemannianCurveELength (H.event e).outputMetric γ 0 1 ≤
            ENNReal.ofReal (Cp / Real.sqrt (S b₀).neck.scale))
    (hshort' : ∀ (u w : (H.event e).old) (b₀ : (H.event e).RetainedBoundaryIndex)
      (x : standardCapWindow Dc),
      StandardCap.transitionEnd < ‖x.val‖ → ‖x.val‖ ≤ StandardCap.transitionEnd + 10 →
      (S b₀).window x = (H.event e).oldOutput u →
      ((∀ b, (H.event e).oldOutput w ∉ (S b).window ''
          {y : standardCapWindow Dc | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
        ∃ (b₁ : (H.event e).RetainedBoundaryIndex) (x' : standardCapWindow Dc),
          StandardCap.transitionEnd < ‖x'.val‖ ∧ ‖x'.val‖ ≤ StandardCap.transitionEnd + 10 ∧
          (S b₁).window x' = (H.event e).oldOutput w) →
      riemannianEDistOf (H.event e).outputMetric ((H.event e).oldOutput u)
          ((H.event e).oldOutput w) <
        ENNReal.ofReal (c / Real.sqrt (S b₀).neck.scale) →
      ∃ γ : ℝ → (H.stage e.succ).Carrier, ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ γ ∧
        γ 0 = (H.event e).oldOutput u ∧ γ 1 = (H.event e).oldOutput w ∧
        MapsTo γ (Icc (0 : ℝ) 1) (interior (range (H.event e).oldOutput)) ∧
        riemannianCurveELength (H.event e).outputMetric γ 0 1 ≤
          ENNReal.ofReal Cs * riemannianEDistOf (H.event e).outputMetric
            ((H.event e).oldOutput u) ((H.event e).oldOutput w))
    {pm qm : (H.stage e.castSucc).Carrier} {pp qp : (H.stage e.succ).Carrier}
    (hp : (H.event e).RegularCrossing pm pp) (hq : (H.event e).RegularCrossing qm qp)
    (hpb : (∀ b, pp ∉ (S b).window ''
        {y : standardCapWindow Dc | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : standardCapWindow Dc),
        StandardCap.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        (S b₀).window x = pp)
    (hqb : (∀ b, qp ∉ (S b).window ''
        {y : standardCapWindow Dc | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : standardCapWindow Dc),
        StandardCap.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        (S b₀).window x = qp)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] H.time e.succ,
      riemannianEDistOf (H.stageMetric e.castSucc t) pm qm ≤
        ENNReal.ofReal (max (1 + 4 * (Cp / c)) Cs) *
          riemannianEDistOf (H.stageMetric e.succ (H.time e.succ)) pp qp + ENNReal.ofReal δ := by
  obtain ⟨u, -, hu1, hu2⟩ := hp
  obtain ⟨w, -, hw1, hw2⟩ := hq
  subst hu1 hw1 hu2 hw2
  have hD4 := (H.event e).oldTerminal_edist_le_mul_of_buffer_short_C11SP S hOld hcanonical hε hD
    hCp hc hpush hshort' u w hpb hqb
  have hout : H.stageMetric e.succ (H.time e.succ) = (H.event e).outputMetric := by
    rw [H.stageMetric_initial, H.event_output]
  rw [hout]
  filter_upwards [terminal_edist_approx_C11D (H.event e).terminal ((H.event e).oldTerminal u)
    ((H.event e).oldTerminal w) hδ] with t ht
  rw [stageMetric_castSucc_apply]
  rw [(H.event e).oldTerminal_eq u, (H.event e).oldTerminal_eq w] at ht
  exact ht.trans (add_le_add hD4 le_rfl)

theorem surgery_no_shortcut_buffer_of_disj_C11SP (H : ObservedHistory.{u}) (e : Fin H.eventCount)
    {fixed : StaticCapScaffold} {Dc εc : ℝ} {mc : ℕ}
    (S : ∀ b : (H.event e).RetainedBoundaryIndex,
      (H.event e).PresentedStaticCap fixed Dc mc εc b)
    (hOld : (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : εc ≤ 1 / 2)
    (hD : StandardCap.transitionEnd + 10 < Dc)
    (hdisj : ∀ b b' : (H.event e).RetainedBoundaryIndex, b ≠ b' →
      ∀ y z : standardCapWindow Dc, ‖z.val‖ ≤ StandardCap.transitionEnd + 10 →
        (S b).window y ≠ (S b').window z)
    {pm qm : (H.stage e.castSucc).Carrier} {pp qp : (H.stage e.succ).Carrier}
    (hp : (H.event e).RegularCrossing pm pp) (hq : (H.event e).RegularCrossing qm qp)
    (hpb : (∀ b, pp ∉ (S b).window ''
        {y : standardCapWindow Dc | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : standardCapWindow Dc),
        StandardCap.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        (S b₀).window x = pp)
    (hqb : (∀ b, qp ∉ (S b).window ''
        {y : standardCapWindow Dc | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : standardCapWindow Dc),
        StandardCap.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        (S b₀).window x = qp)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] H.time e.succ,
      riemannianEDistOf (H.stageMetric e.castSucc t) pm qm ≤
        ENNReal.ofReal (max (1 + 4 * (22 / min (1 / (2 * (StandardCap.transitionEnd + 11)))
          ((Dc - (StandardCap.transitionEnd + 10)) / (StandardCap.transitionEnd + 11) ^ 2)))
          (4 * (StandardCap.transitionEnd + 11) * (StandardCap.transitionEnd + 13))) *
          riemannianEDistOf (H.stageMetric e.succ (H.time e.succ)) pp qp + ENNReal.ofReal δ := by
  have hTE := StandardCap.transitionEnd_pos
  have hc : 0 < min (1 / (2 * (StandardCap.transitionEnd + 11)))
      ((Dc - (StandardCap.transitionEnd + 10)) / (StandardCap.transitionEnd + 11) ^ 2) :=
    lt_min (by positivity) (div_pos (by linarith) (by positivity))
  exact surgery_no_shortcut_buffer_short_C11SP H e S hOld hcanonical hε hD (by norm_num) hc
    ((H.event e).hpush_of_disjoint_windows_C11SP S hOld hcanonical hε hD hdisj)
    (hshort_of_collar_history_C11SP H e S hOld hcanonical hε hD hdisj) hp hq hpb hqb hδ

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
