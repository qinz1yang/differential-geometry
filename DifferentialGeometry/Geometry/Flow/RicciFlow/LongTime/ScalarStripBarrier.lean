module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryPathAlgebra
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeeds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfSupplies
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapScalarExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.VolumeComparison DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hStrip {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hprof : Hp.parameters.modelAccuracy ≤ (DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose ∧
      2 ≤ Hp.parameters.modelOrder ∧ StandardCap.transitionEnd + 1 ≤ Hp.parameters.modelRadius) :
    ∀ B : ℝ, 0 < B → ∃ C₀ b₂ T₂ : ℝ, 1 ≤ C₀ ∧ 0 < b₂ ∧ 0 < T₂ ∧
      ∀ s : RegularSlice F.observation, let N := sliceTowerHistory s;
      ∀ (u : Icc (0 : ℝ) N.horizon), T₂ ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
      ∀ (r : ℝ), 0 < r → r ≤ b₂ * Real.sqrt u →
      ∀ (a ae : Icc (0 : ℝ) N.horizon), a ≤ u → (u : ℝ) - 2 * r ^ 2 ≤ ae → ae ≤ a →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc (ae : ℝ) a →
          ∀ h, C₀ * (Hp.records m i).nominalRadius h ≤ r) →
        ∀ (i : Fin N.eventCount) (_hf : N.activeStage ae ≤ i.castSucc)
          (_hl : i.succ ≤ N.activeStage a) (U : Set (N.stage i.succ).Carrier),
          IsPreconnected U →
          (∀ y ∈ U, metricScalarAt (N.event i).outputMetric y ≤ 9 * B / r ^ 2) →
          ∀ (x : (N.event i).incoming.terminalRegularOpen) (y : (N.stage i.succ).Carrier),
            y ∈ U → (N.event i).RegularCrossing x.val y →
            U ⊆ interior (range (N.event i).oldOutput) := by
  intro B hB
  obtain ⟨Trc, hrc⟩ := DifferentialGeometry.RicciFlow.LongTime.hrc_of_decay Hp hdec
  have hscale := (DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose_spec.2 Hp hprof
  have hT1 : (1 : ℝ) ≤ max Trc 1 := le_max_right _ _
  refine ⟨18 * B + 2, 1 / 2, 2 * max Trc 1, by linarith, by norm_num, by positivity, ?_⟩
  intro s N u hTu _hus r hr hrb a ae _hau hue hea hnom i hf hl U _hpre hUR _x _y _hy _hcr
  have hC₀ : (0 : ℝ) < 18 * B + 2 := by linarith
  have hae : (ae : ℝ) ≤ N.time i.succ :=
    (time_lt_of_activeStage_lt N ae i.succ (hf.trans_lt i.castSucc_lt_succ)).le
  have het : N.time i.succ ≤ (a : ℝ) :=
    (N.time_strictMono.monotone hl).trans (N.activeStage_time_le a)
  have hwin : N.time i.succ ∈ Icc (ae : ℝ) a := ⟨hae, het⟩
  have hu0 : (0 : ℝ) ≤ u := u.2.1
  have hr2 : r ^ 2 ≤ u / 4 := by
    have h1 : r ^ 2 ≤ (1 / 2 * Real.sqrt u) ^ 2 := pow_le_pow_left₀ hr.le hrb 2
    rw [mul_pow, Real.sq_sqrt hu0] at h1
    linarith
  have hTrc : Trc ≤ N.time i.succ := by
    have h1 : Trc ≤ max Trc 1 := le_max_left _ _
    have h2a : max Trc 1 ≤ (u : ℝ) / 2 := by linarith [hTu]
    have h2b : (u : ℝ) / 2 ≤ (u : ℝ) - 2 * r ^ 2 := by linarith [hr2]
    have h2 : max Trc 1 ≤ (ae : ℝ) := h2a.trans (h2b.trans hue)
    exact h1.trans (h2.trans hae)
  have hrc' := hrc (sliceTowerIndex s) i hTrc
  have hlt : 9 * B / r ^ 2 < (18 * B + 2) ^ 2 / (4 * r ^ 2) := by
    have hrr : 0 < r ^ 2 := by positivity
    rw [div_lt_div_iff₀ hrr (by positivity)]
    have key : 36 * B < (18 * B + 2) ^ 2 := by nlinarith [hB, sq_nonneg (18 * B)]
    calc 9 * B * (4 * r ^ 2) = 36 * B * r ^ 2 := by ring
      _ < (18 * B + 2) ^ 2 * r ^ 2 := mul_lt_mul_of_pos_right key hrr
  have hopen : IsOpen {q : (N.stage i.succ).Carrier |
      metricScalarAt (N.event i).outputMetric q < (18 * B + 2) ^ 2 / (4 * r ^ 2)} :=
    isOpen_lt (metricScalar_smooth _).continuous continuous_const
  have hsub : {q : (N.stage i.succ).Carrier |
      metricScalarAt (N.event i).outputMetric q < (18 * B + 2) ^ 2 / (4 * r ^ 2)} ⊆
      range (N.event i).oldOutput := by
    intro q hq
    obtain ⟨p', hcross⟩ := exists_regularCrossing_of_scalar_lt
      (Hp.records (sliceTowerIndex s) i) hC₀ hr (hscale (sliceTowerIndex s) i) hrc'
      (hnom (sliceTowerIndex s) i hwin) q hq
    obtain ⟨x, -, -, hx⟩ := hcross
    exact ⟨x, hx⟩
  intro z hz
  exact interior_maximal hsub hopen (lt_of_le_of_lt (hUR z hz) hlt)

end DifferentialGeometry.RicciFlow.LongTime
