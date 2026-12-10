module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.Protection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncollapsedCanonicalHypothesesDefs

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_late_cutoff_records_of_linked_supply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q₀ : CutoffParameters}
    (hP5 : LateLinkedRecordsSupply F q₀) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (T₀ : ℝ) (q : ℕ → CutoffParameters)
      (records : ∀ n (e : Fin (F.tower.history n).eventCount),
        T₀ ≤ (F.tower.history n).time e.succ →
        GeometricCutoffRecord (F.tower.history n).toHistory e (q n)),
      (∀ n e (he : T₀ ≤ (F.tower.history n).time e.succ) b,
        ((records n e he).static b).hasCanonicalWindow) ∧
      (∀ n, (q n).modelAccuracy ≤ 1 / 2) ∧ (∀ n, (q n).modelAccuracy ≤ ε₀) ∧
      (∀ n, 2 ≤ (q n).modelOrder) ∧
      (∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (q n).modelRadius) ∧
      ∀ n, (q n).delta = q₀.delta ∧ (q n).neckRadius = q₀.neckRadius ∧
        (q n).recenterConstant = q₀.recenterConstant := by
  obtain ⟨T, hT⟩ := hP5 (DifferentialGeometry.Geometry.Neck.transitionEnd + 11) (min (1 / 2) ε₀) 2
    (lt_min (by norm_num) hε₀)
  choose q hq using hT
  choose records hrec using fun n => (hq n).2.2.2.2.2.2.2
  refine ⟨T, q, records, fun n e he b => linkedCanonicalWindow_hasCanonicalWindow _
    (hrec n e he b), fun n => (hq n).2.2.2.2.2.1.trans (min_le_left _ _),
    fun n => (hq n).2.2.2.2.2.1.trans (min_le_right _ _), fun n => (hq n).2.2.2.2.2.2.1,
    fun n => ?_, fun n => ⟨(hq n).1, (hq n).2.1, (hq n).2.2.2.1⟩⟩
  linarith [(hq n).2.2.2.2.1]

theorem lateCutoffRecords_of_native {Hs : ℕ → EventData.ObservedHistory.{u}}
    (N : CanonicalCurvatureHypotheses Hs) (T₀ : ℕ → ℝ) :
    ∃ records : ∀ n (e : Fin (Hs n).eventCount), T₀ n ≤ (Hs n).time e.succ →
        GeometricCutoffRecord (Hs n) e N.params,
      (∀ n e (he : T₀ n ≤ (Hs n).time e.succ) b,
        ((records n e he).static b).hasCanonicalWindow) ∧
      ∀ n (e : Fin (Hs n).eventCount), T₀ n ≤ (Hs n).time e.succ →
        ((Hs n).event e).old = ((Hs n).event e).transition.trace.retainedCore :=
  ⟨fun n e _ => N.records n e, fun n e _ b => N.canonical_windows n e b,
    fun n e _ => (N.records n e).old_eq_retained⟩

theorem hT₀_of_late {Hs : ℕ → EventData.ObservedHistory.{u}} (s : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (R : ℕ → ℝ) (T₀ : ℝ) (hs : Tendsto (fun n => (s n : ℝ)) atTop atTop)
    (hR1 : ∀ᶠ n in atTop, 1 ≤ R n) :
    ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀ ≤ (s n : ℝ) - T / R n := by
  intro T hT
  filter_upwards [hs.eventually_ge_atTop (T₀ + T), hR1] with n h1 h2
  have h3 : T / R n ≤ T := div_le_self hT.le h2
  linarith

theorem hlate_of_late {Hs : ℕ → EventData.ObservedHistory.{u}} (s : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (R : ℕ → ℝ) (hs : Tendsto (fun n => (s n : ℝ)) atTop atTop)
    (hR1 : ∀ᶠ n in atTop, 1 ≤ R n) :
    ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, 1 ≤ R n * ((s n : ℝ) - T / R n) := by
  intro T hT
  filter_upwards [hs.eventually_ge_atTop (1 + T), hR1] with n h1 h2
  have hR0 : 0 < R n := by linarith
  have h3 : R n * (T / R n) = T := by field_simp
  rw [mul_sub, h3]
  nlinarith

theorem tendsto_s_of_seed {Hs : ℕ → EventData.ObservedHistory.{u}}
    (t s aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (r : ℕ → ℝ)
    (hlate : Tendsto (fun n => (t n : ℝ)) atTop atTop) (htime : ∀ n, 2 * r n ^ 2 < (t n : ℝ))
    (hclock : ∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2) (has : ∀ n, aSeed n ≤ s n) :
    Tendsto (fun n => (s n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (hlate.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h1 : (aSeed n : ℝ) ≤ s n := has n
  have h2 := htime n
  have h3 := hclock n
  linarith

theorem hscale_of_neckRadius {H : EventData.ObservedHistory.{u}} {q : CutoffParameters} {T₀ M : ℝ}
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → GeometricCutoffRecord H e q)
    (hΛδ : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ →
      q.recenterConstant * q.delta (H.time e.succ) ≤ 1 / 2)
    (hρ : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ →
      4 * M * q.neckRadius (H.time e.succ) ^ 2 ≤ 1) :
    ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b,
      2 * M < ((records e he).static b).neck.scale := by
  intro e he b
  have h := (records e he).inv_two_mul_sq_lt_static_scale (hΛδ e he) b
  have hρpos := q.neckRadius_pos _ (H.time_nonneg e.succ)
  have h2 : 2 * M ≤ (2 * q.neckRadius (H.time e.succ) ^ 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith [hρ e he]
  linarith

end DifferentialGeometry.RicciFlow.LongTime
