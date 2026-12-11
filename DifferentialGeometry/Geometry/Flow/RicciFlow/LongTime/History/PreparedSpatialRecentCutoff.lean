module

public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.HistoryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RecentCutoffArith
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPrefixChain

public section

set_option autoImplicit false
noncomputable section

open Set
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain
universe u

private theorem nat_le_activation (n : ℕ) : (n : ℝ) ≤ activation n := by
  induction n with
  | zero => norm_num [activation]
  | succ n ih =>
    have hsmall : (5 / 6 : ℝ) ≤ activation n := by
      have hpow : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
      dsimp only [activation]
      nlinarith
    rw [activation_succ, Nat.cast_add, Nat.cast_one]
    linarith

private theorem horizon_lt_half_activation (n : ℕ) :
    Surgery.preparedSpatialHorizon n < activation n / 2 := by
  cases n with
  | zero => norm_num [Surgery.preparedSpatialHorizon, activation]
  | succ n =>
    have hp : (0 : ℝ) < 3 ^ n := pow_pos (by norm_num) n
    simp only [Surgery.preparedSpatialHorizon, activation, pow_succ]
    nlinarith

variable {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
  {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
  (S : PreparedSpatialChain pBase C P g)

theorem state_radius_antitone : Antitone (fun n => (S.state n).radius) :=
  antitone_nat_of_succ_le fun n => (S.successor n).radius_le

private theorem tail_records_bound (k m : ℕ) (hkm : k + 1 ≤ m) :
    ∀ i : Fin (S.state m).history.eventCount,
      Surgery.preparedSpatialHorizon k < (S.state m).history.time i.succ →
      ∀ h, ((S.state m).records i).nominalRadius h ≤
        (1 / ((k : ℝ) + 2)) * (S.state (k + 1)).radius := by
  induction m, hkm using Nat.le_induction with
  | base => exact (S.successor k).recent_records
  | succ m hkm ih =>
    intro i hafter
    by_cases hpast : (S.state (m + 1)).history.time i.succ ≤ (S.state m).history.horizon
    · exact DifferentialGeometry.RicciFlow.Surgery.Topology.nominalRadius_le_of_prefix (S.state m).records (S.state (m + 1)).records
        (S.successor m).initial_prefix.1 (S.successor m).count_le
        (fun j => ((S.successor m).records_preserved j).1) ih i hpast hafter
    · intro h
      have hnew := (S.successor m).recent_records i
        (by simpa only [(S.state m).horizon_eq] using lt_of_not_ge hpast) h
      have hkm' : k ≤ m := (Nat.le_succ k).trans hkm
      exact hnew.trans (mul_le_mul (LongTime.cutoffFactor_antitone hkm')
        (S.state_radius_antitone (Nat.succ_le_succ hkm'))
        (S.state (m + 1)).radius_pos.le (by positivity))

private theorem radius_eq_on_activation_band (k m : ℕ) (hkm : k + 1 ≤ m)
    {t : ℝ} (hleft : activation k < t) (hright : t ≤ activation (k + 1)) :
    (S.state m).parameters.neckRadius t = (S.state (k + 1)).radius := by
  induction m, hkm using Nat.le_induction with
  | base => exact (S.successor k).radius_after_activation t hleft
  | succ m hkm ih =>
    exact ((S.successor m).radius_before_activation t
      (hright.trans (activation_strictMono.monotone hkm))).trans ih

private theorem exists_activation_band (N : ℕ) (t : ℝ)
    (ht : activation (N + 1) ≤ t) :
    ∃ k : ℕ, N ≤ k ∧ activation k < t ∧ t ≤ activation (k + 1) := by
  simpa only [activation] using
    DifferentialGeometry.Analysis.Order.exists_geometric_band_ge
      (r := 3) (c := 5 / 6) (N := N) (by norm_num) (by norm_num) ht

theorem recent_cutoff_decay :
    let q := CutoffParameters.diagonal (fun n => (S.observation n).parameters)
    ∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
      ∀ t : ℝ, T ≤ t → ∀ n : ℕ, t ≤ (n : ℝ) →
      ∀ i : Fin (S.observation n).history.eventCount,
        (S.observation n).history.time i.succ ∈ Icc (t / 2) t →
        ∀ h, ((S.observation n).records i).nominalRadius h ≤ η * q.neckRadius t := by
  dsimp only
  intro η hη
  let N : ℕ := Nat.ceil η⁻¹
  have hfactor : 1 / ((N : ℝ) + 2) ≤ η := by
    apply (div_le_iff₀ (by positivity : 0 < (N : ℝ) + 2)).mpr
    have hm := mul_le_mul_of_nonneg_left (Nat.le_ceil η⁻¹) hη.le
    rw [mul_inv_cancel₀ (ne_of_gt hη)] at hm
    change 1 ≤ η * ((N : ℝ) + 2)
    dsimp only [N]
    nlinarith
  refine ⟨activation (N + 1), activation_pos _, ?_⟩
  intro t ht n htn i hi
  obtain ⟨k, hNk, hleft, hright⟩ := exists_activation_band N t ht
  have hkt : (k : ℝ) < t := (nat_le_activation k).trans_lt hleft
  have hkn : k ≤ n := by exact_mod_cast hkt.le.trans htn
  have hkceil : k ≤ Nat.ceil t := by
    exact_mod_cast hkt.le.trans (Nat.le_ceil t)
  have hq : (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius t =
      (S.state (k + 1)).radius := by
    change (S.state (Nat.ceil t + 1)).parameters.neckRadius t = _
    exact S.radius_eq_on_activation_band k (Nat.ceil t + 1)
      (Nat.succ_le_succ hkceil) hleft hright
  have hafter : Surgery.preparedSpatialHorizon k < (S.observation n).history.time i.succ := by
    have hhalf : activation k / 2 < t / 2 := by linarith
    exact ((horizon_lt_half_activation k).trans hhalf).trans_le hi.1
  let H := (S.state (n + 1)).history
  let a := S.observationTime n
  let j : Fin H.eventCount :=
    Fin.castLE (Nat.le_of_lt_succ (H.toHistory.activeStage a).isLt) i
  have htime : (S.observation n).history.time i.succ = H.time j.succ :=
    EventData.ObservedHistory.restrict_time_apply H.toHistory a i.succ
  have hfull := S.tail_records_bound k (n + 1) (Nat.succ_le_succ hkn) j
    (by rw [← htime]; exact hafter)
  have hrecord : ∀ h, ((S.observation n).records i).nominalRadius h ≤
      (1 / ((k : ℝ) + 2)) * (S.state (k + 1)).radius := hfull
  intro h
  rw [hq]
  exact (hrecord h).trans (mul_le_mul_of_nonneg_right
    ((LongTime.cutoffFactor_antitone hNk).trans hfactor) (S.state (k + 1)).radius_pos.le)

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain
