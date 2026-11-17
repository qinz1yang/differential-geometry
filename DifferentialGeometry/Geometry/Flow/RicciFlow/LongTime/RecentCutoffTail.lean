module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RecentCutoffArith
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPrefixChain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem tail_records_bound
    {Hs : ℕ → ObservedHistory.{u}} {ps : ℕ → CutoffParameters}
    (recs : ∀ m (i : Fin (Hs m).eventCount), GeometricCutoffRecord (Hs m) i (ps m))
    (r : ℕ → ℝ) (hr_nonneg : ∀ m, 0 ≤ r m) (hr_anti : Antitone r)
    (hpref : ∀ m, (Hs m).IsPrefixOf (Hs (m + 1)))
    (hpres : ∀ m (i : Fin (Hs m).eventCount),
      HEq (recs (m + 1) (i.castLE (DifferentialGeometry.RicciFlow.Surgery.Topology.eventCount_le_of_isPrefixOf (hpref m)))).nominalRadius
        (recs m i).nominalRadius)
    (hrecent : ∀ k (i : Fin (Hs (k + 1)).eventCount),
      (Hs k).horizon < (Hs (k + 1)).time i.succ →
      ∀ h, (recs (k + 1) i).nominalRadius h ≤ (1 / ((k : ℝ) + 2)) * r (k + 1))
    (k m : ℕ) (hkm : k + 1 ≤ m) :
    ∀ i : Fin (Hs m).eventCount, (Hs k).horizon < (Hs m).time i.succ →
      ∀ h, (recs m i).nominalRadius h ≤ (1 / ((k : ℝ) + 2)) * r (k + 1) := by
  have ha : Antitone (fun k : ℕ => (1 / ((k : ℝ) + 2)) * r (k + 1)) := by
    intro m n hmn
    exact mul_le_mul (cutoffFactor_antitone hmn)
      (hr_anti (Nat.succ_le_succ hmn)) (hr_nonneg _) (by positivity)
  exact DifferentialGeometry.RicciFlow.Surgery.Topology.nominalRadius_le_of_prefixChain
    recs ha hpref hpres hrecent hkm

theorem neckRadius_band (ps : ℕ → CutoffParameters) (r : ℕ → ℝ)
    (hbefore : ∀ m t, t ≤ Surgery.PreparedSpatialChain.activation m →
      (ps (m + 1)).neckRadius t = (ps m).neckRadius t)
    (hafter : ∀ m t, Surgery.PreparedSpatialChain.activation m < t → (ps (m + 1)).neckRadius t = r (m + 1))
    (k m : ℕ) (hkm : k + 1 ≤ m) {t : ℝ}
    (hleft : Surgery.PreparedSpatialChain.activation k < t) (hright : t ≤ Surgery.PreparedSpatialChain.activation (k + 1)) :
    (ps m).neckRadius t = r (k + 1) := by
  induction m, hkm using Nat.le_induction with
  | base => exact hafter k t hleft
  | succ m hkm ih =>
    exact (hbefore m t (hright.trans (Surgery.PreparedSpatialChain.activation_strictMono.monotone hkm))).trans ih

theorem neckRadius_band_of_compat (q : CutoffParameters) (ps : ℕ → CutoffParameters)
    (r : ℕ → ℝ)
    (hbefore : ∀ m t, t ≤ Surgery.PreparedSpatialChain.activation m →
      (ps (m + 1)).neckRadius t = (ps m).neckRadius t)
    (hafter : ∀ m t, Surgery.PreparedSpatialChain.activation m < t → (ps (m + 1)).neckRadius t = r (m + 1))
    (hq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ), q.neckRadius t = (ps (n + 1)).neckRadius t)
    (k : ℕ) {t : ℝ} (hleft : Surgery.PreparedSpatialChain.activation k < t) (hright : t ≤ Surgery.PreparedSpatialChain.activation (k + 1)) :
    q.neckRadius t = r (k + 1) := by
  have hkt : (k : ℝ) < t := (nat_le_activation k).trans_lt hleft
  have hkceil : k ≤ Nat.ceil t := by exact_mod_cast hkt.le.trans (Nat.le_ceil t)
  have ht0 : 0 ≤ t := (Surgery.PreparedSpatialChain.activation_pos k).le.trans hleft.le
  rw [hq (Nat.ceil t) t ⟨ht0, Nat.le_ceil t⟩]
  exact neckRadius_band ps r hbefore hafter k (Nat.ceil t + 1)
    (Nat.succ_le_succ hkceil) hleft hright

end DifferentialGeometry.RicciFlow.LongTime
