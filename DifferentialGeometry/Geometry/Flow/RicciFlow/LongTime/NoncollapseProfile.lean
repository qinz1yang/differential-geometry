module

public import DifferentialGeometry.Analysis.Order.CommonProfile
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgerySupplies
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsePrefix.Basic

public section

set_option autoImplicit false


open Set
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem noncollapsedBefore_kappa_mono {H : RetainedCoreHistory.{u}} {κ κ' ρ t₀ : ℝ}
    (hκ : κ' ≤ κ) (h : H.NoncollapsedBefore κ ρ t₀) : H.NoncollapsedBefore κ' ρ t₀ :=
  fun t p r ht hr hball =>
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hκ) le_rfl).trans (h t p r ht hr hball)

theorem history_isPrefixOf_succ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (n : ℕ) :
    (T.history n).toHistory.IsPrefixOf (T.history (n + 1)).toHistory := by
  have hle : (T.history n).horizon ≤ (T.history (n + 1)).horizon := by
    rw [T.horizon_eq, T.horizon_eq]
    exact_mod_cast Nat.le_succ n
  refine ⟨hle, ?_⟩
  have ha : (⟨(T.history n).toHistory.horizon, (T.history n).toHistory.horizon_nonneg, hle⟩ :
      Icc (0 : ℝ) (T.history (n + 1)).toHistory.horizon) =
      ⟨(n : ℝ), Nat.cast_nonneg n, by
        change (n : ℝ) ≤ (T.history (n + 1)).horizon
        rw [T.horizon_eq]
        exact_mod_cast Nat.le_succ n⟩ :=
    Subtype.ext (T.horizon_eq n)
  rw [ha]
  exact T.successor n

theorem history_isPrefixOf {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) {m n : ℕ} (hmn : m ≤ n) :
    (T.history m).toHistory.IsPrefixOf (T.history n).toHistory := by
  induction n, hmn using Nat.le_induction with
  | base => exact EventData.ObservedHistory.IsPrefixOf.refl _
  | succ n _ ih => exact ih.trans (history_isPrefixOf_succ T n)

theorem exists_noncollapse_profile_of_levels {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (κ : ℕ → ℝ) (ρ : ℝ)
    (hnc : ∀ n : ℕ, 0 < κ n ∧ (T.history n).NoncollapsedBefore (κ n) ρ n) :
    ∃ κ' : ℝ → ℝ, (∀ t : ℝ, 0 < κ' t) ∧ Antitone κ' ∧
      ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (T.history n).NoncollapsedBefore (κ' t) ρ t := by
  have hpos : ∀ n, 0 < κ n := fun n => (hnc n).1
  refine ⟨DifferentialGeometry.Analysis.Order.commonProfile κ, DifferentialGeometry.Analysis.Order.commonProfile_pos hpos,
    DifferentialGeometry.Analysis.Order.commonProfile_antitone κ, ?_⟩
  intro n t ht
  have hκ : DifferentialGeometry.Analysis.Order.commonProfile κ t ≤ κ (Nat.ceil t) :=
    (DifferentialGeometry.Analysis.Order.commonProfile_lt_budget hpos t (Nat.ceil t)
      (Nat.ceil_le_floor_add_one t)).le
  have hsmall : (T.history (Nat.ceil t)).NoncollapsedBefore
      (DifferentialGeometry.Analysis.Order.commonProfile κ t) ρ t :=
    noncollapsedBefore_kappa_mono hκ
      ((T.history (Nat.ceil t)).noncollapsedBefore_mono (Nat.le_ceil t) (hnc (Nat.ceil t)).2)
  exact DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.noncollapsedBefore_of_isPrefixOf
    (history_isPrefixOf T (Nat.ceil_le.mpr ht.2))
    (by rw [T.horizon_eq]; exact Nat.le_ceil t) hsmall

theorem noncollapseSupply_of_levels {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (κ : ℕ → ℝ) (ε : ℝ)
    (hnc : ∀ n : ℕ, 0 < κ n ∧ (F.tower.history n).NoncollapsedBefore (κ n) ε n) :
    ∃ κ' : ℝ → ℝ, NoncollapseSupply F κ' ε ∧ (∀ t : ℝ, 0 < κ' t) ∧ Antitone κ' ∧
      ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F.tower.history n).NoncollapsedBefore (κ' t) ε t := by
  obtain ⟨κ', hκ, hanti, hall⟩ := exists_noncollapse_profile_of_levels F.tower κ ε hnc
  refine ⟨κ', ⟨fun t _ => hκ t, fun s _ t _ hst => hanti hst, fun n => ?_⟩, hκ, hanti, hall⟩
  exact hall n (n : ℝ) ⟨Nat.cast_nonneg n, le_rfl⟩

theorem noncollapseSupply_iff_levels {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε : ℝ} :
    (∃ κ : ℝ → ℝ, NoncollapseSupply F κ ε) ↔
      ∀ n : ℕ, ∃ k : ℝ, 0 < k ∧ (F.tower.history n).NoncollapsedBefore k ε n := by
  constructor
  · rintro ⟨κ, hpos, _, hnc⟩ n
    exact ⟨κ n, hpos n (Nat.cast_nonneg n), hnc n⟩
  · intro h
    choose κ hκ using h
    obtain ⟨κ', hS6, -⟩ := noncollapseSupply_of_levels F κ ε hκ
    exact ⟨κ', hS6⟩

end DifferentialGeometry.RicciFlow.LongTime
