import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncollapseProfile
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularObservationNoncollapse
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.RegularObservationNoncollapse

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_level_noncollapse_of_families (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ εbar : ℝ, 0 < εbar ∧ ∀ ε Λ : ℝ, 0 < ε → ε < 1 / 11 → ε ≤ εbar → 0 < Λ →
    ∃ (δmax ρmax εcap Dcap : ℕ → ℝ) (mcap : ℕ → ℕ) (κ : ℕ → ℝ),
      (∀ n, 0 < δmax n ∧ 0 < ρmax n ∧ 0 < εcap n ∧ 0 < Dcap n ∧ 0 < κ n) ∧
      ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g,
        (∀ n : ℕ, ∃ (p₀ : CutoffParameters) (δb ρb : ℝ) (p : CutoffParameters)
          (records : ∀ i, GeometricCutoffRecord (F.tower.history n).toHistory i p),
          p₀.modelAccuracy ≤ εcap n ∧ Dcap n ≤ p₀.modelRadius ∧ mcap n ≤ p₀.modelOrder ∧
          δb ≤ δmax n ∧ ρb ≤ ρmax n ∧ p₀.recenterConstant ≤ Λ ∧
          (F.tower.history n).IsCanonicalCutoffRecordFamily p₀ δb ρb records) →
        ∀ n : ℕ, (F.tower.history n).NoncollapsedBefore (κ n) ε n := by
  obtain ⟨εbar, hεbar, hreg⟩ := DifferentialGeometry.RicciFlow.Surgery.exists_regular_observation_noncollapsed P g
  refine ⟨εbar, hεbar, fun ε Λ hε hε' hεb hΛ => ?_⟩
  have hlev := fun n : ℕ =>
    hreg ((n : ℝ) + 1) ε Λ (by positivity) hε hε' hεb hΛ
  choose δmax ρmax εcap Dcap mcap κ hδ hρ hεc hD hκ hmain using hlev
  refine ⟨δmax, ρmax, εcap, Dcap, mcap, κ, fun n => ⟨hδ n, hρ n, hεc n, hD n, hκ n⟩, ?_⟩
  intro F hfam n
  obtain ⟨p₀, δb, ρb, p, records, hacc, hDc, hm, hδb, hρb, hΛp, hfamily⟩ := hfam n
  have hhor : (F.tower.history n).horizon < (n : ℝ) + 1 := by
    rw [F.tower.horizon_eq]
    exact lt_add_one _
  have hnc := hmain n p₀ δb ρb hacc hDc hm hδb hρb hΛp (F.tower.history n)
    (F.tower.initial n) p records hhor hfamily
  rw [F.tower.horizon_eq] at hnc
  exact hnc

theorem exists_noncollapseSupply_of_families (P : OrientedThreeStage.{u})
    (g : P.Metric) :
    ∃ εbar : ℝ, 0 < εbar ∧ ∀ ε Λ : ℝ, 0 < ε → ε < 1 / 11 → ε ≤ εbar → 0 < Λ →
    ∃ (δmax ρmax εcap Dcap : ℕ → ℝ) (mcap : ℕ → ℕ),
      (∀ n, 0 < δmax n ∧ 0 < ρmax n ∧ 0 < εcap n ∧ 0 < Dcap n) ∧
      ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g,
        (∀ n : ℕ, ∃ (p₀ : CutoffParameters) (δb ρb : ℝ) (p : CutoffParameters)
          (records : ∀ i, GeometricCutoffRecord (F.tower.history n).toHistory i p),
          p₀.modelAccuracy ≤ εcap n ∧ Dcap n ≤ p₀.modelRadius ∧ mcap n ≤ p₀.modelOrder ∧
          δb ≤ δmax n ∧ ρb ≤ ρmax n ∧ p₀.recenterConstant ≤ Λ ∧
          (F.tower.history n).IsCanonicalCutoffRecordFamily p₀ δb ρb records) →
        ∃ κ : ℝ → ℝ, NoncollapseSupply F κ ε := by
  obtain ⟨εbar, hεbar, h⟩ := exists_level_noncollapse_of_families P g
  refine ⟨εbar, hεbar, fun ε Λ hε hε' hεb hΛ => ?_⟩
  obtain ⟨δmax, ρmax, εcap, Dcap, mcap, κ, hpos, hmain⟩ := h ε Λ hε hε' hεb hΛ
  refine ⟨δmax, ρmax, εcap, Dcap, mcap,
    fun n => ⟨(hpos n).1, (hpos n).2.1, (hpos n).2.2.1, (hpos n).2.2.2.1⟩, ?_⟩
  intro F hfam
  exact noncollapseSupply_iff_levels.mpr fun n =>
    ⟨κ n, (hpos n).2.2.2.2, hmain F hfam n⟩

end DifferentialGeometry.RicciFlow.LongTime
