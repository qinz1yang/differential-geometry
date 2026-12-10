module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaSlabDerivativeSupply
public import DifferentialGeometry.Analysis.Order.MonotoneBound
public import DifferentialGeometry.Analysis.Calculus.MonotoneRatio

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem eventSlabsDerivative_of_supply_last {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime Ctime₀ : ℝ≥0}
    (hTD : TimeDerivativeSupply F ρ Ctime) (hC : Ctime ≤ Ctime₀) (n : ℕ) {Q : ℝ}
    (hQ : ∀ t : ℝ, 0 ≤ t →
      t < (F.tower.history n).time (Fin.last (F.tower.history n).eventCount) →
      (ρ t ^ 2)⁻¹ ≤ Q) :
    (F.tower.history n).EventSlabsDerivative Ctime₀ Q
      (Fin.last (F.tower.history n).eventCount) := by
  intro j _ y t ht hR
  have h0 : 0 ≤ t := by
    have hz : (F.tower.history n).time 0 ≤ (F.tower.history n).time j.castSucc :=
      (F.tower.history n).time_strictMono.monotone (Fin.zero_le _)
    rw [(F.tower.history n).time_zero] at hz
    exact hz.trans ht.1.le
  have htL : t < (F.tower.history n).time (Fin.last (F.tower.history n).eventCount) :=
    ht.2.trans_le ((F.tower.history n).time_strictMono.monotone (Fin.le_last _))
  refine (hTD.1 n j y t ht ((hQ t h0 htL).trans_lt hR)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (sq_nonneg _)

theorem hslabK_of_supply_last {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime Ctime₀ : ℝ≥0}
    (hTD : TimeDerivativeSupply F ρ Ctime) (hC : Ctime ≤ Ctime₀)
    (hρ : AntitoneOn ρ (Ici 0)) (hpos : ∀ t, 0 ≤ t → 0 < ρ t) (ind : ℕ → ℕ) (Qs : ℕ → ℝ)
    (hQs : ∀ n, (ρ ((F.tower.history (ind n)).time
      (Fin.last (F.tower.history (ind n)).eventCount)) ^ 2)⁻¹ ≤ Qs n) :
    ∀ n, (F.tower.history (ind n)).EventSlabsDerivative Ctime₀ (Qs n)
      (Fin.last (F.tower.history (ind n)).eventCount) := fun n =>
  eventSlabsDerivative_of_supply_last hTD hC (ind n) fun _ ht0 htL =>
    DifferentialGeometry.Analysis.Order.inv_sq_le_of_antitoneOn hρ hpos (hQs n) ht0 htL.le

theorem event_slabs_derivative_last_of_time_derivative_supply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime Ctime₀ : ℝ≥0}
    (hTD : TimeDerivativeSupply F ρ Ctime) (hC : Ctime ≤ Ctime₀)
    (hρ : AntitoneOn ρ (Ici 0)) (hpos : ∀ t, 0 ≤ t → 0 < ρ t) {τ₀ Λ : ℝ} (hτ₀ : 2 ≤ τ₀)
    (hΛ : 1 ≤ Λ) (hratio : ∀ t' t : ℝ, 0 ≤ t' → t' ≤ t → t ≤ t' + τ₀ → ρ t' ≤ Λ * ρ t)
    (ind : ℕ → ℕ) (Tno σo r Qs : ℕ → ℝ) (hσo : ∀ n, 0 ≤ σo n)
    (hind : ∀ n, (ind n : ℝ) ≤ Tno n + 1) (hsel : ∀ n, Tno n - σo n ≤ r n ^ 2 / 2)
    (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ 1) (hQs : ∀ n, Λ ^ 2 * (ρ (σo n) ^ 2)⁻¹ ≤ Qs n) :
    ∀ n, (F.tower.history (ind n)).EventSlabsDerivative Ctime₀ (Qs n)
      (Fin.last (F.tower.history (ind n)).eventCount) :=
  hslabK_of_supply hTD hC hρ hpos ind Qs fun n =>
    DifferentialGeometry.Analysis.inv_mul_sq_le_of_antitoneOn_of_ratio_unit_window hρ hpos hτ₀ hΛ hratio (hσo n)
      ((F.tower.horizon_eq (ind n)).symm ▸ Nat.cast_nonneg (ind n))
      ((F.tower.horizon_eq (ind n)).le.trans (hind n)) (hsel n) (hr0 n) (hr1 n) (hQs n)

theorem event_slabs_and_last_slab_derivative_of_time_derivative_supply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime Ctime₀ : ℝ≥0}
    (hTD : TimeDerivativeSupply F ρ Ctime) (hC : Ctime ≤ Ctime₀)
    (hρ : AntitoneOn ρ (Ici 0)) (hpos : ∀ t, 0 ≤ t → 0 < ρ t) {τ₀ Λ : ℝ} (hτ₀ : 2 ≤ τ₀)
    (hΛ : 1 ≤ Λ) (hratio : ∀ t' t : ℝ, 0 ≤ t' → t' ≤ t → t ≤ t' + τ₀ → ρ t' ≤ Λ * ρ t)
    (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (Tno σo r Qo : ℕ → ℝ)
    (hσo : ∀ n, 0 ≤ σo n) (hind : ∀ n, (ind n : ℝ) ≤ Tno n + 1)
    (hsel : ∀ n, Tno n - σo n ≤ r n ^ 2 / 2) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ 1)
    (hQo : ∀ n, Λ ^ 2 * (ρ (σo n) ^ 2)⁻¹ ≤ Qo n) :
    let K : ℕ → RetainedCoreHistory.{u} := fun n =>
      (F.tower.history (ind n)).rescale (c n) (hc n)
    (∀ n, (K n).EventSlabsDerivative Ctime₀ (c n * Qo n) (Fin.last (K n).eventCount)) ∧
      (∀ n (hfin : (K n).time (Fin.last (K n).eventCount) < (K n).horizon),
        (((K n).finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).DerivativeBoundBefore
          Ctime₀ (c n * Qo n) (K n).horizon) :=
  hfinalDt_of_supply hTD hC hρ hpos ind c hc Qo fun n =>
    DifferentialGeometry.Analysis.inv_mul_sq_le_of_antitoneOn_of_ratio_unit_window hρ hpos hτ₀ hΛ hratio (hσo n)
      ((F.tower.horizon_eq (ind n)).symm ▸ Nat.cast_nonneg (ind n))
      ((F.tower.horizon_eq (ind n)).le.trans (hind n)) (hsel n) (hr0 n) (hr1 n) (hQo n)

end DifferentialGeometry.RicciFlow.LongTime
