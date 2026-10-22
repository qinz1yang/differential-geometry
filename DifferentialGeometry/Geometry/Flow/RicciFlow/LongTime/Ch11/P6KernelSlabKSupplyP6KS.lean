import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileDefsC11E
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6KdataRescaleP6X3
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6GapWireFinalP6WR2

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem ceil_of_antitone_P6KS {ρ : ℝ → ℝ} (hρ : AntitoneOn ρ (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < ρ t) {H Q : ℝ} (hQ : (ρ H ^ 2)⁻¹ ≤ Q) {t : ℝ} (ht0 : 0 ≤ t)
    (htH : t ≤ H) : (ρ t ^ 2)⁻¹ ≤ Q := by
  have hH0 : 0 ≤ H := ht0.trans htH
  have hle : ρ H ≤ ρ t := hρ (mem_Ici.mpr ht0) (mem_Ici.mpr hH0) htH
  have hsq : ρ H ^ 2 ≤ ρ t ^ 2 := pow_le_pow_left₀ (hpos H hH0).le hle 2
  exact (inv_anti₀ (pow_pos (hpos H hH0) 2) hsq).trans hQ

theorem eventSlabsDerivative_of_supply_P6KS {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime Ctime₀ : ℝ≥0}
    (hTD : TimeDerivativeSupply_C11E F ρ Ctime) (hC : Ctime ≤ Ctime₀) (n : ℕ) {Q : ℝ}
    (hQ : ∀ t : ℝ, 0 ≤ t → t < (F.tower.history n).horizon → (ρ t ^ 2)⁻¹ ≤ Q) :
    (F.tower.history n).EventSlabsDerivative Ctime₀ Q
      (Fin.last (F.tower.history n).eventCount) := by
  intro j _ y t ht hR
  have h0 : 0 ≤ t := by
    have hz : (F.tower.history n).time 0 ≤ (F.tower.history n).time j.castSucc :=
      (F.tower.history n).time_strictMono.monotone (Fin.zero_le _)
    rw [(F.tower.history n).time_zero] at hz
    exact hz.trans ht.1.le
  have htH : t < (F.tower.history n).horizon :=
    ht.2.trans_le (((F.tower.history n).time_strictMono.monotone (Fin.le_last _)).trans
      (F.tower.history n).time_le_horizon)
  refine (hTD.1 n j y t ht ((hQ t h0 htH).trans_lt hR)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (sq_nonneg _)

theorem finalSlabDerivative_of_supply_P6KS {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime Ctime₀ : ℝ≥0}
    (hTD : TimeDerivativeSupply_C11E F ρ Ctime) (hC : Ctime ≤ Ctime₀) (n : ℕ) {Q : ℝ}
    (hQ : ∀ t : ℝ, 0 ≤ t → t < (F.tower.history n).horizon → (ρ t ^ 2)⁻¹ ≤ Q)
    (hK : (F.tower.history n).time (Fin.last (F.tower.history n).eventCount) <
      (F.tower.history n).horizon) :
    (((F.tower.history n).finalSlab hK).restrictIncoming le_rfl hK le_rfl).DerivativeBoundBefore
      Ctime₀ Q (F.tower.history n).horizon := by
  intro y t ht hR
  have h0 : 0 ≤ t := by
    have hz : (F.tower.history n).time 0 ≤
        (F.tower.history n).time (Fin.last (F.tower.history n).eventCount) :=
      (F.tower.history n).time_strictMono.monotone (Fin.zero_le _)
    rw [(F.tower.history n).time_zero] at hz
    exact hz.trans ht.1.le
  refine (hTD.2 n hK y t ht ((hQ t h0 ht.2).trans_lt hR)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (sq_nonneg _)

theorem hslabK_of_supply_P6KS {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime Ctime₀ : ℝ≥0}
    (hTD : TimeDerivativeSupply_C11E F ρ Ctime) (hC : Ctime ≤ Ctime₀)
    (hρ : AntitoneOn ρ (Ici 0)) (hpos : ∀ t, 0 ≤ t → 0 < ρ t) (ind : ℕ → ℕ) (Qs : ℕ → ℝ)
    (hQs : ∀ n, (ρ (F.tower.history (ind n)).horizon ^ 2)⁻¹ ≤ Qs n) :
    ∀ n, (F.tower.history (ind n)).EventSlabsDerivative Ctime₀ (Qs n)
      (Fin.last (F.tower.history (ind n)).eventCount) := fun n =>
  eventSlabsDerivative_of_supply_P6KS hTD hC (ind n) fun _ ht0 htH =>
    ceil_of_antitone_P6KS hρ hpos (hQs n) ht0 htH.le

theorem hfinalDt_of_supply_P6KS {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime Ctime₀ : ℝ≥0}
    (hTD : TimeDerivativeSupply_C11E F ρ Ctime) (hC : Ctime ≤ Ctime₀)
    (hρ : AntitoneOn ρ (Ici 0)) (hpos : ∀ t, 0 ≤ t → 0 < ρ t) (ind : ℕ → ℕ) (c : ℕ → ℝ)
    (hc : ∀ n, 0 < c n) (Qo : ℕ → ℝ)
    (hQo : ∀ n, (ρ (F.tower.history (ind n)).horizon ^ 2)⁻¹ ≤ Qo n) :
    let K : ℕ → RetainedCoreHistory.{u} := fun n =>
      (F.tower.history (ind n)).rescale_P6N (c n) (hc n)
    (∀ n, (K n).EventSlabsDerivative Ctime₀ (c n * Qo n) (Fin.last (K n).eventCount)) ∧
      (∀ n (hfin : (K n).time (Fin.last (K n).eventCount) < (K n).horizon),
        (((K n).finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).DerivativeBoundBefore
          Ctime₀ (c n * Qo n) (K n).horizon) := by
  intro K
  have hQ : ∀ n, ∀ t : ℝ, 0 ≤ t → t < (F.tower.history (ind n)).horizon →
      (ρ t ^ 2)⁻¹ ≤ Qo n := fun n _ ht0 htH => ceil_of_antitone_P6KS hρ hpos (hQo n) ht0 htH.le
  refine ⟨fun n => ?_, fun n hfin => ?_⟩
  · exact (F.tower.history (ind n)).eventSlabsDerivative_rescale_P6X3 (hc n)
      (eventSlabsDerivative_of_supply_P6KS hTD hC (ind n) (hQ n))
  · exact (F.tower.history (ind n)).derivativeBoundBefore_finalSlab_rescale_P6WR2 (hc n)
      (fun hK => finalSlabDerivative_of_supply_P6KS hTD hC (ind n) (hQ n) hK) hfin

end DifferentialGeometry.RicciFlow.LongTime
