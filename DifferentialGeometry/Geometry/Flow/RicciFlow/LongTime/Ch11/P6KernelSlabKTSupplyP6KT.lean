import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileDefsC11E
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6DbbMinRescaleP6KT
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6KernelBodyTruncP6KT
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HscaleKSepRhoP6HN

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem ceilT_of_antitone_P6KT {ρ : ℝ → ℝ} (hρ : AntitoneOn ρ (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < ρ t) {H Q : ℝ} (hQ : (ρ H ^ 2)⁻¹ ≤ Q) {t : ℝ} (ht0 : 0 ≤ t)
    (htH : t ≤ H) : (ρ t ^ 2)⁻¹ ≤ Q := by
  have hH0 : 0 ≤ H := ht0.trans htH
  have hle : ρ H ≤ ρ t := hρ (mem_Ici.mpr ht0) (mem_Ici.mpr hH0) htH
  have hsq : ρ H ^ 2 ≤ ρ t ^ 2 := pow_le_pow_left₀ (hpos H hH0).le hle 2
  exact (inv_anti₀ (pow_pos (hpos H hH0) 2) hsq).trans hQ

theorem eventSlabsDerivT_of_supply_P6KT {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime Ctime₀ : ℝ≥0}
    (hTD : TimeDerivativeSupply_C11E F ρ Ctime) (hC : Ctime ≤ Ctime₀) (n : ℕ) {Q tK : ℝ}
    (hQ : ∀ t : ℝ, 0 ≤ t → t < tK → (ρ t ^ 2)⁻¹ ≤ Q) :
    ∀ j : Fin (F.tower.history n).eventCount,
      ((F.tower.history n).toHistory.event j).incoming.DerivativeBoundBefore Ctime₀ Q
        (min ((F.tower.history n).time j.succ) tK) := by
  intro j y t ht hR
  have h0 : 0 ≤ t := by
    have hz : (F.tower.history n).time 0 ≤ (F.tower.history n).time j.castSucc :=
      (F.tower.history n).time_strictMono.monotone (Fin.zero_le _)
    rw [(F.tower.history n).time_zero] at hz
    exact hz.trans ht.1.le
  have ht2 := lt_min_iff.mp ht.2
  refine (hTD.1 n j y t ⟨ht.1, ht2.1⟩ ((hQ t h0 ht2.2).trans_lt hR)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (sq_nonneg _)

theorem finalSlabDerivT_of_supply_P6KT {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime Ctime₀ : ℝ≥0}
    (hTD : TimeDerivativeSupply_C11E F ρ Ctime) (hC : Ctime ≤ Ctime₀) (n : ℕ) {Q tK : ℝ}
    (hQ : ∀ t : ℝ, 0 ≤ t → t < tK → (ρ t ^ 2)⁻¹ ≤ Q)
    (hK : (F.tower.history n).time (Fin.last (F.tower.history n).eventCount) <
      (F.tower.history n).horizon) :
    (((F.tower.history n).finalSlab hK).restrictIncoming le_rfl hK le_rfl).DerivativeBoundBefore
      Ctime₀ Q (min (F.tower.history n).horizon tK) := by
  intro y t ht hR
  have h0 : 0 ≤ t := by
    have hz : (F.tower.history n).time 0 ≤
        (F.tower.history n).time (Fin.last (F.tower.history n).eventCount) :=
      (F.tower.history n).time_strictMono.monotone (Fin.zero_le _)
    rw [(F.tower.history n).time_zero] at hz
    exact hz.trans ht.1.le
  have ht2 := lt_min_iff.mp ht.2
  refine (hTD.2 n hK y t ⟨ht.1, ht2.1⟩ ((hQ t h0 ht2.2).trans_lt hR)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (sq_nonneg _)

theorem hslabKT_of_supply_P6KT {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime Ctime₀ : ℝ≥0}
    (hTD : TimeDerivativeSupply_C11E F ρ Ctime) (hC : Ctime ≤ Ctime₀)
    (hρ : AntitoneOn ρ (Ici 0)) (hpos : ∀ t, 0 ≤ t → 0 < ρ t) (ind : ℕ → ℕ) (Qs tKo : ℕ → ℝ)
    (hQs : ∀ n, (ρ (tKo n) ^ 2)⁻¹ ≤ Qs n) :
    ∀ n (j : Fin (F.tower.history (ind n)).eventCount),
      ((F.tower.history (ind n)).toHistory.event j).incoming.DerivativeBoundBefore Ctime₀ (Qs n)
        (min ((F.tower.history (ind n)).time j.succ) (tKo n)) := fun n =>
  eventSlabsDerivT_of_supply_P6KT hTD hC (ind n) fun _ ht0 htK =>
    ceilT_of_antitone_P6KT hρ hpos (hQs n) ht0 htK.le

theorem hkernelDtT_of_supply_P6KT {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime Ctime₀ : ℝ≥0}
    (hTD : TimeDerivativeSupply_C11E F ρ Ctime) (hC : Ctime ≤ Ctime₀)
    (hρ : AntitoneOn ρ (Ici 0)) (hpos : ∀ t, 0 ≤ t → 0 < ρ t) (ind : ℕ → ℕ) (c : ℕ → ℝ)
    (hc : ∀ n, 0 < c n) (Qo tKo : ℕ → ℝ) (hQo : ∀ n, (ρ (tKo n) ^ 2)⁻¹ ≤ Qo n) :
    let K : ℕ → RetainedCoreHistory.{u} := fun n =>
      (F.tower.history (ind n)).rescale_P6N (c n) (hc n)
    (∀ n (j : Fin (K n).eventCount),
      ((K n).toHistory.event j).incoming.DerivativeBoundBefore Ctime₀ (c n * Qo n)
        (min ((K n).time j.succ) (tKo n / c n))) ∧
      (∀ n (hfin : (K n).time (Fin.last (K n).eventCount) < (K n).horizon),
        (((K n).finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).DerivativeBoundBefore
          Ctime₀ (c n * Qo n) (min (K n).horizon (tKo n / c n))) := by
  intro K
  have hQ : ∀ n, ∀ t : ℝ, 0 ≤ t → t < tKo n → (ρ t ^ 2)⁻¹ ≤ Qo n :=
    fun n _ ht0 htK => ceilT_of_antitone_P6KT hρ hpos (hQo n) ht0 htK.le
  refine ⟨fun n => ?_, fun n hfin => ?_⟩
  · exact (F.tower.history (ind n)).eventSlabsDerivT_rescale_P6KT (hc n)
      (eventSlabsDerivT_of_supply_P6KT hTD hC (ind n) (hQ n))
  · exact (F.tower.history (ind n)).derivativeBoundBefore_finalSlab_min_rescale_P6KT (hc n)
      (fun hK => finalSlabDerivT_of_supply_P6KT hTD hC (ind n) (hQ n) hK) hfin

end DifferentialGeometry.RicciFlow.LongTime
