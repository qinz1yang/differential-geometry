import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6KernelSlabKSupplyP6KS
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hslabKT_of_supply_P6KT2 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime Ctime₀ : ℝ≥0}
    (hTD : TimeDerivativeSupply F ρ Ctime) (hC : Ctime ≤ Ctime₀)
    (hρ : AntitoneOn ρ (Ici 0)) (hpos : ∀ t, 0 ≤ t → 0 < ρ t) (ind : ℕ → ℕ) (Qs tK : ℕ → ℝ)
    (hQs : ∀ n, (ρ (tK n) ^ 2)⁻¹ ≤ Qs n) :
    ∀ n (j : Fin (F.tower.history (ind n)).eventCount),
      ((F.tower.history (ind n)).toHistory.event j).incoming.DerivativeBoundBefore Ctime₀ (Qs n)
        (min ((F.tower.history (ind n)).time j.succ) (tK n)) := by
  intro n j y t ht hR
  have h0 : 0 ≤ t := by
    have hz : (F.tower.history (ind n)).time 0 ≤ (F.tower.history (ind n)).time j.castSucc :=
      (F.tower.history (ind n)).time_strictMono.monotone (Fin.zero_le _)
    rw [(F.tower.history (ind n)).time_zero] at hz
    exact hz.trans ht.1.le
  have htK : t ≤ tK n := (ht.2.trans_le (min_le_right _ _)).le
  have hceil := DifferentialGeometry.RicciFlow.LongTime.ceil_of_antitone hρ hpos (hQs n) h0 htK
  refine (hTD.1 (ind n) j y t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    (hceil.trans_lt hR)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (sq_nonneg _)

end DifferentialGeometry.RicciFlow.LongTime
