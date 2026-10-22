import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SepRhoPlusFixV2P6SF
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SliceBCBDSupplyP6SB3
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SupplyRescaleP6HN
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CwsUniformP6SN
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6J9LocSupplyP6KT2

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem ceilK_eq_P6SF (q : CutoffParameters) {c : ℝ} (hc : 0 < c) (Tno : ℝ) :
    ((q.rescale_P6N c hc).neckRadius (Tno / c) ^ 2)⁻¹ = c * (q.neckRadius Tno ^ 2)⁻¹ := by
  change ((q.neckRadius (c * (Tno / c)) / Real.sqrt c) ^ 2)⁻¹ = _
  rw [mul_div_cancel₀ Tno hc.ne', div_pow, Real.sq_sqrt hc.le, inv_div, div_eq_mul_inv]

theorem prefixDt_rescale_seq_Tn_P6SF {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {C : ℝ≥0}
    (hTD : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply_C11E F q.neckRadius C)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (ind : ℕ → ℕ) {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {j : ∀ n, Fin (F.tower.history (ind n)).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, ((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).time (j n).castSucc < t n)
    (htj : ∀ n, t n < ((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).time (j n).succ)
    (Tn : ℕ → ℝ) (htT : ∀ n, t n ≤ Tn n) :
    (∀ n, ((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).EventSlabsDerivative C
        (c n * (q.neckRadius (c n * Tn n) ^ 2)⁻¹) (j n).castSucc) ∧
    (∀ n, (((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).toHistory.event
        (j n)).incoming.DerivativeBoundBefore C (c n * (q.neckRadius (c n * Tn n) ^ 2)⁻¹) (t n))
          := by
  obtain ⟨h1, h2⟩ := prefixDt_rescale_seq_P6HN hTD hanti ind hc hjt htj
  have hle : ∀ n, c n * (q.neckRadius (c n * t n) ^ 2)⁻¹ ≤
      c n * (q.neckRadius (c n * Tn n) ^ 2)⁻¹ := fun n => by
    have ht0 : 0 ≤ t n :=
      ((((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).toHistory.time_nonneg
        (j n).castSucc)).trans (hjt n).le
    exact mul_le_mul_of_nonneg_left (inv_sq_neckRadius_le_P6HN hanti
      (mul_nonneg (hc n).le ht0) (mul_le_mul_of_nonneg_left (htT n) (hc n).le)) (hc n).le
  exact ⟨fun n e he => derivativeBoundBefore_mono_qcan_P6SN _ (hle n) (h1 n e he),
    fun n => derivativeBoundBefore_mono_qcan_P6SN _ (hle n) (h2 n)⟩

theorem hpre_of_supply_tower_Tn_P6SF {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {Ctime : ℝ≥0}
    (hTD : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply_C11E F q.neckRadius Ctime)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (ind : ℕ → ℕ) {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {j : ∀ n, Fin (F.tower.history (ind n)).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, ((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).time (j n).castSucc < t n)
    (htj : ∀ n, t n < ((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).time (j n).succ)
    (Tn : ℕ → ℝ) (htT : ∀ n, t n ≤ Tn n) :
    (∀ n, ((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).EventSlabsDerivative Ctime
        (max ((n : ℝ) + 1) ((q.neckRadius (c n * Tn n) / Real.sqrt (c n)) ^ 2)⁻¹) (j n).castSucc) ∧
    (∀ n, (((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).toHistory.event
        (j n)).incoming.DerivativeBoundBefore Ctime
          (max ((n : ℝ) + 1) ((q.neckRadius (c n * Tn n) / Real.sqrt (c n)) ^ 2)⁻¹) (t n)) := by
  obtain ⟨h1, h2⟩ := prefixDt_rescale_seq_Tn_P6SF hTD hanti ind hc hjt htj Tn htT
  have heq : ∀ n, ((q.neckRadius (c n * Tn n) / Real.sqrt (c n)) ^ 2)⁻¹ =
      c n * (q.neckRadius (c n * Tn n) ^ 2)⁻¹ := fun n => by
    rw [div_pow, Real.sq_sqrt (hc n).le, inv_div, div_eq_mul_inv]
  have hle : ∀ n, c n * (q.neckRadius (c n * Tn n) ^ 2)⁻¹ ≤
      max ((n : ℝ) + 1) ((q.neckRadius (c n * Tn n) / Real.sqrt (c n)) ^ 2)⁻¹ :=
    fun n => (heq n) ▸ le_max_right _ _
  exact ⟨fun n e he => derivativeBoundBefore_mono_qcan_P6SN _ (hle n) (h1 n e he),
    fun n => derivativeBoundBefore_mono_qcan_P6SN _ (hle n) (h2 n)⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
