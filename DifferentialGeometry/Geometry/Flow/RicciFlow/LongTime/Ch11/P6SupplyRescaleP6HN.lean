import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SepRhoDiagP6HN
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6KdataRescaleP6X3

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem prefixDt_rescale_P6HN {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {C : ℝ≥0}
    (hTD : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply_C11E F q.neckRadius C)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (m : ℕ) {c : ℝ} (hc : 0 < c)
    (j : Fin (F.tower.history m).eventCount) {t : ℝ}
    (hjt : ((F.tower.history m).rescale_P6N c hc).time j.castSucc < t)
    (htj : t ≤ ((F.tower.history m).rescale_P6N c hc).time j.succ) :
    ((F.tower.history m).rescale_P6N c hc).EventSlabsDerivative C
        (c * (q.neckRadius (c * t) ^ 2)⁻¹) j.castSucc ∧
      (((F.tower.history m).rescale_P6N c hc).toHistory.event j).incoming.DerivativeBoundBefore C
        (c * (q.neckRadius (c * t) ^ 2)⁻¹) t := by
  rw [RetainedCoreHistory.rescale_P6N_time] at hjt htj
  have hjt' : (F.tower.history m).time j.castSucc < c * t := by
    rw [div_lt_iff₀ hc] at hjt
    linarith
  have htj' : c * t ≤ (F.tower.history m).time j.succ := by
    rw [le_div_iff₀ hc] at htj
    linarith
  obtain ⟨h1, h2⟩ := prefixDt_of_timeDerivativeSupply_P6HN hTD hanti m j hjt' htj'
  refine ⟨(F.tower.history m).eventSlabsDerivative_rescale_P6X3 hc h1, ?_⟩
  have h := ((F.tower.history m).toHistory.event j).incoming.derivativeBoundBefore_rescale_P6X3
    hc h2
  rwa [mul_div_cancel_left₀ t hc.ne'] at h

theorem prefixDt_rescale_seq_P6HN {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {C : ℝ≥0}
    (hTD : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply_C11E F q.neckRadius C)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (ind : ℕ → ℕ) {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {j : ∀ n, Fin (F.tower.history (ind n)).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, ((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).time (j n).castSucc < t n)
    (htj : ∀ n, t n < ((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).time (j n).succ) :
    (∀ n, ((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).EventSlabsDerivative C
        (c n * (q.neckRadius (c n * t n) ^ 2)⁻¹) (j n).castSucc) ∧
    (∀ n, (((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).toHistory.event
        (j n)).incoming.DerivativeBoundBefore C (c n * (q.neckRadius (c n * t n) ^ 2)⁻¹) (t n)) :=
  ⟨fun n => (prefixDt_rescale_P6HN hTD hanti (ind n) (hc n) (j n) (hjt n) (htj n).le).1,
    fun n => (prefixDt_rescale_P6HN hTD hanti (ind n) (hc n) (j n) (hjt n) (htj n).le).2⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
