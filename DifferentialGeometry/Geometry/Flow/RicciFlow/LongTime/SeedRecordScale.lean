module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.HistoryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction

public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_late_seed_record_scale
    (histories : ℕ → EventData.ObservedHistory.{u}) (params : CutoffParameters)
    (records : ∀ n, ∀ e : Fin (histories n).eventCount,
      GeometricCutoffRecord (histories n) e params)
    (hdecay : Tendsto params.delta atTop (𝓝 0))
    (hrecent : ∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
      ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ∀ e : Fin (histories n).eventCount,
        (histories n).time e.succ ∈ Icc (t / 2) t →
        ∀ h, (records n e).nominalRadius h ≤ η * params.neckRadius t)
    (L : ℝ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ (t : ℝ), T₀ ≤ t → ∀ n : ℕ, ∀ e : Fin (histories n).eventCount,
        (histories n).time e.succ ∈ Icc (t / 2) t →
        ∀ (r M : ℝ), 0 < r → params.neckRadius t ≤ r → M * r ^ 2 ≤ L →
        ∀ b, 4 * M < ((records n e).static b).neck.scale := by
  let C := max 1 L
  have hC : 1 ≤ C := le_max_left _ _
  obtain ⟨T₀, hT₀, hscale⟩ := DifferentialGeometry.RicciFlow.Surgery.eventually_mul_lt_raw_neck_scale_of_nominalRadius_le
    histories params records hdecay hrecent C hC
  refine ⟨T₀, hT₀, ?_⟩
  intro t ht n e he r M hr hnr hML b
  have hnrpos := params.neckRadius_pos t (hT₀.trans_le ht).le
  have hQ : 0 < (r ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hr)
  have hQnr : (r ^ 2)⁻¹ ≤ (params.neckRadius t ^ 2)⁻¹ :=
    (inv_le_inv₀ (sq_pos_of_pos hr) (sq_pos_of_pos hnrpos)).mpr
      (pow_le_pow_left₀ hnrpos.le hnr 2)
  have hsep := hscale t ht n e he ((records n e).static b) rfl (r ^ 2)⁻¹ hQ hQnr
  have hMC : M ≤ C * (r ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hr)]
    exact hML.trans (le_max_right _ _)
  have hCQ : 0 < C * (r ^ 2)⁻¹ := mul_pos (zero_lt_one.trans_le hC) hQ
  nlinarith

theorem crossed_event_mem_half_window
    (H : EventData.ObservedHistory.{u}) {a t : Icc (0 : ℝ) H.horizon}
    (hhalf : (t : ℝ) / 2 ≤ a) (e : Fin H.eventCount)
    (hf : H.activeStage a ≤ e.castSucc) (hl : e.succ ≤ H.activeStage t) :
    H.time e.succ ∈ Icc ((t : ℝ) / 2) t := by
  have hae : (a : ℝ) < H.time e.succ := by
    by_contra h
    have he := H.le_activeStage a e.succ (le_of_not_gt h)
    exact (not_le_of_gt e.castSucc_lt_succ) (he.trans hf)
  exact ⟨hhalf.trans hae.le,
    (H.time_strictMono.monotone hl).trans (H.activeStage_time_le t)⟩

end DifferentialGeometry.RicciFlow.LongTime
