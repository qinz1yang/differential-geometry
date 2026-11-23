module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction

@[expose] public section

set_option autoImplicit false

open Set DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem secondary_depth_lt_uniform_window
    {C L Q R β0 : ℝ} (hC : 1 ≤ C) (hL : 3 ≤ L) (hQ : 0 < Q)
    (hR : L - 1 < R / Q) (hβ : 0 < β0) :
    0 < β0 / (2 * (C + 1)) ∧
      (β0 / (2 * (C + 1))) / R < (β0 / (C * L + 1)) / Q := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hL0 : 0 < L := by linarith
  have hCL : 0 < C * L + 1 := by positivity
  have hCp : 0 < C + 1 := by positivity
  have hRp : 0 < R := by
    have hratio : 0 < R / Q := lt_trans (by linarith) hR
    have hh := (lt_div_iff₀ hQ).mp hratio
    simpa only [zero_mul] using hh
  have hb : 0 < β0 / (C * L + 1) := div_pos hβ hCL
  have hratio : β0 / (C + 1) ≤ L * (β0 / (C * L + 1)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hCp hCL]
    have hden : C * L + 1 ≤ L * (C + 1) := by nlinarith only [hL]
    nlinarith only [mul_le_mul_of_nonneg_left hden hβ.le]
  have hhalf : β0 / (2 * (C + 1)) ≤ (L - 1) * (β0 / (C * L + 1)) := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith : L / 2 ≤ L - 1) hb.le
    have heq : β0 / (2 * (C + 1)) = (β0 / (C + 1)) / 2 := by field_simp
    rw [heq]
    linarith only [hratio, hmul]
  have hstrict := hhalf.trans_lt (mul_lt_mul_of_pos_right hR hb)
  refine ⟨div_pos hβ (by positivity), ?_⟩
  apply (div_lt_iff₀ hRp).mpr
  convert hstrict using 1
  ring

theorem secondary_trace_start_of_uniform_window
    {H : ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
    {x : (H.stageAt t).Carrier}
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) x)
    {C L Q R β0 : ℝ} (hC : 1 ≤ C) (hL : 3 ≤ L) (hQ : 0 < Q)
    (hR : L - 1 < R / Q) (hβ : 0 < β0)
    (hclock : (a : ℝ) = (t : ℝ) - (β0 / (C * L + 1)) / Q) :
    ∃ first : Fin (H.eventCount + 1),
      H.time first < (t : ℝ) - (β0 / (2 * (C + 1))) / R ∧
      ∃ hfirst : first ≤ H.activeStage t,
        Nonempty (BackwardPointTrace H first (H.activeStage t) hfirst x) := by
  obtain ⟨_hθ, hdepth⟩ := secondary_depth_lt_uniform_window hC hL hQ hR hβ
  refine ⟨H.activeStage a, ?_, H.activeStage_mono hat, ⟨B⟩⟩
  have ha := H.activeStage_time_le a
  rw [hclock] at ha
  linarith

end DifferentialGeometry.RicciFlow.LongTime
