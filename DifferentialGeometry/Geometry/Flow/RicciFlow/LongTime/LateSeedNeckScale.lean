module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedRecordScale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_late_seed_record_scale_of_ratio
    (histories : ℕ → ObservedHistory.{u}) (params : CutoffParameters)
    (records : ∀ n, ∀ e : Fin (histories n).eventCount,
      GeometricCutoffRecord (histories n) e params)
    (hdecay : Tendsto params.delta atTop (𝓝 0))
    (hrecent : ∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
      ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ∀ e : Fin (histories n).eventCount,
        (histories n).time e.succ ∈ Icc (t / 2) t →
        ∀ h, (records n e).nominalRadius h ≤ η * params.neckRadius t)
    (L Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ (t : ℝ), T₀ ≤ t → ∀ n : ℕ, ∀ e : Fin (histories n).eventCount,
        (histories n).time e.succ ∈ Icc (t / 2) t →
        ∀ (r M : ℝ), 0 < r → params.neckRadius t ≤ Λ * r → M * r ^ 2 ≤ L →
        ∀ b, 4 * M < ((records n e).static b).neck.scale := by
  obtain ⟨T₀, hT₀, hsep⟩ :=
    exists_late_seed_record_scale histories params records hdecay hrecent (Λ ^ 2 * L)
  refine ⟨T₀, hT₀, fun t ht n e he r M hr hnr hML b => ?_⟩
  have hML' : M * (Λ * r) ^ 2 ≤ Λ ^ 2 * L := by
    have h : M * (Λ * r) ^ 2 = Λ ^ 2 * (M * r ^ 2) := by ring
    rw [h]
    exact mul_le_mul_of_nonneg_left hML (sq_nonneg Λ)
  exact hsep t ht n e he (Λ * r) M (mul_pos hΛ hr) hnr hML' b

end DifferentialGeometry.RicciFlow.LongTime
