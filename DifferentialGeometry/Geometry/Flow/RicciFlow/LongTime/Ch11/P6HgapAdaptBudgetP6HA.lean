import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CapBirthSupplyP6JS
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6GapProducersLocP6KT2c

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Topology NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem qsLoc_eq_P6HA {c R ρT : ℝ} {n : ℕ} (hc : 0 < c) (hρ : 0 < ρT)
    (hRρ : R ≤ c * (ρT ^ 2)⁻¹) (hlt : (n : ℝ) + 1 < R) :
    max (((n : ℝ) + 1) / c) (ρT ^ 2)⁻¹ = (ρT ^ 2)⁻¹ := by
  refine max_eq_right ?_
  rw [div_le_iff₀ hc]
  have h2 : 0 < (ρT ^ 2)⁻¹ := by positivity
  nlinarith

theorem window_quarter_P6HA {c Tno Tn σ L R τ : ℝ} (hc : 0 < c) (hTn : Tno = c * Tn)
    (h2c : 2 * c < Tno) (hroom : Tn - 1 ^ 2 / 2 ≤ σ - L ^ 2 / R) (hR1 : 1 ≤ R)
    (hτ : c * (σ - L / R) ≤ τ) : Tno ≤ 4 * τ := by
  have hR0 : 0 < R := by linarith
  have hL : L / R ≤ L ^ 2 / R + 1 := by
    have h1 : L ≤ L ^ 2 + 1 := by nlinarith [sq_nonneg (L - 1 / 2)]
    have h2 : L / R ≤ (L ^ 2 + 1) / R := div_le_div_of_nonneg_right h1 hR0.le
    have h3 : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR1
    rw [add_div] at h2
    linarith
  have hσ : Tn - 3 / 2 ≤ σ - L / R := by nlinarith
  have hcσ : c * (Tn - 3 / 2) ≤ c * (σ - L / R) := mul_le_mul_of_nonneg_left hσ hc.le
  nlinarith

theorem deltaRho_le_window_P6HA {p : CutoffParameters} (hpc : SurgeryParamCompat_P6PC p 4)
    {τ T : ℝ} (hτ0 : 0 ≤ τ) (hT0 : 0 ≤ T) (hw : T ≤ 4 * τ) :
    p.delta τ * p.neckRadius τ ≤ p.neckRadius T := by
  rcases le_or_gt τ T with h | h
  · exact hpc.2 τ T hτ0 h hw
  · have hδ1 := p.delta_lt_one τ hτ0
    have hρ0 := p.neckRadius_pos τ hτ0
    have hanti := hpc.1 (show T ∈ Ici (0 : ℝ) from hT0) (show τ ∈ Ici (0 : ℝ) from hτ0) h.le
    have : p.delta τ * p.neckRadius τ ≤ p.neckRadius τ := by
      have := mul_le_mul_of_nonneg_right hδ1.le hρ0.le
      linarith
    exact this.trans hanti

theorem capBirthBudget_loc_of_paramCompat_P6HA {Ho : ℕ → RetainedCoreHistory.{u}}
    {thr : ℕ → ℝ} {p : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      GeometricCutoffRecord (Ho n).toHistory i (p n)}
    {Qs Cb : ℕ → ℝ} {q : CutoffParameters} {Tno : ℕ → ℝ} (hTno0 : ∀ n, 0 ≤ Tno n)
    (hpc : ∀ n, SurgeryParamCompat_P6PC (p n) 4)
    (hlink : ∀ n, (p n).neckRadius (Tno n) ≤ q.neckRadius (Tno n))
    (hwin : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      Tno n ≤ 4 * (Ho n).time i.succ)
    (hlate : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      (p n).recenterConstant * (p n).delta ((Ho n).time i.succ) ≤ 1 / 2 ∧
        2 * (p n).delta ((Ho n).time i.succ) ^ 2 ≤ Cb n)
    (hQ : ∀ n, Qs n ≤ (q.neckRadius (Tno n) ^ 2)⁻¹) :
    CapBirthBudget_P6J7 Ho thr p recordsK Qs Cb := by
  refine capBirthBudget_of_supply_P6JS
    (ρt := fun n => q.neckRadius (Tno n)) (fun n => q.neckRadius_pos _ (hTno0 n)) hQ ?_
  intro n i hi
  obtain ⟨hΛ, hCb⟩ := hlate n i hi
  refine ⟨hΛ, hCb, ?_⟩
  have ht : 0 ≤ (Ho n).time i.succ := (Ho n).toHistory.time_nonneg i.succ
  exact (deltaRho_le_window_P6HA (hpc n) ht (hTno0 n) (hwin n i hi)).trans (hlink n)

theorem capBirthBudget_hgapFrame_P6HA {Ho : ℕ → RetainedCoreHistory.{u}}
    {p : ℕ → CutoffParameters} {T₀ c σ L R Tn Tno Cb : ℕ → ℝ}
    {recordsK : ∀ n (i : Fin (Ho n).eventCount),
      max (T₀ n) (c n * (σ n - L n / R n)) ≤ (Ho n).time i.succ →
        GeometricCutoffRecord (Ho n).toHistory i (p n)}
    {q : CutoffParameters} (hc : ∀ n, 0 < c n) (hTno : ∀ n, Tno n = c n * Tn n)
    (hTno0 : ∀ n, 0 ≤ Tno n) (h2c : ∀ n, 2 * c n < Tno n)
    (hroom : ∀ n, Tn n - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n) (hR1 : ∀ n, 1 ≤ R n)
    (hRρ' : ∀ n, R n ≤ c n * (q.neckRadius (Tno n) ^ 2)⁻¹) (hlt : ∀ n : ℕ, (n : ℝ) + 1 < R n)
    (hpc : ∀ n, SurgeryParamCompat_P6PC (p n) 4)
    (hlink : ∀ n, (p n).neckRadius (Tno n) ≤ q.neckRadius (Tno n))
    (hlate : ∀ n (i : Fin (Ho n).eventCount),
      max (T₀ n) (c n * (σ n - L n / R n)) ≤ (Ho n).time i.succ →
      (p n).recenterConstant * (p n).delta ((Ho n).time i.succ) ≤ 1 / 2 ∧
        2 * (p n).delta ((Ho n).time i.succ) ^ 2 ≤ Cb n) :
    CapBirthBudget_P6J7 Ho (fun n => max (T₀ n) (c n * (σ n - L n / R n))) p recordsK
      (fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹) Cb := by
  refine capBirthBudget_loc_of_paramCompat_P6HA hTno0 hpc hlink ?_ hlate ?_
  · intro n i hi
    exact window_quarter_P6HA (hc n) (hTno n) (h2c n) (hroom n) (hR1 n)
      ((le_max_right _ _).trans hi)
  · intro n
    rw [qsLoc_eq_P6HA (hc n) (q.neckRadius_pos _ (hTno0 n)) (hRρ' n) (hlt n)]

end DifferentialGeometry.RicciFlow.Surgery.Topology
