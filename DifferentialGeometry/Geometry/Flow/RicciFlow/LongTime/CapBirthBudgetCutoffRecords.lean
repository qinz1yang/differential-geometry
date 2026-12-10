module

public import DifferentialGeometry.Analysis.Estimates.ParabolicWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapBirthSupply

public section
section CapBirthBudgetParabolicWindowSource

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem qsLoc_eq {c R ρT : ℝ} {n : ℕ} (hc : 0 < c) (hρ : 0 < ρT)
    (hRρ : R ≤ c * (ρT ^ 2)⁻¹) (hlt : (n : ℝ) + 1 < R) :
    max (((n : ℝ) + 1) / c) (ρT ^ 2)⁻¹ = (ρT ^ 2)⁻¹ := by
  refine max_eq_right ?_
  rw [div_le_iff₀ hc]
  have h2 : 0 < (ρT ^ 2)⁻¹ := by positivity
  nlinarith

theorem window_quarter {c Tno Tn σ L R τ : ℝ} (hc : 0 < c) (hTn : Tno = c * Tn)
    (h2c : 2 * c < Tno) (hroom : Tn - 1 ^ 2 / 2 ≤ σ - L ^ 2 / R) (hR1 : 1 ≤ R)
    (hτ : c * (σ - L / R) ≤ τ) : Tno ≤ 4 * τ := by
  have h2 := DifferentialGeometry.Analysis.mul_le_two_mul_of_parabolic_window hc hTn h2c
    (by simpa only [one_pow] using hroom) hR1 hτ
  nlinarith

theorem deltaRho_le_window {p : Surgery.Topology.CutoffParameters} (hpc : SurgeryParamCompat p 4)
    {τ T : ℝ} (hτ0 : 0 ≤ τ) (hT0 : 0 ≤ T) (hw : T ≤ 4 * τ) :
    p.delta τ * p.neckRadius τ ≤ p.neckRadius T := by
  exact DifferentialGeometry.Analysis.delta_mul_le_of_antitone_of_window
    hpc.1 p.neckRadius_pos p.delta_lt_one hpc.2 hτ0 hT0 hw

theorem capBirthBudget_loc_of_paramCompat {Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {thr : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters}
    {recordsK : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)}
    {Qs Cb : ℕ → ℝ} {q : Surgery.Topology.CutoffParameters} {Tno : ℕ → ℝ} (hTno0 : ∀ n, 0 ≤ Tno n)
    (hpc : ∀ n, SurgeryParamCompat (p n) 4)
    (hlink : ∀ n, (p n).neckRadius (Tno n) ≤ q.neckRadius (Tno n))
    (hwin : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      Tno n ≤ 4 * (Ho n).time i.succ)
    (hlate : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      (p n).recenterConstant * (p n).delta ((Ho n).time i.succ) ≤ 1 / 2 ∧
        2 * (p n).delta ((Ho n).time i.succ) ^ 2 ≤ Cb n)
    (hQ : ∀ n, Qs n ≤ (q.neckRadius (Tno n) ^ 2)⁻¹) :
    CapBirthBudget Ho thr p recordsK Qs Cb := by
  refine capBirthBudget_of_supply
    (ρt := fun n => q.neckRadius (Tno n)) (fun n => q.neckRadius_pos _ (hTno0 n)) hQ ?_
  intro n i hi
  obtain ⟨hΛ, hCb⟩ := hlate n i hi
  refine ⟨hΛ, hCb, ?_⟩
  have ht : 0 ≤ (Ho n).time i.succ := (Ho n).toHistory.time_nonneg i.succ
  exact (deltaRho_le_window (hpc n) ht (hTno0 n) (hwin n i hi)).trans (hlink n)

theorem capBirthBudget_hgapFrame {Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {p : ℕ → Surgery.Topology.CutoffParameters} {T₀ c σ L R Tn Tno Cb : ℕ → ℝ}
    {recordsK : ∀ n (i : Fin (Ho n).eventCount),
      max (T₀ n) (c n * (σ n - L n / R n)) ≤ (Ho n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)}
    {q : Surgery.Topology.CutoffParameters} (hc : ∀ n, 0 < c n) (hTno : ∀ n, Tno n = c n * Tn n)
    (hTno0 : ∀ n, 0 ≤ Tno n) (h2c : ∀ n, 2 * c n < Tno n)
    (hroom : ∀ n, Tn n - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n) (hR1 : ∀ n, 1 ≤ R n)
    (hRρ' : ∀ n, R n ≤ c n * (q.neckRadius (Tno n) ^ 2)⁻¹) (hlt : ∀ n : ℕ, (n : ℝ) + 1 < R n)
    (hpc : ∀ n, SurgeryParamCompat (p n) 4)
    (hlink : ∀ n, (p n).neckRadius (Tno n) ≤ q.neckRadius (Tno n))
    (hlate : ∀ n (i : Fin (Ho n).eventCount),
      max (T₀ n) (c n * (σ n - L n / R n)) ≤ (Ho n).time i.succ →
      (p n).recenterConstant * (p n).delta ((Ho n).time i.succ) ≤ 1 / 2 ∧
        2 * (p n).delta ((Ho n).time i.succ) ^ 2 ≤ Cb n) :
    CapBirthBudget Ho (fun n => max (T₀ n) (c n * (σ n - L n / R n))) p recordsK
      (fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹) Cb := by
  refine capBirthBudget_loc_of_paramCompat hTno0 hpc hlink ?_ hlate ?_
  · intro n i hi
    exact window_quarter (hc n) (hTno n) (h2c n) (hroom n) (hR1 n)
      ((le_max_right _ _).trans hi)
  · intro n
    rw [qsLoc_eq (hc n) (q.neckRadius_pos _ (hTno0 n)) (hRρ' n) (hlt n)]

end DifferentialGeometry.RicciFlow.LongTime

end
end CapBirthBudgetParabolicWindowSource

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem deltaRho_le_window_two {p : Surgery.Topology.CutoffParameters} (hpc : SurgeryParamCompat p 2)
    {τ T : ℝ} (hτ0 : 0 ≤ τ) (hT0 : 0 ≤ T) (hw : T ≤ 2 * τ) :
    p.delta τ * p.neckRadius τ ≤ p.neckRadius T := by
  exact DifferentialGeometry.Analysis.delta_mul_le_of_antitone_of_window
    hpc.1 p.neckRadius_pos p.delta_lt_one hpc.2 hτ0 hT0 hw

theorem capBirthScaleBound_of_late_delta_records {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q) (hδq : Tendsto q.delta atTop (𝓝 0))
    {Cb : ℕ → ℝ} (hCbpos : ∀ n, 0 < Cb n) (hpc : SurgeryParamCompat q 2) (ind : ℕ → ℕ)
    {T₀ c σ L R Tn Tno : ℕ → ℝ}
    (hT₀δ : ∀ n, lateDeltaThr q hδq hCbpos n ≤ T₀ n)
    (hc : ∀ n, 0 < c n) (hTno : ∀ n, Tno n = c n * Tn n) (hTno0 : ∀ n, 0 ≤ Tno n)
    (h2c : ∀ n, 2 * c n < Tno n) (hroom : ∀ n, Tn n - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (hRr : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n) (hRρ' : ∀ n, R n ≤ c n * (q.neckRadius (Tno n) ^ 2)⁻¹)
    (hlt : ∀ n : ℕ, (n : ℝ) + 1 < R n) {p : ℕ → Surgery.Topology.CutoffParameters}
    (recordsK : ∀ n (i : Fin (F.tower.history (ind n)).eventCount),
      max (T₀ n) (c n * (σ n - L n / R n)) ≤ (F.tower.history (ind n)).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (F.tower.history (ind n)).toHistory i (p n))
    (hsc : ∀ n i hi b, ((recordsK n i hi).static b).neck.scale =
      ((records (ind n) i).static b).neck.scale)
    (hJ7b : ∀ n i hi b, max (0 : ℝ) 1 ≤ Cb n * ((recordsK n i hi).static b).neck.scale) :
    ∀ (n : ℕ) i hi b, max (max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹) 1 ≤
      Cb n * ((recordsK n i hi).static b).neck.scale := by
  intro n i hi b
  refine max_le ?_ ((le_max_right (0 : ℝ) 1).trans (hJ7b n i hi b))
  set τ := (F.tower.history (ind n)).time i.succ with hτdef
  have hτ0 : 0 ≤ τ := (F.tower.history (ind n)).toHistory.time_nonneg i.succ
  have hR1 : (1 : ℝ) ≤ R n := by
    have := hRr n
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hw : Tno n ≤ 2 * τ :=
    DifferentialGeometry.Analysis.mul_le_two_mul_of_parabolic_window (hc n) (hTno n)
      (h2c n) (by simpa only [one_pow] using hroom n) hR1
      ((le_max_right _ _).trans hi)
  have hlate := lateDelta_of_thr q hδq hCbpos
    (n := n) (t := τ) ((hT₀δ n).trans ((le_max_left _ _).trans hi))
  have hρT := q.neckRadius_pos _ (hTno0 n)
  rw [qsLoc_eq (hc n) hρT (hRρ' n) (hlt n), hsc n i hi b]
  exact Analysis.Estimates.le_mul_of_inv_sq_and_two_mul_sq_le hρT (q.delta_pos _ hτ0) (q.neckRadius_pos _ hτ0) le_rfl
    (deltaRho_le_window_two hpc hτ0 (hTno0 n) hw) hlate.2
    (scale_gt_of_params (records (ind n) i) hlate.1 b)

end DifferentialGeometry.RicciFlow.LongTime
