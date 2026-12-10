module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapBirthBudgetCutoffRecords

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem kernelDelta_shrink {Λ : ℝ} (hΛ : 0 < Λ) {δ₀ Cb : ℕ → ℝ} (hδ₀ : ∀ n, 0 < δ₀ n)
    (hCb : ∀ n, 0 < Cb n) :
    ∀ n, 0 < min (δ₀ n) (min (1 / (2 * Λ)) (Real.sqrt (Cb n / 2))) ∧
      min (δ₀ n) (min (1 / (2 * Λ)) (Real.sqrt (Cb n / 2))) ≤ δ₀ n ∧
      Λ * min (δ₀ n) (min (1 / (2 * Λ)) (Real.sqrt (Cb n / 2))) ≤ 1 / 2 ∧
      2 * min (δ₀ n) (min (1 / (2 * Λ)) (Real.sqrt (Cb n / 2))) ^ 2 ≤ Cb n := by
  intro n
  set d := min (δ₀ n) (min (1 / (2 * Λ)) (Real.sqrt (Cb n / 2))) with hd
  have hs : 0 < Real.sqrt (Cb n / 2) := Real.sqrt_pos.2 (by linarith [hCb n])
  have hd0 : 0 < d := lt_min (hδ₀ n) (lt_min (by positivity) hs)
  have hd1 : d ≤ 1 / (2 * Λ) := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : d ≤ Real.sqrt (Cb n / 2) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hd0, min_le_left _ _, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hd1 hΛ.le
    rwa [show Λ * (1 / (2 * Λ)) = 1 / 2 by field_simp] at this
  · have h2 : d ^ 2 ≤ Cb n / 2 := by
      have := pow_le_pow_left₀ hd0.le hd2 2
      rwa [Real.sq_sqrt (by linarith [hCb n])] at this
    linarith

theorem capBirthScaleBound_of_kernel_delta {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    {Cb δ₀ : ℕ → ℝ} (hδ₀K : ∀ n, q.recenterConstant * δ₀ n ≤ 1 / 2 ∧ 2 * δ₀ n ^ 2 ≤ Cb n)
    (hpc : SurgeryParamCompat q 2) (ind : ℕ → ℕ)
    {T₀ c σ L R Tn Tno : ℕ → ℝ}
    (hδW : ∀ n (i : Fin (F.tower.history (ind n)).eventCount),
      max (T₀ n) (c n * (σ n - L n / R n)) ≤ (F.tower.history (ind n)).time i.succ →
      q.delta ((F.tower.history (ind n)).time i.succ) ≤ δ₀ n)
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
  have hδτ := hδW n i hi
  have hδ0 := q.delta_pos τ hτ0
  have hΛ : q.recenterConstant * q.delta τ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hδτ (by linarith [q.recenterConstant_ge_four])).trans (hδ₀K n).1
  have hCb : 2 * q.delta τ ^ 2 ≤ Cb n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le hδτ 2) (by norm_num)).trans (hδ₀K n).2
  have hρT := q.neckRadius_pos _ (hTno0 n)
  rw [qsLoc_eq (hc n) hρT (hRρ' n) (hlt n), hsc n i hi b]
  exact Analysis.Estimates.le_mul_of_inv_sq_and_two_mul_sq_le hρT hδ0 (q.neckRadius_pos _ hτ0) le_rfl
    (deltaRho_le_window_two hpc hτ0 (hTno0 n) hw) hCb
    (scale_gt_of_params (records (ind n) i) hΛ b)

end DifferentialGeometry.RicciFlow.LongTime
