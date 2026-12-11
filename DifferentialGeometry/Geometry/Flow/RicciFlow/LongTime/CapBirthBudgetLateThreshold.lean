module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapBirthBudgetCutoffRecords

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_lateLambda (q : Surgery.Topology.CutoffParameters) (hδq : Tendsto q.delta atTop (𝓝 0)) :
    ∃ T : ℝ, ∀ τ : ℝ, T ≤ τ → q.recenterConstant * q.delta τ ≤ 1 / 2 := by
  have hrc : 0 < q.recenterConstant := by linarith [q.recenterConstant_ge_four]
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (hδq.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / (2 * q.recenterConstant) by positivity)))
  refine ⟨T, fun τ hτ => ?_⟩
  have h := hT τ hτ
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

def lateLambdaThr (q : Surgery.Topology.CutoffParameters) (hδq : Tendsto q.delta atTop (𝓝 0)) : ℝ :=
  Classical.choose (exists_lateLambda q hδq)

theorem lateLambda_of_thr (q : Surgery.Topology.CutoffParameters) (hδq : Tendsto q.delta atTop (𝓝 0))
    {τ : ℝ} (hτ : lateLambdaThr q hδq ≤ τ) : q.recenterConstant * q.delta τ ≤ 1 / 2 :=
  Classical.choose_spec (exists_lateLambda q hδq) τ hτ

theorem capBirthScaleBound_of_kernel_delta_and_late_recenter {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q) (hδq : Tendsto q.delta atTop (𝓝 0))
    {Cb δ₀ : ℕ → ℝ} (hδ₀Cb : ∀ n, 2 * δ₀ n ^ 2 ≤ Cb n)
    (hpc : SurgeryParamCompat q 2) (ind : ℕ → ℕ)
    {T₀ c σ L R Tn Tno : ℕ → ℝ} (hT₀Λ : ∀ n, lateLambdaThr q hδq ≤ T₀ n)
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
    lateLambda_of_thr q hδq ((hT₀Λ n).trans ((le_max_left _ _).trans hi))
  have hCb : 2 * q.delta τ ^ 2 ≤ Cb n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le hδτ 2) (by norm_num)).trans (hδ₀Cb n)
  have hρT := q.neckRadius_pos _ (hTno0 n)
  rw [qsLoc_eq (hc n) hρT (hRρ' n) (hlt n), hsc n i hi b]
  exact Analysis.Estimates.le_mul_of_inv_sq_and_two_mul_sq_le hρT hδ0 (q.neckRadius_pos _ hτ0) le_rfl
    (deltaRho_le_window_two hpc hτ0 (hTno0 n) hw) hCb
    (scale_gt_of_params (records (ind n) i) hΛ b)

end DifferentialGeometry.RicciFlow.LongTime
