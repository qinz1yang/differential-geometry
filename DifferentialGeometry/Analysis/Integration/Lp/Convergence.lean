module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.UniformConvergence

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem tendsto_eLpNorm_of_tendstoUniformlyOn_of_support_subset
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {K : Set X} (hK : MeasurableSet K) (hKμ : μ K < ∞)
    {g : ℕ → X → ℝ} {g_lim : X → ℝ}
    (hg : ∀ n, Continuous (g n)) (hg_lim : Continuous g_lim)
    (hsupp : ∀ n, ∀ x ∉ K, g n x = 0)
    (hsupp_lim : ∀ x ∉ K, g_lim x = 0)
    (hunif : TendstoUniformlyOn g g_lim atTop K) :
    Tendsto (fun n => eLpNorm (fun x => g n x - g_lim x) p μ) atTop (𝓝 0) := by
  classical
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0] at hp1
    exact absurd hp1 (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0)
  have hp_real_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne hptop
  have hp_inv_nn : 0 ≤ p.toReal⁻¹ := inv_nonneg.mpr hp_real_pos.le
  have h_diff_support : ∀ k, ∀ x, x ∉ K → (g k x - g_lim x) = 0 := by
    intro k x hx
    rw [hsupp k x hx, hsupp_lim x hx, sub_zero]
  have h_diff_cont : ∀ k, Continuous (fun x => g k x - g_lim x) := fun k =>
    (hg k).sub hg_lim
  have hg_uniform_metric :
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, dist (g_lim x) (g k x) < ε :=
    Metric.tendstoUniformlyOn_iff.mp hunif
  have h_eLp_le : ∀ k, ∀ ε : ℝ, 0 < ε →
      (∀ x, ‖g k x - g_lim x‖ ≤ ε) →
        eLpNorm (fun x => g k x - g_lim x) p μ ≤
          (μ K) ^ (p.toReal⁻¹) * ENNReal.ofReal ε := by
    intro k ε hε hbnd
    have hindicator :
        (fun x => g k x - g_lim x) = K.indicator (fun x => g k x - g_lim x) := by
      funext x
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, h_diff_support k x hx]
    rw [hindicator]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet]
    have hbnd_ae : ∀ᵐ x ∂(μ.restrict K), ‖g k x - g_lim x‖ ≤ ε :=
      Filter.Eventually.of_forall hbnd
    have h_le := eLpNorm_le_of_ae_bound (μ := μ.restrict K)
      (p := p) (h_diff_cont k).aestronglyMeasurable hbnd_ae
    have h_univ : (μ.restrict K) Set.univ = μ K := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [h_univ] at h_le
    exact h_le
  have hsup : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x, ‖g k x - g_lim x‖ ≤ ε := by
    intro ε hε
    have hev := hg_uniform_metric ε hε
    filter_upwards [hev] with k hk x
    by_cases hx : x ∈ K
    · have hd := hk x hx
      have : ‖g_lim x - g k x‖ < ε := by
        rw [Real.dist_eq] at hd
        rw [Real.norm_eq_abs]
        exact hd
      have heq : ‖g k x - g_lim x‖ = ‖g_lim x - g k x‖ := by
        rw [show g k x - g_lim x = -(g_lim x - g k x) from by ring, norm_neg]
      rw [heq]
      exact this.le
    · rw [h_diff_support k x hx]
      simpa using hε.le
  set M : ℝ≥0∞ := (μ K) ^ (p.toReal⁻¹) with hM_def
  have hM_lt_top : M < ∞ := by
    rw [hM_def]
    exact ENNReal.rpow_lt_top_of_nonneg hp_inv_nn hKμ.ne
  have h_main_bnd : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      eLpNorm (fun x => g k x - g_lim x) p μ ≤ M * ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hsup ε hε] with k hbnd
    exact h_eLp_le k ε hε hbnd
  rw [ENNReal.tendsto_atTop_zero]
  intro ε_top hε_top
  by_cases hM_zero : M = 0
  · have h := h_main_bnd 1 (by norm_num)
    rcases (Filter.eventually_atTop).mp h with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [hM_zero, zero_mul] at this
    exact this.trans bot_le
  · have hM_pos : 0 < M := pos_iff_ne_zero.mpr hM_zero
    set ε_e : ℝ≥0∞ := ε_top / M with hε_e_def
    have hε_e_pos : 0 < ε_e := by
      rw [hε_e_def]
      exact ENNReal.div_pos hε_top.ne' hM_lt_top.ne
    by_cases hε_e_top : ε_e = ∞
    · have hε_top_top : ε_top = ∞ := by
        by_contra hne
        have : ε_e < ∞ := by
          rw [hε_e_def]
          exact ENNReal.div_lt_top hne hM_zero
        exact this.ne hε_e_top
      refine ⟨0, fun n _ => ?_⟩
      rw [hε_top_top]
      exact le_top
    · set ε_real : ℝ := ε_e.toReal with hε_real_def
      have hε_real_pos : 0 < ε_real := ENNReal.toReal_pos hε_e_pos.ne' hε_e_top
      have h_M_eps : M * ENNReal.ofReal ε_real = ε_top := by
        rw [hε_real_def]
        rw [ENNReal.ofReal_toReal hε_e_top]
        rw [hε_e_def]
        rw [ENNReal.mul_div_cancel hM_zero hM_lt_top.ne]
      have hev := h_main_bnd ε_real hε_real_pos
      rcases (Filter.eventually_atTop).mp hev with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      rw [← h_M_eps]
      exact this

end DifferentialGeometry.Analysis
