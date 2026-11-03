module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_integral_mul_of_tendstoUniformlyOn {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {s : Set X} (hs : IsCompact s) {w f g : X → ℝ} (hw : ContinuousOn w s)
    {f_k g_k : ℕ → X → ℝ} (hf : TendstoUniformlyOn f_k f atTop s)
    (hg : TendstoUniformlyOn g_k g atTop s)
    (hfk : ∀ᶠ k in atTop, ContinuousOn (f_k k) s) (hgk : ∀ᶠ k in atTop, ContinuousOn (g_k k) s) :
    IntegrableOn (fun x => w x * f x * g x) s μ ∧
    (∀ᶠ k in atTop, IntegrableOn (fun x => w x * f_k k x * g_k k x) s μ) ∧
    Tendsto (fun k => ∫ x in s, w x * f_k k x * g_k k x ∂μ) atTop
      (𝓝 (∫ x in s, w x * f x * g x ∂μ)) := by
  have hf_cont : ContinuousOn f s := hf.continuousOn hfk.frequently
  have hg_cont : ContinuousOn g s := hg.continuousOn hgk.frequently
  obtain ⟨Cw, hCw⟩ := hs.exists_bound_of_continuousOn hw
  obtain ⟨Cf, hCf⟩ := hs.exists_bound_of_continuousOn hf_cont
  obtain ⟨Cg, hCg⟩ := hs.exists_bound_of_continuousOn hg_cont
  let W : ℝ := max Cw 0
  let F₀ : ℝ := max Cf 0
  let G₀ : ℝ := max Cg 0
  let F : ℝ := F₀ + 1
  let G : ℝ := G₀ + 1
  have hW : ∀ x ∈ s, ‖w x‖ ≤ W := by
    intro x hx
    exact (hCw x hx).trans (le_max_left _ _)
  have hF₀ : ∀ x ∈ s, ‖f x‖ ≤ F₀ := by
    intro x hx
    exact (hCf x hx).trans (le_max_left _ _)
  have hG₀ : ∀ x ∈ s, ‖g x‖ ≤ G₀ := by
    intro x hx
    exact (hCg x hx).trans (le_max_left _ _)
  have hF : ∀ x ∈ s, ‖f x‖ ≤ F := by
    intro x hx
    exact (hF₀ x hx).trans (by dsimp only [F]; linarith)
  have hG : ∀ x ∈ s, ‖g x‖ ≤ G := by
    intro x hx
    exact (hG₀ x hx).trans (by dsimp only [G]; linarith)
  have hFk : ∀ᶠ k in atTop, ∀ x ∈ s, ‖f_k k x‖ ≤ F := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf 1 zero_lt_one] with k hk
    intro x hx
    have hclose : ‖f_k k x - f x‖ < 1 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hk x hx
    calc
      ‖f_k k x‖ = ‖(f_k k x - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ ‖f_k k x - f x‖ + ‖f x‖ := norm_add_le _ _
      _ ≤ F := by linarith [hF₀ x hx, hclose.le]
  have hGk : ∀ᶠ k in atTop, ∀ x ∈ s, ‖g_k k x‖ ≤ G := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg 1 zero_lt_one] with k hk
    intro x hx
    have hclose : ‖g_k k x - g x‖ < 1 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hk x hx
    calc
      ‖g_k k x‖ = ‖(g_k k x - g x) + g x‖ := by rw [sub_add_cancel]
      _ ≤ ‖g_k k x - g x‖ + ‖g x‖ := norm_add_le _ _
      _ ≤ G := by linarith [hG₀ x hx, hclose.le]
  have htarget : IntegrableOn (fun x => w x * f x * g x) s μ :=
    ((hw.mul hf_cont).mul hg_cont).integrableOn_compact hs
  have hsource : ∀ᶠ k in atTop, IntegrableOn (fun x => w x * f_k k x * g_k k x) s μ := by
    filter_upwards [hfk, hgk] with k hkf hkg
    exact ((hw.mul hkf).mul hkg).integrableOn_compact hs
  refine ⟨htarget, hsource, ?_⟩
  have hbound : ∀ᶠ k in atTop, ∀ᵐ x ∂μ.restrict s,
      ‖w x * f_k k x * g_k k x‖ ≤ W * F * G := by
    filter_upwards [hFk, hGk] with k hkf hkg
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hW x hx) (hkf x hx) (norm_nonneg _) (by positivity))
      (hkg x hx) (norm_nonneg _) (mul_nonneg (by positivity) (by positivity))
  have hdom : Integrable (fun _ : X => W * F * G) (μ.restrict s) :=
    integrableOn_const hs.measure_lt_top.ne
  have hmeas : ∀ᶠ k in atTop, AEStronglyMeasurable (fun x => w x * f_k k x * g_k k x)
      (μ.restrict s) := by
    filter_upwards [hfk, hgk] with k hkf hkg
    exact ((hw.mul hkf).mul hkg).aestronglyMeasurable_of_isCompact hs hs.measurableSet
  have hlim : ∀ᵐ x ∂μ.restrict s,
      Tendsto (fun k => w x * f_k k x * g_k k x) atTop
        (𝓝 (w x * f x * g x)) := by
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    exact ((tendsto_const_nhds.mul (hf.tendsto_at hx)).mul (hg.tendsto_at hx))
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => W * F * G)
    hmeas hbound hdom hlim

end DifferentialGeometry.Analysis
