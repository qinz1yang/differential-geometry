module

public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import DifferentialGeometry.Analysis.Sobolev.Tools.Translation
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Metric Function
open scoped ENNReal NNReal Convolution Pointwise

namespace MeasureTheory

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem tendsto_eLpNorm_translate_sub_of_memLp
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : E → ℝ} (hf : MemLp f p (volume : Measure E)) :
    Filter.Tendsto (fun h : E => eLpNorm (fun x => f (x - h) - f x) p volume)
      (𝓝 0) (𝓝 0) := by
  classical
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε_pos
  have hε_quart_pos : 0 < (ε : ℝ≥0∞) / 4 := by
    refine ENNReal.div_pos ?_ (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
    exact hε_pos.ne'
  by_cases hε_top : ε = ∞
  · refine Filter.Eventually.of_forall ?_
    intro h
    rw [hε_top]; exact le_top
  have hε_real_pos : 0 < ε.toReal := ENNReal.toReal_pos hε_pos.ne' hε_top
  set εR : ℝ := ε.toReal with hεR_def
  have h_εR_eq : ε = ENNReal.ofReal εR := (ENNReal.ofReal_toReal hε_top).symm
  have h_quart_pos : 0 < εR / 4 := by linarith
  have h_quart_eq : ENNReal.ofReal (εR / 4) ≤ ε := by
    rw [h_εR_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  obtain ⟨g, hg_compact, hg_smooth, hg_diff⟩ :=
    hf.exist_eLpNorm_sub_le hp_top hp_one h_quart_pos
  set Cgrad : ℝ≥0∞ := eLpNorm (fun x => ‖fderiv ℝ g x‖) p volume with hCgrad_def
  have hCgrad_lt_top : Cgrad < ∞ := by
    have h_grad_compact : HasCompactSupport (fderiv ℝ g) := hg_compact.fderiv ℝ
    have h_grad_cont : Continuous (fderiv ℝ g) :=
      hg_smooth.continuous_fderiv (by simp)
    have h_norm_cont : Continuous (fun x => ‖fderiv ℝ g x‖) := h_grad_cont.norm
    have h_norm_compact : HasCompactSupport (fun x => ‖fderiv ℝ g x‖) := by
      apply HasCompactSupport.intro h_grad_compact.isCompact
      intro x hx
      have : fderiv ℝ g x = 0 := by
        by_contra h
        exact hx (subset_tsupport _ (Function.mem_support.mpr h))
      rw [this]
      simp
    exact (h_norm_cont.memLp_of_hasCompactSupport
      (μ := (volume : Measure E)) h_norm_compact).eLpNorm_lt_top
  have hCgrad_ne_top : Cgrad ≠ ∞ := hCgrad_lt_top.ne
  have h_target : Filter.Tendsto (fun h : E =>
      ENNReal.ofReal ‖h‖ * Cgrad +
        ENNReal.ofReal (εR / 4) + ENNReal.ofReal (εR / 4))
      (𝓝 0) (𝓝 (0 * Cgrad + ENNReal.ofReal (εR / 4) + ENNReal.ofReal (εR / 4))) := by
    have h_norm_tendsto : Filter.Tendsto (fun h : E => ENNReal.ofReal ‖h‖)
        (𝓝 0) (𝓝 (ENNReal.ofReal 0)) := by
      have : Continuous (fun h : E => ENNReal.ofReal ‖h‖) :=
        ENNReal.continuous_ofReal.comp continuous_norm
      simpa [norm_zero] using this.tendsto 0
    have h1 : Filter.Tendsto (fun h : E => ENNReal.ofReal ‖h‖ * Cgrad) (𝓝 0)
        (𝓝 (ENNReal.ofReal 0 * Cgrad)) :=
      ENNReal.Tendsto.mul_const h_norm_tendsto (Or.inr hCgrad_ne_top)
    simpa [ENNReal.ofReal_zero] using
      ((h1.add tendsto_const_nhds).add tendsto_const_nhds)
  have h_lim_lt : 0 * Cgrad + ENNReal.ofReal (εR / 4) + ENNReal.ofReal (εR / 4)
      < ε := by
    rw [zero_mul, zero_add]
    rw [h_εR_eq]
    rw [← ENNReal.ofReal_add (le_of_lt h_quart_pos) (le_of_lt h_quart_pos)]
    rw [ENNReal.ofReal_lt_ofReal_iff hε_real_pos]
    linarith
  have h_eventually :
      ∀ᶠ h : E in 𝓝 0,
        ENNReal.ofReal ‖h‖ * Cgrad +
          ENNReal.ofReal (εR / 4) + ENNReal.ofReal (εR / 4) ≤ ε := by
    have h_lt := h_target.eventually_lt_const h_lim_lt
    exact h_lt.mono fun h hh => le_of_lt hh
  filter_upwards [h_eventually] with h hh
  set G : E → ℝ := fun x => f (x - h) - f x with hG_def
  set A : E → ℝ := fun x => f (x - h) - g (x - h) with hA_def
  set B : E → ℝ := fun x => g (x - h) - g x with hB_def
  set C : E → ℝ := fun x => g x - f x with hC_def
  have hG_eq : G = fun x => A x + B x + C x := by
    funext x; simp only [G, A, B, C]; ring
  have hf_aem : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hg_aem : AEStronglyMeasurable g volume :=
    hg_smooth.continuous.aestronglyMeasurable
  have h_triangle1 : eLpNorm (fun x => A x + B x + C x) p volume
      ≤ eLpNorm (fun x => A x + B x) p volume + eLpNorm C p volume := by
    have := eLpNorm_add_le (μ := (volume : Measure E)) (p := p)
      (f := fun x => A x + B x) (g := fun x => C x) hp_one
    have heq : ((fun x => A x + B x) + (fun x : E => C x)) =
        fun x => A x + B x + C x := by funext x; rfl
    rw [heq] at this
    exact this
  have h_triangle2 : eLpNorm (fun x => A x + B x) p volume
      ≤ eLpNorm A p volume + eLpNorm B p volume := by
    have := eLpNorm_add_le (μ := (volume : Measure E)) (p := p)
      (f := fun x => A x) (g := fun x => B x) hp_one
    have heq : ((fun x : E => A x) + (fun x => B x)) =
        fun x => A x + B x := by funext x; rfl
    rw [heq] at this
    exact this
  have hA_norm : eLpNorm A p volume = eLpNorm (fun x => f x - g x) p volume := by
    have hMP : MeasurePreserving (fun x : E => x - h) volume volume := by
      have h_neg : MeasurePreserving (fun x : E => x + (-h)) volume volume :=
        measurePreserving_add_right volume (-h)
      have heq : (fun x : E => x - h) = (fun x : E => x + (-h)) := by
        funext t; rw [sub_eq_add_neg]
      rw [heq]
      exact h_neg
    have h_aem : AEStronglyMeasurable (fun x => f x - g x) volume :=
      hf_aem.sub hg_aem
    have := eLpNorm_comp_measurePreserving (p := p) (g := fun x => f x - g x) h_aem hMP
    have heq : (fun x => f x - g x) ∘ (fun x : E => x - h) = A := by
      funext x; simp [A, Function.comp]
    rw [heq] at this
    exact this
  have hA_le : eLpNorm A p volume ≤ ENNReal.ofReal (εR / 4) := by
    rw [hA_norm]
    have h_eq : (fun x => f x - g x) = (f - g : E → ℝ) := rfl
    rw [h_eq]
    exact hg_diff
  have hC_le : eLpNorm C p volume ≤ ENNReal.ofReal (εR / 4) := by
    have heq : C = -((f - g : E → ℝ)) := by
      funext x; simp only [C, Pi.neg_apply, Pi.sub_apply]; ring
    rw [heq, eLpNorm_neg]
    exact hg_diff
  have hB_le : eLpNorm B p volume ≤ ENNReal.ofReal ‖h‖ * Cgrad := by
    have hBA : B = -(fun x => g x - g (x - h)) := by
      funext x; simp only [B, Pi.neg_apply]; ring
    rw [hBA, eLpNorm_neg]
    exact DifferentialGeometry.Analysis.Sobolev.eLpNorm_translate_sub_le_smul_eLpNorm_fderiv
      hp_one hp_top hg_smooth h
  rw [hG_eq]
  refine (h_triangle1.trans ?_).trans hh
  refine (add_le_add h_triangle2 hC_le).trans ?_
  refine (add_le_add (add_le_add hA_le hB_le) (le_refl _)).trans ?_
  rw [show ENNReal.ofReal (εR / 4) + ENNReal.ofReal ‖h‖ * Cgrad +
        ENNReal.ofReal (εR / 4) =
      ENNReal.ofReal ‖h‖ * Cgrad +
        ENNReal.ofReal (εR / 4) + ENNReal.ofReal (εR / 4) by ring]

end MeasureTheory
