module

public import DifferentialGeometry.Analysis.Sobolev.TranslationEstimate
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Convolution

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem lintegral_rpow_translate_sub_le
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {pr : ℝ} (hpr_ge_one : 1 ≤ pr) (h : E) :
    ∫⁻ x : E, (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr ≤
      ENNReal.ofReal ‖h‖ ^ pr *
        ∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr := by
  classical
  have hpr_pos : 0 < pr := lt_of_lt_of_le zero_lt_one hpr_ge_one
  have hφ_C1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_cast)
  have hφ_diff : Differentiable ℝ φ := hφ_C1.differentiable_one
  have hφ_cont : Continuous φ := hφ_diff.continuous
  have hφ_fderiv_cont : Continuous (fun x => fderiv ℝ φ x) :=
    hφ_C1.continuous_fderiv one_ne_zero
  have hφ_fderiv_norm_cont : Continuous (fun x => ‖fderiv ℝ φ x‖) :=
    hφ_fderiv_cont.norm
  have hfderiv_norm_meas : Measurable (fun x : E => ‖fderiv ℝ φ x‖) :=
    hφ_fderiv_norm_cont.measurable
  have hPointwise :
      ∀ x : E,
        |φ x - φ (x - h)| ^ pr ≤
          ‖h‖ ^ pr *
            ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr :=
    fun x => rpow_abs_sub_translate_le hφ_C1 hpr_ge_one x h
  have hPtENN :
      ∀ x : E,
        (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr ≤
          ENNReal.ofReal ‖h‖ ^ pr *
            ∫⁻ s in Set.Ioc (0 : ℝ) 1,
              (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
    intro x
    have hreal := hPointwise x
    have h_lhs :
        (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr =
          ENNReal.ofReal (|φ x - φ (x - h)| ^ pr) := by
      rw [Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpr_pos.le]
    have hrhs_real_nn :
        0 ≤ ‖h‖ ^ pr *
          ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr := by
      refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) pr) ?_
      refine integral_nonneg ?_
      intro s
      exact Real.rpow_nonneg (norm_nonneg _) pr
    have htrans :
        ENNReal.ofReal (|φ x - φ (x - h)| ^ pr) ≤
          ENNReal.ofReal (‖h‖ ^ pr *
            ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) :=
      ENNReal.ofReal_le_ofReal hreal
    have hrhs_expand :
        ENNReal.ofReal (‖h‖ ^ pr *
            ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) =
          ENNReal.ofReal ‖h‖ ^ pr *
            ENNReal.ofReal
              (∫ s in Set.Ioc (0 : ℝ) 1,
                ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) pr)]
      congr 1
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr_pos.le]
    have hint :
        Integrable (fun s : ℝ => ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr)
          ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
      have hγ_cont : Continuous (fun s : ℝ => x - h + s • h) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hcont :
          Continuous (fun s : ℝ => ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) :=
        ((hφ_fderiv_cont.comp hγ_cont).norm).rpow_const
          (fun _ => Or.inr hpr_pos.le)
      exact hcont.integrableOn_Ioc (a := 0) (b := 1)
    have heq_pt :
        ∀ s : ℝ,
          (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr =
            ENNReal.ofReal (‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) := by
      intro s
      rw [← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr_pos.le]
    have hint_eq :
        ENNReal.ofReal
            (∫ s in Set.Ioc (0 : ℝ) 1,
              ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) =
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun s =>
          Real.rpow_nonneg (norm_nonneg _) pr)]
      refine lintegral_congr_ae ?_
      filter_upwards with s
      exact (heq_pt s).symm
    calc
      (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr
          = ENNReal.ofReal (|φ x - φ (x - h)| ^ pr) := h_lhs
      _ ≤ ENNReal.ofReal (‖h‖ ^ pr *
            ∫ s in Set.Ioc (0 : ℝ) 1,
              ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) := htrans
      _ = ENNReal.ofReal ‖h‖ ^ pr *
            ENNReal.ofReal
              (∫ s in Set.Ioc (0 : ℝ) 1,
                ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) := hrhs_expand
      _ = ENNReal.ofReal ‖h‖ ^ pr *
            ∫⁻ s in Set.Ioc (0 : ℝ) 1,
              (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
            rw [hint_eq]
  have hMeas_pair :
      Measurable
        (Function.uncurry
          fun (x : E) (s : ℝ) =>
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr) := by
    have hp1 : Measurable (fun p : E × ℝ => p.1) := measurable_fst
    have hp2 : Measurable (fun p : E × ℝ => p.2) := measurable_snd
    have hp1' : Measurable (fun p : E × ℝ => p.1 - h) := hp1.sub_const _
    have hp2' : Measurable (fun p : E × ℝ => p.2 • h) :=
      hp2.smul measurable_const
    have hpos : Measurable (fun p : E × ℝ => p.1 - h + p.2 • h) :=
      hp1'.add hp2'
    have hfd_meas : Measurable (fun x : E => fderiv ℝ φ x) :=
      hφ_fderiv_cont.measurable
    have hcomp_meas :
        Measurable (fun p : E × ℝ => fderiv ℝ φ (p.1 - h + p.2 • h)) :=
      hfd_meas.comp hpos
    have henorm :
        Measurable (fun p : E × ℝ =>
          (‖fderiv ℝ φ (p.1 - h + p.2 • h)‖ₑ : ℝ≥0∞)) :=
      hcomp_meas.enorm
    exact henorm.pow_const pr
  have h_lhs_bound :
      ∫⁻ x : E, (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr ≤
        ∫⁻ x : E,
          ENNReal.ofReal ‖h‖ ^ pr *
            ∫⁻ s in Set.Ioc (0 : ℝ) 1,
              (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
    refine lintegral_mono_ae ?_
    filter_upwards with x
    exact hPtENN x
  have h_lhs_step :
      ∫⁻ x : E,
        ENNReal.ofReal ‖h‖ ^ pr *
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr =
      ENNReal.ofReal ‖h‖ ^ pr *
        ∫⁻ x : E,
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
    rw [lintegral_const_mul']
    exact ENNReal.rpow_ne_top_of_nonneg hpr_pos.le ENNReal.ofReal_ne_top
  have hTonelli :
      ∫⁻ x : E,
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr =
        ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          ∫⁻ x : E,
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
    exact lintegral_lintegral_swap hMeas_pair.aemeasurable
  have hTransLint :
      ∀ s : ℝ,
        ∫⁻ x : E, (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr =
          ∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr := by
    intro s
    set y : E := -h + s • h with hy_def
    have hMP_y : MeasurePreserving (fun x : E => x + y) volume volume :=
      measurePreserving_add_right volume y
    have heq :
        ∀ x : E,
          (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr =
            (‖fderiv ℝ φ (x + y)‖ₑ : ℝ≥0∞) ^ pr := by
      intro x
      congr 2
      simp [y, sub_eq_add_neg, add_comm, add_left_comm]
    have hcongr :
        (fun x : E => (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr) =
          (fun x : E => (‖fderiv ℝ φ (x + y)‖ₑ : ℝ≥0∞) ^ pr) := by
      funext x
      exact heq x
    rw [hcongr]
    have hf_meas : Measurable (fun x : E => (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr) :=
      hφ_fderiv_cont.measurable.enorm.pow_const pr
    exact hMP_y.lintegral_comp hf_meas
  have hVol_unit :
      (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = 1 := by
    simp [Real.volume_Ioc]
  have hPostSwap :
      ∫⁻ s in Set.Ioc (0 : ℝ) 1,
        ∫⁻ x : E, (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr =
      ∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr := by
    have hcongr :
        (fun s : ℝ =>
          ∫⁻ x : E, (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr) =
        (fun _ => ∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr) := by
      funext s
      exact hTransLint s
    rw [hcongr]
    rw [lintegral_const]
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp [hVol_unit]
  calc
    ∫⁻ x : E, (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr
        ≤
      ∫⁻ x : E,
        ENNReal.ofReal ‖h‖ ^ pr *
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := h_lhs_bound
    _ = ENNReal.ofReal ‖h‖ ^ pr *
          ∫⁻ x : E,
            ∫⁻ s in Set.Ioc (0 : ℝ) 1,
              (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := h_lhs_step
    _ = ENNReal.ofReal ‖h‖ ^ pr *
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            ∫⁻ x : E,
              (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
          rw [hTonelli]
    _ = ENNReal.ofReal ‖h‖ ^ pr *
          ∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr := by
          rw [hPostSwap]

omit [NeZero d] in
theorem eLpNorm_translate_sub_le_smul_eLpNorm_fderiv
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (h : E) :
    eLpNorm (fun x => φ x - φ (x - h)) p volume ≤
      ENNReal.ofReal ‖h‖ *
        eLpNorm (fun x => ‖fderiv ℝ φ x‖) p volume := by
  exact DifferentialGeometry.Analysis.Sobolev.eLpNorm_sub_translate_le_norm_mul_eLpNorm_fderiv
    (μ := volume) hp_one hp_top (hφ.of_le (by norm_cast)) h

end DifferentialGeometry.Analysis.Sobolev
