module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Order.Filter.IsBounded
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import DifferentialGeometry.Analysis.Integration.Integral.QuadraticDerivative
public import DifferentialGeometry.Analysis.Sobolev.Interpolation.AnnulusEnergy
public import DifferentialGeometry.Topology.MetricSpace.CompactInterpolation
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import DifferentialGeometry.Analysis.Calculus.Derivative.DifferentialComparison
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

section
noncomputable section

open MeasureTheory Set Filter

open scoped Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem exists_le_integral_sum_of_ae
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∃ x, P x ∧ f x ≤ (∫ y, f y ∂μ) + ∫ y, g y ∂μ ∧
      g x ≤ (∫ y, f y ∂μ) + ∫ y, g y ∂μ := by
  let N : Set X := {x | ¬ (P x ∧ 0 ≤ f x ∧ 0 ≤ g x)}
  have hN : μ N = 0 := by
    apply ae_iff.mp
    filter_upwards [hP, hf0, hg0] with x hx hf' hg'
    exact ⟨hx, hf', hg'⟩
  obtain ⟨x, hxN, hx⟩ := exists_notMem_null_le_integral (hf.add hg) hN
  have hp : P x ∧ 0 ≤ f x ∧ 0 ≤ g x := by simpa only [N, mem_ofPred_eq, not_not] using hxN
  simp only [Pi.add_apply] at hx
  rw [integral_add hf hg] at hx
  exact ⟨x, hp.1, (le_add_of_nonneg_right hp.2.2).trans hx,
    (le_add_of_nonneg_left hp.2.1).trans hx⟩

theorem exists_energy_and_scaled_error_le_integral_sum
    {e d : X → ℝ} (he : Integrable e μ) (hd : Integrable d μ)
    (he0 : 0 ≤ᵐ[μ] e) (hd0 : 0 ≤ᵐ[μ] d) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x, P x ∧ e x ≤ (∫ y, e y ∂μ) + δ⁻¹ * ∫ y, d y ∂μ ∧
      d x ≤ δ * (∫ y, e y ∂μ) + ∫ y, d y ∂μ := by
  obtain ⟨x, hx, he', hd'⟩ := exists_le_integral_sum_of_ae he (hd.const_mul δ⁻¹) he0
    (hd0.mono fun x hx => mul_nonneg (inv_nonneg.mpr hδ.le) hx) hP
  rw [integral_const_mul] at he' hd'
  refine ⟨x, hx, he', ?_⟩
  have h := mul_le_mul_of_nonneg_left hd' hδ.le
  rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at h
  calc
    d x ≤ δ * ((∫ y, e y ∂μ) + δ⁻¹ * ∫ y, d y ∂μ) := h
    _ = _ := by rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]

theorem exists_tendsto_zero_and_eventually_le_of_scaled_integral
    {e d : ℕ → X → ℝ} (he : ∀ n, Integrable (e n) μ) (hd : ∀ n, Integrable (d n) μ)
    (he0 : ∀ n, 0 ≤ᵐ[μ] e n) (hd0 : ∀ n, 0 ≤ᵐ[μ] d n)
    {P : ℕ → X → Prop} (hP : ∀ n, ∀ᵐ x ∂μ, P n x)
    {B : ℝ} (hB : ∀ n, (∫ y, e n y ∂μ) ≤ B)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hscaled : Tendsto (fun n => (δ n)⁻¹ * ∫ y, d n y ∂μ) atTop (𝓝 0)) :
    ∃ x : ℕ → X, (∀ n, P n (x n)) ∧
      Tendsto (fun n => d n (x n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, e n (x n) ≤ B + 1 := by
  classical
  have hselect (n : ℕ) := exists_energy_and_scaled_error_le_integral_sum (he n) (hd n)
    (he0 n) (hd0 n) ((hP n).and (hd0 n)) (hδ n)
  choose x hx hxe hxd using hselect
  refine ⟨x, fun n => (hx n).1, ?_, ?_⟩
  · have hD : Tendsto (fun n => ∫ y, d n y ∂μ) atTop (𝓝 0) := by
      have h := hδ0.mul hscaled
      simpa only [← mul_assoc, mul_inv_cancel₀ (hδ _).ne', one_mul, mul_zero] using h
    have hupper : Tendsto (fun n => δ n * B + ∫ y, d n y ∂μ) atTop (𝓝 0) := by
      simpa only [zero_mul, zero_add] using (hδ0.mul_const B).add hD
    exact squeeze_zero (fun n => (hx n).2)
      (fun n => (hxd n).trans (add_le_add (mul_le_mul_of_nonneg_left (hB n)
        (hδ n).le) le_rfl)) hupper
  · filter_upwards [hscaled.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hn
    exact (hxe n).trans (add_le_add (hB n) hn)

theorem exists_tendsto_zero_and_eventually_le_of_integral
    {e d : ℕ → X → ℝ} (he : ∀ n, Integrable (e n) μ) (hd : ∀ n, Integrable (d n) μ)
    (he0 : ∀ n, 0 ≤ᵐ[μ] e n) (hd0 : ∀ n, 0 ≤ᵐ[μ] d n)
    {P : ℕ → X → Prop} (hP : ∀ n, ∀ᵐ x ∂μ, P n x)
    {B : ℝ} (hB : ∀ n, (∫ y, e n y ∂μ) ≤ B)
    (hD : Tendsto (fun n => ∫ y, d n y ∂μ) atTop (𝓝 0)) :
    ∃ x : ℕ → X, (∀ n, P n (x n)) ∧
      Tendsto (fun n => d n (x n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, e n (x n) ≤ B + 1 := by
  let δ : ℕ → ℝ := fun n => Real.sqrt (∫ y, d n y ∂μ) + 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, Real.sqrt_zero, zero_add] using
      hD.sqrt.add (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  apply exists_tendsto_zero_and_eventually_le_of_scaled_integral he hd he0 hd0 hP hB hδ hδ0
  have hn (n : ℕ) : 0 ≤ ∫ y, d n y ∂μ := integral_nonneg_of_ae (hd0 n)
  apply squeeze_zero (fun n => mul_nonneg (inv_nonneg.mpr (hδ n).le) (hn n))
    (fun n => ?_) (by simpa only [Real.sqrt_zero] using hD.sqrt)
  rw [inv_mul_le_iff₀ (hδ n)]
  dsimp [δ]
  rw [add_mul, Real.mul_self_sqrt (hn n)]
  exact le_add_of_nonneg_right (by positivity)

end MeasureTheory

end

noncomputable section

open MeasureTheory Set Filter

open scoped Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem exists_tendsto_zero_and_eventually_le_of_finite_integral
    [IsFiniteMeasure μ] [NeZero μ]
    {e d : ℕ → X → ℝ} (he : ∀ n, Integrable (e n) μ) (hd : ∀ n, Integrable (d n) μ)
    (he0 : ∀ n, 0 ≤ᵐ[μ] e n) (hd0 : ∀ n, 0 ≤ᵐ[μ] d n)
    {P : ℕ → X → Prop} (hP : ∀ n, ∀ᵐ x ∂μ, P n x)
    {B : ℝ} (hB : ∀ n, (∫ y, e n y ∂μ) ≤ B)
    (hD : Tendsto (fun n => ∫ y, d n y ∂μ) atTop (𝓝 0)) :
    ∃ x : ℕ → X, (∀ n, P n (x n)) ∧
      Tendsto (fun n => d n (x n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, e n (x n) ≤ (μ.real univ)⁻¹ * B + 1 := by
  let ν : Measure X := (μ univ)⁻¹ • μ
  have hE (n : ℕ) : (∫ y, e n y ∂ν) ≤ (μ.real univ)⁻¹ * B := by
    change (⨍ y, e n y ∂μ) ≤ _
    rw [average_eq, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB n) (inv_nonneg.mpr (measureReal_nonneg))
  have hD' : Tendsto (fun n => ∫ y, d n y ∂ν) atTop (𝓝 0) := by
    change Tendsto (fun n => ⨍ y, d n y ∂μ) atTop (𝓝 0)
    simp_rw [average_eq, smul_eq_mul]
    simpa only [mul_zero] using hD.const_mul (μ.real univ)⁻¹
  exact exists_tendsto_zero_and_eventually_le_of_integral
    (fun n => (he n).to_average) (fun n => (hd n).to_average)
    (fun n => Measure.ae_smul_measure (he0 n) _) (fun n => Measure.ae_smul_measure (hd0 n) _)
    (fun n => Measure.ae_smul_measure (hP n) _) hE hD'

end MeasureTheory

end
end

section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private theorem memLp_Icc_of_lipschitz {f : ℝ → F} {K : ℝ≥0}
    (hf : LipschitzWith K f) : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  let : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  obtain ⟨R, hR⟩ := (isCompact_Icc.image hf.continuous).isBounded.exists_norm_le
  apply MemLp.of_bound hf.continuous.aestronglyMeasurable R
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hR (f x) (mem_image_of_mem f hx)

private theorem memLp_deriv_Icc_of_lipschitz {f : ℝ → F} {K : ℝ≥0}
    (hf : LipschitzWith K f) : MemLp (deriv f) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  let : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  exact MemLp.of_bound (aestronglyMeasurable_deriv f _) K
    (Eventually.of_forall fun x => norm_deriv_le_of_lipschitz hf)

private theorem norm_sq_le_integral_norm_sq_add_deriv_of_lipschitz_real
    {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖f x‖ ^ 2 ≤ (∫ t in Icc (0 : ℝ) 1, ‖f t‖ ^ 2) +
      2 * Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖f t‖ ^ 2) *
        Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖deriv f t‖ ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let q (t : ℝ) := ‖f t‖ ^ 2
  let p (t : ℝ) := ‖f t‖ * ‖deriv f t‖
  have hfm : MemLp f 2 μ := memLp_Icc_of_lipschitz hf
  have hdfm : MemLp (deriv f) 2 μ := memLp_deriv_Icc_of_lipschitz hf
  have hp : Integrable p μ := hfm.norm.integrable_mul hdfm.norm
  have hqm : Integrable q μ :=
    (memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).mp hfm
  have hqd : deriv q =ᵐ[volume] fun t => 2 * inner ℝ (f t) (deriv f t) := by
    filter_upwards [hf.ae_differentiableAt_real] with t ht
    exact ht.hasDerivAt.norm_sq.deriv
  have hholder : (∫ t, p t ∂μ) ≤
      Real.sqrt (∫ t, q t ∂μ) * Real.sqrt (∫ t, ‖deriv f t‖ ^ 2 ∂μ) := by
    have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hfm
    have hdf' : MemLp (deriv f) (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hdfm
    have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hdf'
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h
  have hpoint (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      q x ≤ q y + 2 * ∫ t, p t ∂μ := by
    have hnormac : AbsolutelyContinuousOnInterval (fun t => ‖f t‖) y x :=
      (lipschitzWith_one_norm.comp hf).lipschitzOnWith.absolutelyContinuousOnInterval
    have hqac : AbsolutelyContinuousOnInterval q y x := by
      convert hnormac.mul hnormac using 1
      funext t
      simp only [q, pow_two, Pi.mul_apply]
    have heq : q x - q y = ∫ t in y..x, 2 * inner ℝ (f t) (deriv f t) := by
      rw [← hqac.integral_deriv_eq_sub]
      exact intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae hqd)
    have hsub : uIoc y x ⊆ Icc (0 : ℝ) 1 :=
      uIoc_subset_uIcc.trans (uIcc_subset_Icc hy hx)
    have hp' : IntegrableOn p (uIoc y x) :=
      (show IntegrableOn p (Icc (0 : ℝ) 1) volume from hp).mono_set hsub
    have hi : IntegrableOn (fun t => 2 * inner ℝ (f t) (deriv f t)) (uIoc y x) := by
      apply (hp'.const_mul 2).mono'
        (((hfm.aestronglyMeasurable.inner hdfm.aestronglyMeasurable).const_mul 2).mono_measure
          (Measure.restrict_mono hsub le_rfl))
      exact Eventually.of_forall fun t => by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
    have hnorm : |q x - q y| ≤ 2 * ∫ t, p t ∂μ := by
      rw [heq, ← Real.norm_eq_abs]
      calc
        _ ≤ ∫ t in uIoc y x, ‖2 * inner ℝ (f t) (deriv f t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ t in uIoc y x, 2 * p t := by
          apply integral_mono_ae hi.norm (hp'.const_mul 2)
          exact Eventually.of_forall fun t => by
            change ‖2 * inner ℝ (f t) (deriv f t)‖ ≤ 2 * (‖f t‖ * ‖deriv f t‖)
            rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
        _ = 2 * ∫ t in uIoc y x, p t := integral_const_mul _ _
        _ ≤ 2 * ∫ t, p t ∂μ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact setIntegral_mono_set hp
            (Eventually.of_forall fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _))
            hsub.eventuallyLE
    linarith [le_abs_self (q x - q y)]
  have hbound : q x ≤ (∫ t, q t ∂μ) + 2 * ∫ t, p t ∂μ := by
    have h := setIntegral_mono_on
      (integrableOn_const (by simp : volume (Icc (0 : ℝ) 1) ≠ ∞))
      (hqm.add (integrableOn_const (by simp : volume (Icc (0 : ℝ) 1) ≠ ∞)))
      measurableSet_Icc hpoint
    change (∫ _ in Icc (0 : ℝ) 1, q x) ≤
      ∫ t in Icc (0 : ℝ) 1, q t + 2 * ∫ s, p s ∂μ at h
    rw [integral_add hqm (integrableOn_const (by simp)), setIntegral_const,
      setIntegral_const] at h
    simpa only [Measure.real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul] using h
  exact hbound.trans (by
    change (∫ t, q t ∂μ) + 2 * ∫ t, p t ∂μ ≤ _
    nlinarith only [hholder])

private theorem norm_deriv_norm_le_ae_of_lipschitz
    {f : ℝ → F} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∀ᵐ t ∂volume, ‖deriv (fun s => ‖f s‖) t‖ ≤ ‖deriv f t‖ := by
  have hr := lipschitzWith_one_norm.comp hf
  filter_upwards [hf.ae_differentiableAt_real, hr.ae_differentiableAt_real] with t ht hrt
  have h := DifferentialGeometry.Analysis.norm_differential_comp_le
    ht.hasFDerivAt hrt.hasFDerivAt lipschitzWith_one_norm (1 : ℝ)
  simpa only [fderiv_apply_one_eq_deriv, NNReal.coe_one, one_mul, Function.comp_def] using h

theorem norm_sq_le_integral_norm_sq_add_deriv_of_lipschitz
    {f : ℝ → F} {K : ℝ≥0} (hf : LipschitzWith K f)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖f x‖ ^ 2 ≤ (∫ t in Icc (0 : ℝ) 1, ‖f t‖ ^ 2) +
      2 * Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖f t‖ ^ 2) *
        Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖deriv f t‖ ^ 2) := by
  have hr := lipschitzWith_one_norm.comp hf
  have hm := memLp_deriv_Icc_of_lipschitz hf
  have hrm := memLp_deriv_Icc_of_lipschitz hr
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hri := (memLp_two_iff_integrable_sq_norm hrm.aestronglyMeasurable).mp hrm
  have he : (∫ t in Icc (0 : ℝ) 1, ‖deriv (fun s => ‖f s‖) t‖ ^ 2) ≤
      ∫ t in Icc (0 : ℝ) 1, ‖deriv f t‖ ^ 2 := by
    apply integral_mono_ae hri hi
    filter_upwards [ae_restrict_of_ae (norm_deriv_norm_le_ae_of_lipschitz hf)] with t ht
    exact pow_le_pow_left₀ (norm_nonneg _) ht 2
  have h := norm_sq_le_integral_norm_sq_add_deriv_of_lipschitz_real hr hx
  simp only [Function.comp_def, norm_norm] at h
  apply h.trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

theorem norm_sub_sq_le_integral_norm_sub_sq_add_deriv_of_lipschitz
    {a b : ℝ → F} {K L : ℝ≥0} (ha : LipschitzWith K a) (hb : LipschitzWith L b)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖a x - b x‖ ^ 2 ≤ (∫ t in Icc (0 : ℝ) 1, ‖a t - b t‖ ^ 2) +
      2 * Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖a t - b t‖ ^ 2) *
        Real.sqrt (2 * ∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2 + ‖deriv b t‖ ^ 2) := by
  have ham := memLp_deriv_Icc_of_lipschitz ha
  have hbm := memLp_deriv_Icc_of_lipschitz hb
  have habm := memLp_deriv_Icc_of_lipschitz (ha.sub hb)
  have hai := (memLp_two_iff_integrable_sq_norm ham.aestronglyMeasurable).mp ham
  have hbi := (memLp_two_iff_integrable_sq_norm hbm.aestronglyMeasurable).mp hbm
  have habi := (memLp_two_iff_integrable_sq_norm habm.aestronglyMeasurable).mp habm
  have he : (∫ t in Icc (0 : ℝ) 1, ‖deriv (fun t => a t - b t) t‖ ^ 2) ≤
      2 * ∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2 + ‖deriv b t‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono_ae habi ((hai.add hbi).const_mul 2)
    filter_upwards [ae_restrict_of_ae ha.ae_differentiableAt_real,
      ae_restrict_of_ae hb.ae_differentiableAt_real] with t hat hbt
    change ‖deriv (fun t => a t - b t) t‖ ^ 2 ≤
      2 * (‖deriv a t‖ ^ 2 + ‖deriv b t‖ ^ 2)
    rw [deriv_fun_sub hat hbt]
    have hnorm := norm_sub_le (deriv a t) (deriv b t)
    nlinarith [norm_nonneg (deriv a t - deriv b t),
      norm_nonneg (deriv a t), norm_nonneg (deriv b t),
      sq_nonneg (‖deriv a t‖ - ‖deriv b t‖)]
  apply (norm_sq_le_integral_norm_sq_add_deriv_of_lipschitz (ha.sub hb) hx).trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

theorem tendstoUniformlyOn_sub_zero_of_tendsto_integral_norm_sub_sq_of_deriv_bound
    (a b : ℕ → ℝ → F) (K L : ℕ → ℝ≥0)
    (ha : ∀ n, LipschitzWith (K n) (a n)) (hb : ∀ n, LipschitzWith (L n) (b n))
    {D : ℝ} (hD : ∀ n,
      (∫ t in Icc (0 : ℝ) 1, ‖deriv (a n) t‖ ^ 2 + ‖deriv (b n) t‖ ^ 2) ≤ D)
    (hlim : Tendsto (fun n => ∫ t in Icc (0 : ℝ) 1, ‖a n t - b n t‖ ^ 2)
      atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n t => a n t - b n t) (fun _ => 0) atTop (Icc (0 : ℝ) 1) := by
  let I (n : ℕ) := ∫ t in Icc (0 : ℝ) 1, ‖a n t - b n t‖ ^ 2
  let R (n : ℕ) := I n + 2 * Real.sqrt (I n) * Real.sqrt (2 * D)
  have hR : Tendsto R atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    simpa only [R, I, Function.comp_def, Real.sqrt_zero, mul_zero, zero_mul, add_zero] using
      hlim.add ((hs.const_mul 2).mul_const (Real.sqrt (2 * D)))
  have hbnd (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ‖a n x - b n x‖ ^ 2 ≤ R n := by
    apply (norm_sub_sq_le_integral_norm_sub_sq_add_deriv_of_lipschitz (ha n) (hb n) hx).trans
    dsimp only [R, I]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hD n) (by norm_num))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [((tendsto_order.1 hR).2 (ε ^ 2) (sq_pos_of_pos hε))] with n hn
  intro x hx
  have hs := (hbnd n x hx).trans_lt hn
  simpa only [dist_zero_left, norm_neg] using (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hs

end DifferentialGeometry.Analysis.Sobolev
end
end


noncomputable section

open Set MeasureTheory Filter
open scoped NNReal Topology

namespace DifferentialGeometry.Analysis

private theorem lipschitzWith_circle_parameter (ρ : ℝ) :
    LipschitzWith ⟨2 * Real.pi * |ρ|, by positivity⟩
      (fun t : ℝ => circleMap 0 ρ (2 * Real.pi * t - Real.pi)) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => circleMap 0 ρ (2 * Real.pi * t - Real.pi))
      ((2 * Real.pi) • (circleMap 0 ρ (2 * Real.pi * t - Real.pi) * Complex.I)) t := by
    have hθ : HasDerivAt (fun t : ℝ => 2 * Real.pi * t - Real.pi) (2 * Real.pi) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sub_const Real.pi
    exact (hasDerivAt_circleMap 0 ρ (2 * Real.pi * t - Real.pi)).scomp t hθ
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hd t).differentiableAt)
  intro t
  change ‖deriv (fun t : ℝ => circleMap 0 ρ (2 * Real.pi * t - Real.pi)) t‖ ≤ _
  rw [(hd t).deriv]
  simp [abs_of_pos Real.pi_pos]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem integrableOn_norm_deriv_sq_of_lipschitz
    {f : ℝ → F} {C : ℝ≥0} (hf : LipschitzWith C f) :
    IntegrableOn (fun t => ‖deriv f t‖ ^ 2) (Icc (0 : ℝ) 1) := by
  have hm : MemLp (deriv f) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound (aestronglyMeasurable_deriv f _) C
      (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hf)
  exact hm.norm.integrable_sq

private theorem integrableOn_norm_fderiv_sq_annulus_of_lipschitz
    {f : ℂ → F} {C : ℝ≥0} (hf : LipschitzWith C f) (r R : ℝ) :
    IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) {z : ℂ | ‖z‖ ∈ Icc r R} := by
  have hs : {z : ℂ | ‖z‖ ∈ Icc r R} ⊆ Metric.closedBall 0 R := by
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
  apply IntegrableOn.of_bound
    ((measure_mono hs).trans_lt (isCompact_closedBall (0 : ℂ) R).measure_lt_top)
    ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable ((C : ℝ) ^ 2)
  exact Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) 2

theorem exists_circle_radii_tendstoUniformlyOn_sub_zero
    (u v : ℕ → ℂ → F) (Ku Kv : ℕ → ℝ≥0)
    (hu : ∀ n, LipschitzWith (Ku n) (u n)) (hv : ∀ n, LipschitzWith (Kv n) (v n))
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hgap : Tendsto (fun n => ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
      ‖u n z - v n z‖ ^ 2) atTop (𝓝 0))
    {B : ℝ} (henergy : ∀ n, (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
      ‖fderiv ℝ (u n) z‖ ^ 2 + ‖fderiv ℝ (v n) z‖ ^ 2) ≤ B) :
    ∃ (ρ : ℕ → ℝ) (D : ℝ), (∀ n, ρ n ∈ Icc r R) ∧
      Tendsto (fun n => ∫ t in Icc (0 : ℝ) 1,
        ‖u n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi)) -
          v n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi))‖ ^ 2) atTop (𝓝 0) ∧
      (∀ n, (∫ t in Icc (0 : ℝ) 1,
        ‖deriv (fun t => u n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi))) t‖ ^ 2 +
          ‖deriv (fun t => v n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi))) t‖ ^ 2) ≤ D) ∧
      TendstoUniformlyOn (fun n t =>
        u n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi)) -
          v n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi)))
        (fun _ => 0) atTop (Icc (0 : ℝ) 1) := by
  let p (ρ t : ℝ) := circleMap 0 ρ (2 * Real.pi * t - Real.pi)
  let d (n : ℕ) (ρ : ℝ) := ∫ t in Icc (0 : ℝ) 1, ‖u n (p ρ t) - v n (p ρ t)‖ ^ 2
  let e (n : ℕ) (ρ : ℝ) := ∫ t in Icc (0 : ℝ) 1,
    ‖deriv (fun t => u n (p ρ t)) t‖ ^ 2 + ‖deriv (fun t => v n (p ρ t)) t‖ ^ 2
  have hR : 0 < R := hr.trans hrR
  let μ : Measure ℝ := volume.restrict (Icc r R)
  have hμ : μ ≠ 0 := by
    intro hz
    have h := congrArg (fun m : Measure ℝ => m univ) hz
    have hpos : 0 < volume (Icc r R) := by simp [Real.volume_Icc, hrR]
    apply hpos.ne'
    simpa [μ] using h
  let : NeZero μ := ⟨hμ⟩
  have hui (n : ℕ) (ρ : ℝ) :=
    integrableOn_norm_deriv_sq_of_lipschitz ((hu n).comp (lipschitzWith_circle_parameter ρ))
  have hvi (n : ℕ) (ρ : ℝ) :=
    integrableOn_norm_deriv_sq_of_lipschitz ((hv n).comp (lipschitzWith_circle_parameter ρ))
  have heq (n : ℕ) (ρ : ℝ) : e n ρ =
      (∫ t in Icc (0 : ℝ) 1, ‖deriv (fun t => u n (p ρ t)) t‖ ^ 2) +
      ∫ t in Icc (0 : ℝ) 1, ‖deriv (fun t => v n (p ρ t)) t‖ ^ 2 :=
    integral_add (hui n ρ) (hvi n ρ)
  have he (n : ℕ) : Integrable (e n) μ := by
    change Integrable (fun ρ => e n ρ) μ
    simp_rw [heq]
    exact (integrableOn_integral_norm_sq_deriv_circleMap (hu n) hr hrR.le).add
      (integrableOn_integral_norm_sq_deriv_circleMap (hv n) hr hrR.le)
  have hd (n : ℕ) : Integrable (d n) μ :=
    integrableOn_integral_circleMap (fun z => ‖u n z - v n z‖ ^ 2)
      (((hu n).continuous.sub (hv n).continuous).norm.pow 2) r R
  have hE (n : ℕ) : (∫ ρ, e n ρ ∂μ) ≤ (2 * Real.pi * R) * B := by
    have h₁ := integral_norm_sq_deriv_circleMap_radial_le (hu n) hr hrR.le
    have h₂ := integral_norm_sq_deriv_circleMap_radial_le (hv n) hr hrR.le
    have hei := integrableOn_integral_norm_sq_deriv_circleMap (hu n) hr hrR.le
    have hej := integrableOn_integral_norm_sq_deriv_circleMap (hv n) hr hrR.le
    simp_rw [heq]
    rw [integral_add hei hej]
    apply (add_le_add h₁ h₂).trans
    rw [← mul_add, ← integral_add
      (integrableOn_norm_fderiv_sq_annulus_of_lipschitz (hu n) r R)
      (integrableOn_norm_fderiv_sq_annulus_of_lipschitz (hv n) r R)]
    exact mul_le_mul_of_nonneg_left (henergy n) (by positivity)
  have hD : Tendsto (fun n => ∫ ρ, d n ρ ∂μ) atTop (𝓝 0) :=
    tendsto_integral_circleMap_norm_sq_radial_zero
      (fun n => (hu n).continuous.sub (hv n).continuous) hr hgap
  obtain ⟨ρ, hρ, hlim, hbnd⟩ :=
    exists_tendsto_zero_and_eventually_le_of_finite_integral he hd
      (fun n => Eventually.of_forall fun ρ => integral_nonneg fun t => by positivity)
      (fun n => Eventually.of_forall fun ρ => integral_nonneg fun t => sq_nonneg _)
      (fun n => ae_restrict_mem measurableSet_Icc) hE hD
  obtain ⟨D, hDall⟩ := (Filter.isBoundedUnder_of_eventually_le hbnd).bddAbove_range
  have hEn (n : ℕ) : e n (ρ n) ≤ D := hDall (mem_range_self n)
  refine ⟨ρ, D, hρ, hlim, hEn, ?_⟩
  exact Sobolev.tendstoUniformlyOn_sub_zero_of_tendsto_integral_norm_sub_sq_of_deriv_bound
    (fun n t => u n (p (ρ n) t)) (fun n t => v n (p (ρ n) t))
    (fun n => Ku n * ⟨2 * Real.pi * |ρ n|, by positivity⟩)
    (fun n => Kv n * ⟨2 * Real.pi * |ρ n|, by positivity⟩)
    (fun n => (hu n).comp (lipschitzWith_circle_parameter (ρ n)))
    (fun n => (hv n).comp (lipschitzWith_circle_parameter (ρ n))) hEn hlim

end DifferentialGeometry.Analysis

end

noncomputable section

open Set MeasureTheory Filter
open DifferentialGeometry.Topology DifferentialGeometry.Analysis.Sobolev
open scoped NNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_width_tendsto_annulus_energy_attachThinAnnulus_zero
    (u v : ℕ → ℂ → F) (Ku Kv : ℕ → ℝ≥0)
    (hu : ∀ n, LipschitzWith (Ku n) (u n)) (hv : ∀ n, LipschitzWith (Kv n) (v n))
    (ρ : ℕ → ℝ) {r R : ℝ} (hr : 0 < r) (hρ : ∀ n, ρ n ∈ Icc r R)
    (hgap : Tendsto (fun n => ∫ t in Icc (0 : ℝ) 1,
      ‖v n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi)) -
        u n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi))‖ ^ 2) atTop (𝓝 0))
    {D : ℝ} (hder : ∀ n, (∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun t => v n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi))) t‖ ^ 2 +
        ‖deriv (fun t => u n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi))) t‖ ^ 2) ≤ D)
    (T : F → F) (hT : Differentiable ℝ T) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ T x‖ ≤ L)
    (hTu : ∀ n z, ‖z‖ = ρ n → T (u n z) = u n z)
    (hTv : ∀ n z, ‖z‖ = ρ n → T (v n z) = v n z) :
    ∃ h : ℕ → ℝ, (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, h n < ρ n / 2 ∧
        ∃ K : ℝ≥0, LipschitzWith K (attachThinAnnulus (u n) (v n) T (ρ n) (h n))) ∧
      (∀ n z, ρ n ≤ ‖z‖ → attachThinAnnulus (u n) (v n) T (ρ n) (h n) z = u n z) ∧
      Tendsto (fun n => ∫ z in {z : ℂ | ‖z‖ ∈ Icc (ρ n - h n) (ρ n)},
        (‖fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z 1‖ ^ 2 +
          ‖fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z Complex.I‖ ^ 2) / 2)
        atTop (𝓝 0) := by
  let a (n : ℕ) (t : ℝ) := v n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi))
  let b (n : ℕ) (t : ℝ) := u n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi))
  let Ka (n : ℕ) := Kv n * ⟨2 * Real.pi * |ρ n|, by positivity⟩
  let Kb (n : ℕ) := Ku n * ⟨2 * Real.pi * |ρ n|, by positivity⟩
  have ha (n : ℕ) : LipschitzWith (Ka n) (a n) :=
    (hv n).comp (lipschitzWith_circle_parameter (ρ n))
  have hb (n : ℕ) : LipschitzWith (Kb n) (b n) :=
    (hu n).comp (lipschitzWith_circle_parameter (ρ n))
  let h (n : ℕ) := Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖a n t - b n t‖ ^ 2) +
    1 / ((n : ℝ) + 1)
  obtain ⟨hh, hh0, _, he0⟩ :=
    tendsto_energy_affineCylinderInterpolation_of_tendsto_integral_norm_sub_sq
      a b Ka Kb ha hb hgap hder
  have hTl : LipschitzWith (Real.toNNReal L) T := by
    apply lipschitzWith_of_nnnorm_fderiv_le hT
    intro x
    change ‖fderiv ℝ T x‖ ≤ _
    exact (hL x).trans (Real.le_coe_toNNReal L)
  have hsmall : ∀ᶠ n in atTop, h n < r / 2 := hh0.eventually (gt_mem_nhds (half_pos hr))
  have hgood : ∀ᶠ n in atTop, h n < ρ n / 2 ∧
      ∃ K : ℝ≥0, LipschitzWith K (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) := by
    filter_upwards [hsmall] with n hn
    have hhalf : h n < ρ n / 2 := hn.trans_le (div_le_div_of_nonneg_right (hρ n).1 (by norm_num))
    have hnρ : h n < ρ n := by linarith [hh n]
    exact ⟨hhalf, attachThinAnnulus_lipschitz (hh n) hnρ (hu n) (hv n) hTl (hTu n) (hTv n)⟩
  refine ⟨h, hh, hh0, hgood, fun n z hz => attachThinAnnulus_outer _ _ _ (hh n) hz, ?_⟩
  let E (n : ℕ) : ℝ := ∫ p in Icc (0 : ℝ) (h n) ×ˢ Icc (0 : ℝ) 1,
    (‖fderiv ℝ (affineCylinderInterpolation (h n) (a n) (b n)) p (1, 0)‖ ^ 2 +
      ‖fderiv ℝ (affineCylinderInterpolation (h n) (a n) (b n)) p (0, 1)‖ ^ 2) / 2
  let Er (n : ℕ) : ℝ := ∫ p in Icc (0 : ℝ) (h n) ×ˢ Icc (0 : ℝ) 1,
    (‖fderiv ℝ (T ∘ affineCylinderInterpolation (h n) (a n) (b n)) p (1, 0)‖ ^ 2 +
      ‖fderiv ℝ (T ∘ affineCylinderInterpolation (h n) (a n) (b n)) p (0, 1)‖ ^ 2) / 2
  let C : ℝ := (2 * Real.pi) * max R (((2 * Real.pi) ^ 2 * (r / 2))⁻¹)
  have hR : 0 < R := hr.trans_le ((hρ 0).1.trans (hρ 0).2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlim : Tendsto (fun n => C * (L ^ 2 * E n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (he0.const_mul (L ^ 2)).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun z => by positivity)
    ?_ hlim
  filter_upwards [hsmall] with n hn
  have hnρ : h n < ρ n := by linarith [(hρ n).1, hh n]
  have hAnn := integral_annulus_energy_attachThinAnnulus_le_of_lipschitz
    (hh n) hnρ (hu n) (hv n) hTl (hTu n) (hTv n)
  have hEr : Er n ≤ L ^ 2 * E n :=
    integral_energy_comp_affineCylinderInterpolation_le (h n) (ha n) (hb n) T hT hL
  have hcoef : (2 * Real.pi) * max (ρ n)
      (((2 * Real.pi) ^ 2 * (ρ n - h n))⁻¹) ≤ C := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply max_le_max (hρ n).2
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by linarith [(hρ n).1] : r / 2 ≤ ρ n - h n) (sq_nonneg _))
  exact hAnn.trans ((mul_le_mul_of_nonneg_right hcoef
    (integral_nonneg fun p => by positivity)).trans (mul_le_mul_of_nonneg_left hEr hC))

end DifferentialGeometry.Analysis

end

noncomputable section

open Set MeasureTheory Filter
open DifferentialGeometry.Topology
open scoped NNReal Topology

namespace DifferentialGeometry.Analysis

private theorem exists_circle_parameter_of_norm_eq
    {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (hz : ‖z‖ = ρ) :
    ∃ t ∈ Icc (0 : ℝ) 1, circleMap 0 ρ (2 * Real.pi * t - Real.pi) = z := by
  have hmem : z ∈ range (circleMap 0 ρ) := by
    rw [range_circleMap, Metric.mem_sphere, dist_zero_right, abs_of_nonneg hρ]
    exact hz
  rw [← (periodic_circleMap 0 ρ).image_Ioc Real.two_pi_pos (-Real.pi)] at hmem
  obtain ⟨θ, hθ, hθz⟩ := hmem
  refine ⟨(θ + Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith [hθ.1]) (by positivity)
  · exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [hθ.2])
  · have heq : 2 * Real.pi * ((θ + Real.pi) / (2 * Real.pi)) - Real.pi = θ := by
      field_simp
      ring
    rwa [heq]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_target_valued_attachThinAnnulus_tendsto_annulus_energy_zero
    (u v : ℕ → ℂ → F) (Ku Kv : ℕ → ℝ≥0)
    (hu : ∀ n, LipschitzWith (Ku n) (u n)) (hv : ∀ n, LipschitzWith (Kv n) (v n))
    {r R Q : ℝ} (hr : 0 < r) (hrR : r < R) (hRQ : R ≤ Q)
    (hgap : Tendsto (fun n => ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
      ‖u n z - v n z‖ ^ 2) atTop (𝓝 0))
    {B : ℝ} (henergy : ∀ n, (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
      ‖fderiv ℝ (u n) z‖ ^ 2 + ‖fderiv ℝ (v n) z‖ ^ 2) ≤ B)
    {K U : Set F} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (huK : ∀ n, MapsTo (u n) (Metric.closedBall (0 : ℂ) Q) K)
    (hvK : ∀ n, MapsTo (v n) (Metric.closedBall (0 : ℂ) R) K)
    (T : F → F) (hT : Differentiable ℝ T) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ T x‖ ≤ L)
    (hTK : MapsTo T U K) (hfix : ∀ y ∈ K, T y = y) :
    ∃ (ρ h : ℕ → ℝ), (∀ n, ρ n ∈ Icc r R) ∧ (∀ n, 0 < h n) ∧
      Tendsto h atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, h n < ρ n / 2 ∧
        (∃ C : ℝ≥0, LipschitzWith C (attachThinAnnulus (u n) (v n) T (ρ n) (h n))) ∧
        MapsTo (attachThinAnnulus (u n) (v n) T (ρ n) (h n))
          (Metric.closedBall (0 : ℂ) Q) K) ∧
      (∀ n z, ρ n ≤ ‖z‖ → attachThinAnnulus (u n) (v n) T (ρ n) (h n) z = u n z) ∧
      Tendsto (fun n => ∫ z in {z : ℂ | ‖z‖ ∈ Icc (ρ n - h n) (ρ n)},
        (‖fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z 1‖ ^ 2 +
          ‖fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z Complex.I‖ ^ 2) / 2)
        atTop (𝓝 0) := by
  obtain ⟨ρ, D, hρ, hgapρ, hderρ, hclose⟩ :=
    exists_circle_radii_tendstoUniformlyOn_sub_zero u v Ku Kv hu hv hr hrR hgap henergy
  have hρ0 (n : ℕ) : 0 < ρ n := hr.trans_le (hρ n).1
  have huvfix (n : ℕ) (z : ℂ) (hz : ‖z‖ = ρ n) : T (u n z) = u n z := by
    apply hfix _ (huK n ?_)
    simpa only [Metric.mem_closedBall, dist_zero_right, hz] using (hρ n).2.trans hRQ
  have hvvfix (n : ℕ) (z : ℂ) (hz : ‖z‖ = ρ n) : T (v n z) = v n z := by
    apply hfix _ (hvK n ?_)
    simpa only [Metric.mem_closedBall, dist_zero_right, hz] using (hρ n).2
  have hgapρ' : Tendsto (fun n => ∫ t in Icc (0 : ℝ) 1,
      ‖v n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi)) -
        u n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi))‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using hgapρ
  have hderρ' (n : ℕ) : (∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun t => v n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi))) t‖ ^ 2 +
        ‖deriv (fun t => u n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi))) t‖ ^ 2) ≤ D := by
    simpa only [add_comm] using hderρ n
  obtain ⟨h, hh, hh0, hgood, houter, he0⟩ :=
    exists_width_tendsto_annulus_energy_attachThinAnnulus_zero u v Ku Kv hu hv ρ hr hρ
      hgapρ' hderρ' T hT hL huvfix hvvfix
  have hclose' : TendstoUniformlyOn (fun n t =>
      v n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi)) -
        u n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi)))
      (fun _ => 0) atTop (Icc (0 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff] at hclose ⊢
    intro ε hε
    filter_upwards [hclose ε hε] with n hn t ht
    simpa only [dist_eq_norm, zero_sub, norm_neg, norm_sub_rev] using hn t ht
  have hseg : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      segment ℝ (v n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi)))
        (u n (circleMap 0 (ρ n) (2 * Real.pi * t - Real.pi))) ⊆ U := by
    apply hK.eventually_segment_subset_open_of_tendstoUniformlyOn_sub hU hKU
      (Eventually.of_forall fun n t ht => hvK n ?_) hclose'
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero,
      abs_of_pos (hρ0 n)] using (hρ n).2
  refine ⟨ρ, h, hρ, hh, hh0, ?_, houter, he0⟩
  filter_upwards [hgood, hseg] with n hn hsn
  have hhρ : h n < ρ n := by linarith [hn.1, hh n]
  refine ⟨hn.1, hn.2, ?_⟩
  intro z hz
  by_cases hi : ‖z‖ ≤ ρ n - h n
  · rw [attachThinAnnulus_inner (u n) (v n) T (ρ n) (h n) hi]
    apply hvK n
    have hnorm : ‖(ρ n / (ρ n - h n)) • z‖ ≤ ρ n := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hρ0 n) (sub_pos.mpr hhρ))]
      exact (mul_le_mul_of_nonneg_left hi (div_nonneg (hρ0 n).le (sub_pos.mpr hhρ).le)).trans_eq
        (div_mul_cancel₀ (ρ n) (sub_pos.mpr hhρ).ne')
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hnorm.trans (hρ n).2)
  · by_cases ho : ρ n ≤ ‖z‖
    · rw [attachThinAnnulus_outer (u n) (v n) T (hh n) ho]
      exact huK n hz
    · have hs : ρ n - h n ≤ ‖z‖ ∧ ‖z‖ ≤ ρ n :=
        ⟨(lt_of_not_ge hi).le, (lt_of_not_ge ho).le⟩
      rw [attachThinAnnulus_shell (u n) (v n) T (hh n) hhρ (huvfix n) (hvvfix n) hs]
      apply hTK
      obtain ⟨t, ht, htp⟩ := exists_circle_parameter_of_norm_eq (hρ0 n).le
        (thinAnnulusProjection_norm (hρ0 n).le z)
      apply hsn t ht
      rw [htp]
      have hθ := thinAnnulusParameter_mem_Icc (hh n) hs
      simpa only [thinAnnulusInterpolation, AffineMap.lineMap_apply_module] using
        (lineMap_mem_segment ℝ (v n (thinAnnulusProjection (ρ n) z))
          (u n (thinAnnulusProjection (ρ n) z)) hθ)

end DifferentialGeometry.Analysis

end

noncomputable section

open Set MeasureTheory Filter
open DifferentialGeometry.Topology
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis

private theorem integral_closedBall_diff_eq_integral_norm_annulus
    (f : ℂ → ℝ) (a R : ℝ) :
    (∫ z in Metric.closedBall (0 : ℂ) R \ Metric.closedBall (0 : ℂ) a, f z) =
      ∫ z in {z : ℂ | ‖z‖ ∈ Icc a R}, f z := by
  apply setIntegral_congr_set
  have hnull : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ Metric.sphere (0 : ℂ) a := by
    apply ae_iff.mpr
    have heq : {z : ℂ | ¬z ∉ Metric.sphere (0 : ℂ) a} = Metric.sphere (0 : ℂ) a := by
      ext z
      simp
    rw [heq]
    exact Measure.addHaar_sphere (volume : Measure ℂ) (0 : ℂ) a
  filter_upwards [hnull] with z hz
  apply propext
  change (z ∈ Metric.closedBall (0 : ℂ) R ∧ z ∉ Metric.closedBall (0 : ℂ) a) ↔
    (a ≤ ‖z‖ ∧ ‖z‖ ≤ R)
  simp only [Metric.mem_closedBall, dist_zero_right, not_le]
  have hne : ‖z‖ ≠ a := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  exact ⟨fun h => ⟨h.2.le, h.1⟩, fun h => ⟨h.2, lt_of_le_of_ne h.1 hne.symm⟩⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_target_valued_attachThinAnnulus_tendsto_quadratic_annulus_energy_zero
    (u v : ℕ → ℂ → F) (Ku Kv : ℕ → ℝ≥0)
    (hu : ∀ n, LipschitzWith (Ku n) (u n)) (hv : ∀ n, LipschitzWith (Kv n) (v n))
    {r R Q : ℝ} (hr : 0 < r) (hrR : r < R) (hRQ : R ≤ Q)
    (hgap : Tendsto (fun n => ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
      ‖u n z - v n z‖ ^ 2) atTop (𝓝 0))
    {B : ℝ} (henergy : ∀ n, (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
      ‖fderiv ℝ (u n) z‖ ^ 2 + ‖fderiv ℝ (v n) z‖ ^ 2) ≤ B)
    {K U : Set F} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (huK : ∀ n, MapsTo (u n) (Metric.closedBall (0 : ℂ) Q) K)
    (hvK : ∀ n, MapsTo (v n) (Metric.closedBall (0 : ℂ) R) K)
    (T : F → F) (hT : Differentiable ℝ T) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ T x‖ ≤ L)
    (hTK : MapsTo T U K) (hfix : ∀ y ∈ K, T y = y)
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (hA : ContinuousOn A K) :
    ∃ (ρ h : ℕ → ℝ), (∀ n, ρ n ∈ Icc r R) ∧ (∀ n, 0 < h n) ∧
      Tendsto h atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, h n < ρ n / 2 ∧
        (∃ C : ℝ≥0, LipschitzWith C (attachThinAnnulus (u n) (v n) T (ρ n) (h n))) ∧
        MapsTo (attachThinAnnulus (u n) (v n) T (ρ n) (h n))
          (Metric.closedBall (0 : ℂ) Q) K) ∧
      (∀ n z, ρ n ≤ ‖z‖ → attachThinAnnulus (u n) (v n) T (ρ n) (h n) z = u n z) ∧
      Tendsto (fun n => ∫ z in {z : ℂ | ‖z‖ ∈ Icc (ρ n - h n) (ρ n)},
        (‖fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z 1‖ ^ 2 +
          ‖fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z Complex.I‖ ^ 2) / 2)
        atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ z in {z : ℂ | ‖z‖ ∈ Icc (ρ n - h n) (ρ n)},
        (A (attachThinAnnulus (u n) (v n) T (ρ n) (h n) z)
          (fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z 1)
          (fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z 1) +
        A (attachThinAnnulus (u n) (v n) T (ρ n) (h n) z)
          (fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z Complex.I)
          (fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z Complex.I)) / 2)
        atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ z in
        Metric.closedBall (0 : ℂ) (ρ n) \ Metric.closedBall (0 : ℂ) (ρ n - h n),
        (A (attachThinAnnulus (u n) (v n) T (ρ n) (h n) z)
          (fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z 1)
          (fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z 1) +
        A (attachThinAnnulus (u n) (v n) T (ρ n) (h n) z)
          (fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z Complex.I)
          (fderiv ℝ (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z Complex.I)) / 2)
        atTop (𝓝 0) := by
  obtain ⟨ρ, h, hρ, hh, hh0, hgood, houter, he0⟩ :=
    exists_target_valued_attachThinAnnulus_tendsto_annulus_energy_zero u v Ku Kv hu hv
      hr hrR hRQ hgap henergy hK hU hKU huK hvK T hT hL hTK hfix
  refine ⟨ρ, h, hρ, hh, hh0, hgood, houter, he0, ?_⟩
  let S (n : ℕ) := {z : ℂ | ‖z‖ ∈ Icc (ρ n - h n) (ρ n)}
  have hsub (n : ℕ) : S n ⊆ Metric.closedBall (0 : ℂ) (ρ n) := by
    intro z hz
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hz.2)
  have hcompact (n : ℕ) : IsCompact (S n) :=
    (isCompact_closedBall (0 : ℂ) (ρ n)).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) (hsub n)
  have hquad := tendsto_integral_quadratic_fderiv_of_eventually_lipschitz
    (fun n => attachThinAnnulus (u n) (v n) T (ρ n) (h n)) S hcompact hK A hA
    (by
      filter_upwards [hgood] with n hn
      refine ⟨hn.2.1, hn.2.2.mono_left ?_⟩
      exact (hsub n).trans (Metric.closedBall_subset_closedBall ((hρ n).2.trans hRQ))) he0
  refine ⟨hquad, ?_⟩
  simpa only [integral_closedBall_diff_eq_integral_norm_annulus] using hquad

end DifferentialGeometry.Analysis

end
