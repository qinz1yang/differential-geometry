module

public import DifferentialGeometry.External.DeGiorgi.SobolevSpace.WeakDerivatives
public import DifferentialGeometry.Analysis.Calculus.MeanValueInequality
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem integral_slope_mul_eq_neg_integral_mul_slope (T : α ≃ᵐ α)
    (hT : MeasurePreserving T μ μ) {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {h : ℝ} (hh : h ≠ 0) :
    ∫ x, ((f (T x) - f x) / h) * g x ∂μ =
      -∫ x, f x * ((g x - g (T.symm x)) / h) ∂μ := by
  have hHolder : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := by
    constructor
    rw [show (1 : ℝ≥0∞)⁻¹ = 1 from inv_one]
    rw [ENNReal.inv_two_add_inv_two]
  have hTsymm : MeasurePreserving T.symm μ μ := hT.symm T
  have hfT : MemLp (fun x => f (T x)) 2 μ := hf.comp_measurePreserving hT
  have hgTs : MemLp (fun x => g (T.symm x)) 2 μ := hg.comp_measurePreserving hTsymm
  have hfg : Integrable (fun x => f x * g x) μ := by
    have := hHolder
    exact MemLp.integrable_mul hf hg
  have hfTg : Integrable (fun x => f (T x) * g x) μ := by
    have := hHolder
    exact MemLp.integrable_mul hfT hg
  have hfgTs : Integrable (fun x => f x * g (T.symm x)) μ := by
    have := hHolder
    exact MemLp.integrable_mul hf hgTs
  have hsubst : ∫ x, f (T x) * g x ∂μ = ∫ x, f x * g (T.symm x) ∂μ := by
    have hcv := hT.integral_comp' (fun y => f y * g (T.symm y))
    simpa only [T.symm_apply_apply] using hcv
  have hLHS :
      ∫ x, ((f (T x) - f x) / h) * g x ∂μ =
        (∫ x, f (T x) * g x ∂μ - ∫ x, f x * g x ∂μ) / h := by
    rw [← integral_sub hfTg hfg, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    field_simp [hh]
  have hRHS :
      ∫ x, f x * ((g x - g (T.symm x)) / h) ∂μ =
        (∫ x, f x * g x ∂μ - ∫ x, f x * g (T.symm x) ∂μ) / h := by
    rw [← integral_sub hfg hfgTs, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    ring
  rw [hLHS, hRHS, hsubst]
  ring

end MeasureTheory

end
end

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

noncomputable def diffQuot (i : Fin d) (h : ℝ) (v : E → ℝ) : E → ℝ :=
  fun x =>
    if h = 0 then 0 else
      (v (x + h • EuclideanSpace.single i 1) - v x) / h

protected noncomputable def translate (i : Fin d) (h : ℝ) (v : E → ℝ) : E → ℝ :=
  fun x => v (x + h • EuclideanSpace.single i 1)

omit [NeZero d] in
@[simp] lemma translate_zero_h (i : Fin d) (v : E → ℝ) :
    Sobolev.translate i 0 v = v := by
  ext x
  simp [Sobolev.translate]

omit [NeZero d] in
@[simp] lemma diffQuot_zero_h (i : Fin d) (v : E → ℝ) :
    diffQuot i 0 v = 0 := by
  ext x
  simp [diffQuot]

omit [NeZero d] in
lemma diffQuot_apply_of_ne (i : Fin d) {h : ℝ} (hh : h ≠ 0) (v : E → ℝ)
    (x : E) :
    diffQuot i h v x =
      (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
  simp [diffQuot, hh]

omit [NeZero d] in
lemma diffQuot_eq_translate_sub_div (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (v : E → ℝ) :
    diffQuot i h v = fun x => (Sobolev.translate i h v x - v x) / h := by
  ext x
  simp [diffQuot, Sobolev.translate, hh]

omit [NeZero d] in
@[simp] protected lemma translate_add (i : Fin d) (h : ℝ) (v w : E → ℝ) :
    Sobolev.translate i h (v + w) = Sobolev.translate i h v + Sobolev.translate i h w := by
  ext x
  simp [Sobolev.translate, Pi.add_apply]

omit [NeZero d] in
@[simp] lemma translate_sub (i : Fin d) (h : ℝ) (v w : E → ℝ) :
    Sobolev.translate i h (v - w) = Sobolev.translate i h v - Sobolev.translate i h w := by
  ext x
  simp [Sobolev.translate, Pi.sub_apply]

omit [NeZero d] in
@[simp] lemma translate_smul (i : Fin d) (h c : ℝ) (v : E → ℝ) :
    Sobolev.translate i h (c • v) = c • Sobolev.translate i h v := by
  ext x
  simp [Sobolev.translate, Pi.smul_apply]

omit [NeZero d] in
@[simp] lemma translate_neg (i : Fin d) (h : ℝ) (v : E → ℝ) :
    Sobolev.translate i h (-v) = -Sobolev.translate i h v := by
  ext x
  simp [Sobolev.translate, Pi.neg_apply]

omit [NeZero d] in
@[simp] protected lemma translate_zero (i : Fin d) (h : ℝ) :
    Sobolev.translate i h (0 : E → ℝ) = 0 := by
  ext x
  simp [Sobolev.translate]

omit [NeZero d] in
@[simp] lemma diffQuot_add (i : Fin d) (h : ℝ) (v w : E → ℝ) :
    diffQuot i h (v + w) = diffQuot i h v + diffQuot i h w := by
  ext x
  by_cases hh : h = 0
  · simp [diffQuot, hh]
  · simp only [diffQuot, hh, ↓reduceIte, Pi.add_apply]
    ring

omit [NeZero d] in
@[simp] lemma diffQuot_smul (i : Fin d) (h c : ℝ) (v : E → ℝ) :
    diffQuot i h (c • v) = c • diffQuot i h v := by
  ext x
  by_cases hh : h = 0
  · simp [diffQuot, hh]
  · simp only [diffQuot, hh, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    ring

omit [NeZero d] in
@[simp] lemma diffQuot_sub (i : Fin d) (h : ℝ) (v w : E → ℝ) :
    diffQuot i h (v - w) = diffQuot i h v - diffQuot i h w := by
  ext x
  by_cases hh : h = 0
  · simp [diffQuot, hh]
  · simp only [diffQuot, hh, ↓reduceIte, Pi.sub_apply]
    ring

omit [NeZero d] in
@[simp] lemma diffQuot_zero (i : Fin d) (h : ℝ) :
    diffQuot i h (0 : E → ℝ) = 0 := by
  ext x
  by_cases hh : h = 0
  · simp [diffQuot, hh]
  · simp [diffQuot, hh]

omit [NeZero d] in
@[simp] lemma diffQuot_neg (i : Fin d) (h : ℝ) (v : E → ℝ) :
    diffQuot i h (-v) = -diffQuot i h v := by
  ext x
  by_cases hh : h = 0
  · simp [diffQuot, hh]
  · simp only [diffQuot, hh, ↓reduceIte, Pi.neg_apply]
    ring

omit [NeZero d] in
lemma measurable_translate (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Measurable v) :
    Measurable (Sobolev.translate i h v) := by
  have hadd : Measurable (fun x : E => x + h • EuclideanSpace.single i 1) :=
    measurable_id.add_const _
  exact hv.comp hadd

omit [NeZero d] in
lemma measurable_diffQuot (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Measurable v) :
    Measurable (diffQuot i h v) := by
  by_cases hh : h = 0
  · subst hh
    rw [diffQuot_zero_h]
    exact measurable_const
  · have hT : Measurable (fun x : E => v (x + h • EuclideanSpace.single i 1)) :=
      measurable_translate (d := d) i h hv
    have hd : Measurable (fun x : E =>
        (v (x + h • EuclideanSpace.single i 1) - v x) / h) :=
      ((hT.sub hv).div_const h)
    have heq : diffQuot i h v =
        fun x => (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
      ext x; simp [diffQuot, hh]
    rw [heq]; exact hd

omit [NeZero d] in
lemma continuous_translate (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Continuous v) : Continuous (Sobolev.translate i h v) := by
  have hadd : Continuous (fun x : E => x + h • EuclideanSpace.single i 1) :=
    continuous_id.add continuous_const
  exact hv.comp hadd

omit [NeZero d] in
lemma continuous_diffQuot_of_continuous (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Continuous v) : Continuous (diffQuot i h v) := by
  by_cases hh : h = 0
  · subst hh
    rw [diffQuot_zero_h]
    exact continuous_const
  · have hT : Continuous (fun x : E => v (x + h • EuclideanSpace.single i 1)) :=
      continuous_translate (d := d) i h hv
    have hd : Continuous
        (fun x : E => (v (x + h • EuclideanSpace.single i 1) - v x) / h) :=
      (hT.sub hv).div_const h
    have heq : diffQuot i h v =
        fun x => (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
      ext x; simp [diffQuot, hh]
    rw [heq]; exact hd

omit [NeZero d] in
lemma aestronglyMeasurable_diffQuot
    (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (diffQuot i h v) volume := by
  by_cases hh : h = 0
  · subst hh
    rw [diffQuot_zero_h]
    exact aestronglyMeasurable_const
  · have hMP : MeasurePreserving
        (fun x : E => x + h • EuclideanSpace.single i 1) volume volume :=
      measurePreserving_add_right volume _
    have hT : AEStronglyMeasurable
        (fun x : E => v (x + h • EuclideanSpace.single i 1)) volume :=
      hv.comp_measurePreserving hMP
    have hd : AEStronglyMeasurable
        (fun x : E => (v (x + h • EuclideanSpace.single i 1) - v x) / h)
        volume := by
      have hSub : AEStronglyMeasurable
          (fun x : E => v (x + h • EuclideanSpace.single i 1) - v x) volume :=
        hT.sub hv
      have heq_div :
          (fun x : E =>
              (v (x + h • EuclideanSpace.single i 1) - v x) / h) =
            (fun x : E =>
              (v (x + h • EuclideanSpace.single i 1) - v x) * h⁻¹) := by
        funext x; rw [div_eq_mul_inv]
      rw [heq_div]
      exact hSub.mul_const h⁻¹
    have heq : diffQuot i h v =
        fun x => (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
      ext x; simp [diffQuot, hh]
    rw [heq]; exact hd

omit [NeZero d] in
lemma tendsto_diffQuot_of_contDiff
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) (x : E) :
    Tendsto (fun h : ℝ => diffQuot i h v x) (𝓝[≠] 0)
      (𝓝 ((fderiv ℝ v x) (EuclideanSpace.single i 1))) := by
  have hdiff : Differentiable ℝ v := hv.differentiable_one
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  have hLineDiff :
      HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    have h_smulRight : HasDerivAt (fun s : ℝ => s • e) e 0 := by
      simpa using (hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const e
    simpa using h_smulRight.const_add x
  have hv_at : HasFDerivAt v (fderiv ℝ v x) x :=
    (hdiff x).hasFDerivAt
  have hComp :
      HasDerivAt (fun t : ℝ => v (x + t • e))
        ((fderiv ℝ v x) e) 0 := by
    have : x + (0 : ℝ) • e = x := by simp
    have hv_at_at0 : HasFDerivAt v (fderiv ℝ v x) (x + (0 : ℝ) • e) := by
      rw [this]; exact hv_at
    exact hv_at_at0.comp_hasDerivAt 0 hLineDiff
  have hpre :
      Tendsto (fun t : ℝ =>
        t⁻¹ • ((fun s : ℝ => v (x + s • e)) (0 + t) -
          (fun s : ℝ => v (x + s • e)) 0))
        (𝓝[≠] 0)
        (𝓝 ((fderiv ℝ v x) e)) :=
    hComp.tendsto_slope_zero
  have hCong :
      ∀ᶠ t : ℝ in 𝓝[≠] 0,
        t⁻¹ • ((fun s : ℝ => v (x + s • e)) (0 + t) -
              (fun s : ℝ => v (x + s • e)) 0) =
          diffQuot i t v x := by
    refine eventually_nhdsWithin_iff.mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro t ht
    have ht0 : t ≠ 0 := ht
    change t⁻¹ • (v (x + (0 + t) • e) - v (x + (0 : ℝ) • e)) = diffQuot i t v x
    have h0 : x + (0 : ℝ) • e = x := by simp
    have h1 : (0 : ℝ) + t = t := by ring
    simp only [h0, h1, smul_eq_mul, diffQuot, ht0, ↓reduceIte, e]
    rw [div_eq_inv_mul]
  exact hpre.congr' hCong

omit [NeZero d] in
private lemma measurePreserving_translate (i : Fin d) (h : ℝ) :
    MeasurePreserving
      (fun x : E => x + h • EuclideanSpace.single i 1) volume volume :=
  measurePreserving_add_right volume _

omit [NeZero d] in
lemma memLp_translate
    {p : ℝ≥0∞} (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : MemLp v p volume) :
    MemLp (Sobolev.translate i h v) p volume := by
  have hMP := measurePreserving_translate (d := d) i h
  rw [memLp_iff]
  unfold Sobolev.translate
  have h_eq :
      eLpNorm (fun x : E => v (x + h • EuclideanSpace.single i 1)) p volume =
        eLpNorm v p volume :=
    eLpNorm_comp_measurePreserving hv.aestronglyMeasurable hMP
  rw [h_eq]; exact hv.eLpNorm_lt_top

omit [NeZero d] in
theorem memLp_diffQuot
    {p : ℝ≥0∞} (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : MemLp v p volume) :
    MemLp (diffQuot i h v) p volume := by
  by_cases hh : h = 0
  · subst h
    rw [diffQuot_zero_h]
    exact MemLp.zero
  · rw [diffQuot_eq_translate_sub_div i hh]
    simpa only [Pi.sub_apply, div_eq_mul_inv] using
      ((memLp_translate i h hv).sub hv).mul_const h⁻¹

omit [NeZero d] in
theorem memLp_diffQuot_restrict
    {p : ℝ≥0∞} {Ω K : Set E} (hΩ : MeasurableSet Ω) (hK : MeasurableSet K)
    {u : E → ℝ} (hu : MemLp u p (volume.restrict Ω)) (k : Fin d) (s : ℝ)
    (hKΩ : cthickening |s| K ⊆ Ω) :
    MemLp (diffQuot k s u) p (volume.restrict K) := by
  by_cases hs : s = 0
  · subst s
    rw [diffQuot_zero_h]
    exact MemLp.zero
  have hu0 := (memLp_indicator_iff_restrict hΩ).mpr hu
  have hdq : MemLp (diffQuot k s (Ω.indicator u)) p volume := by
    rw [diffQuot_eq_translate_sub_div k hs]
    convert ((memLp_translate k s hu0).sub hu0).const_mul s⁻¹ using 1
    ext x
    simp only [Pi.sub_apply, div_eq_inv_mul]
  apply (hdq.restrict K).ae_eq
  filter_upwards [ae_restrict_mem hK] with x hx
  have hxΩ := hKΩ (self_subset_cthickening _ hx)
  have hxshift : x + s • EuclideanSpace.single k (1 : ℝ) ∈ Ω := by
    apply hKΩ
    apply closedBall_subset_cthickening hx |s|
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, le_refl]
  simp only [diffQuot_apply_of_ne k hs, indicator_of_mem hxΩ,
    indicator_of_mem hxshift]

omit [NeZero d] in
lemma integrable_translate
    (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Integrable v volume) :
    Integrable (Sobolev.translate i h v) volume := by
  have hMP := measurePreserving_translate (d := d) i h
  exact hMP.integrable_comp_of_integrable hv

omit [NeZero d] in
private lemma holder_two_two : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := by
  constructor
  rw [show (1 : ℝ≥0∞)⁻¹ = 1 from inv_one]
  rw [ENNReal.inv_two_add_inv_two]

omit [NeZero d] in
lemma integrable_mul_of_memLp_two
    {f g : E → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => f x * g x) volume := by
  have := holder_two_two
  have h := MemLp.integrable_mul (μ := (volume : Measure E))
    (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) hf hg
  exact h.congr (Filter.Eventually.of_forall fun _ => rfl)

omit [NeZero d] in
theorem integral_diffQuot_mul_eq_neg_integral_mul_diffQuot
    (i : Fin d) {h : ℝ} (hh : h ≠ 0) {f g : E → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, diffQuot i h f x * g x ∂(volume : Measure E) =
      -∫ x, f x * diffQuot i (-h) g x ∂(volume : Measure E) := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  let T : E ≃ᵐ E := MeasurableEquiv.addRight (h • e)
  have hT : MeasurePreserving T volume volume := by
    change MeasurePreserving (fun x : E => x + h • e) volume volume
    exact measurePreserving_add_right volume _
  have hT_apply : ∀ x : E, T x = x + h • e := fun x => rfl
  have hTsymm_apply : ∀ x : E, T.symm x = x - h • e := by
    intro x
    simp [T, sub_eq_add_neg]
  have hpoint1 : ∀ x : E, diffQuot i h f x = (f (T x) - f x) / h := by
    intro x
    rw [diffQuot_apply_of_ne (d := d) i hh f x, hT_apply]
  have hpoint2 : ∀ x : E, diffQuot i (-h) g x = (g x - g (T.symm x)) / h := by
    intro x
    rw [diffQuot_apply_of_ne (d := d) i (neg_ne_zero.mpr hh) g x, hTsymm_apply]
    simp only [neg_smul, sub_eq_add_neg]
    field_simp
    ring
  have hgen := MeasureTheory.integral_slope_mul_eq_neg_integral_mul_slope T hT hf hg hh
  rw [show (fun x => diffQuot i h f x * g x) =
      (fun x => ((f (T x) - f x) / h) * g x) from by
    funext x
    rw [hpoint1]]
  rw [show (fun x => f x * diffQuot i (-h) g x) =
      (fun x => f x * ((g x - g (T.symm x)) / h)) from by
    funext x
    rw [hpoint2]]
  exact hgen

omit [NeZero d] in
lemma diffQuot_eq_integral_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (x : E) :
    diffQuot i h v x =
      ∫ s in Set.Ioc (0 : ℝ) 1,
        (fderiv ℝ v (x + (s * h) • EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1) := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  have hdiff : Differentiable ℝ v := hv.differentiable_one
  set γ : ℝ → E := fun s => x + (s * h) • e with hγ_def
  have hγ_deriv : ∀ s, HasDerivAt γ (h • e) s := by
    intro s
    have h_mul_pre : HasDerivAt (fun t : ℝ => t * h) (1 * h) s :=
      (hasDerivAt_id s).mul_const h
    have h_mul : HasDerivAt (fun t : ℝ => t * h) h s := by
      simpa using h_mul_pre
    have hsmul : HasDerivAt (fun t : ℝ => (t * h) • e) (h • e) s := by
      simpa using h_mul.smul_const e
    simpa [γ] using hsmul.const_add x
  have hcomp_deriv : ∀ s, HasDerivAt (v ∘ γ)
      ((fderiv ℝ v (γ s)) (h • e)) s := by
    intro s
    have hv_at : HasFDerivAt v (fderiv ℝ v (γ s)) (γ s) :=
      (hdiff (γ s)).hasFDerivAt
    have h_comp : HasDerivAt (fun t : ℝ => v (γ t))
        ((fderiv ℝ v (γ s)) (h • e)) s :=
      hv_at.comp_hasDerivAt s (hγ_deriv s)
    exact h_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hcomp_deriv_factored : ∀ s,
      HasDerivAt (v ∘ γ) (h * (fderiv ℝ v (γ s)) e) s := by
    intro s
    have hcd := hcomp_deriv s
    have hfact : (fderiv ℝ v (γ s)) (h • e) = h * (fderiv ℝ v (γ s)) e := by
      rw [(fderiv ℝ v (γ s)).map_smul, smul_eq_mul]
    rw [hfact] at hcd
    exact hcd
  have hfd_cont : Continuous (fun y : E => fderiv ℝ v y) :=
    hv.continuous_fderiv one_ne_zero
  have hγ_cont : Continuous γ :=
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  have hint_cont : Continuous (fun s : ℝ => (fderiv ℝ v (γ s)) e) :=
    (hfd_cont.comp hγ_cont).clm_apply continuous_const
  have h_intervalInt :
      IntervalIntegrable (fun s : ℝ => h * (fderiv ℝ v (γ s)) e)
        (volume : Measure ℝ) 0 1 := by
    refine (Continuous.continuousOn ?_).intervalIntegrable
    exact continuous_const.mul hint_cont
  have hFTC :
      ∫ s in (0 : ℝ)..1, h * (fderiv ℝ v (γ s)) e =
        (v ∘ γ) 1 - (v ∘ γ) 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := v ∘ γ) (f' := fun s => h * (fderiv ℝ v (γ s)) e)
      (a := 0) (b := 1) (fun s _ => hcomp_deriv_factored s) h_intervalInt
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = x + h • e := by
    simp [γ, one_mul]
  have hIoc :
      ∫ s in (0 : ℝ)..1, h * (fderiv ℝ v (γ s)) e =
        ∫ s in Set.Ioc (0 : ℝ) 1, h * (fderiv ℝ v (γ s)) e :=
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)
  have hPullConst :
      ∫ s in Set.Ioc (0 : ℝ) 1, h * (fderiv ℝ v (γ s)) e =
        h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e := by
    rw [integral_const_mul]
  have hCombined :
      h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e =
        v (x + h • e) - v x := by
    rw [← hPullConst, ← hIoc, hFTC, Function.comp, Function.comp, hγ0, hγ1]
  have hdiv : ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e =
        (v (x + h • e) - v x) / h := by
    have h1 :
        (h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e) / h =
          (v (x + h • e) - v x) / h := by
      rw [hCombined]
    have h2 :
        (h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e) / h =
          ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e := by
      rw [mul_comm, mul_div_assoc, div_self hh, mul_one]
    rw [← h2, h1]
  have hrewrite_goal :
      diffQuot i h v x =
        ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e := by
    rw [diffQuot_apply_of_ne (d := d) i hh v x]
    rw [hdiv]
  rw [hrewrite_goal]

omit [NeZero d] in
lemma sq_diffQuot_le_integral_sq_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (x : E) :
    (diffQuot i h v x) ^ 2 ≤
      ∫ s in Set.Ioc (0 : ℝ) 1,
        ((fderiv ℝ v (x + (s * h) • EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1)) ^ 2 := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  have hmain :=
    DifferentialGeometry.Analysis.Calculus.sq_slope_le_integral_sq_fderiv
      (f := v) hv (x := x) (v := h • e)
  have hLHS : (v (x + h • e) - v x) ^ 2 = h ^ 2 * (diffQuot i h v x) ^ 2 := by
    rw [diffQuot_apply_of_ne (d := d) i hh v x]
    field_simp
    ring
  have hRHS : (∫ t in (0 : ℝ)..1, ‖(fderiv ℝ v (x + t • (h • e))) (h • e)‖ ^ 2) =
      h ^ 2 * ∫ s in Set.Ioc (0 : ℝ) 1,
        ((fderiv ℝ v (x + (s * h) • e)) e) ^ 2 := by
    have hcongr : (∫ t in (0 : ℝ)..1, ‖(fderiv ℝ v (x + t • (h • e))) (h • e)‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, h ^ 2 * ((fderiv ℝ v (x + (t * h) • e)) e) ^ 2 := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      have ht : t • (h • e) = (t * h) • e := by rw [smul_smul]
      rw [ht]
      have hmap : (fderiv ℝ v (x + (t * h) • e)) (h • e) =
          h • ((fderiv ℝ v (x + (t * h) • e)) e) :=
        ContinuousLinearMap.map_smul (fderiv ℝ v (x + (t * h) • e)) h e
      rw [hmap, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)
  rw [hLHS, hRHS] at hmain
  have hh2 : (0 : ℝ) < h ^ 2 := by positivity
  exact (mul_le_mul_iff_of_pos_left hh2).mp hmain

omit [NeZero d] in
lemma sq_diffQuot_le_integral_indicator
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    {Ω : Set E} (hΩ : MeasurableSet Ω)
    {Ω' : Set E} (hΩ' : MeasurableSet Ω')
    (h_admissible : ∀ x ∈ Ω', ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      x + (s * h) • EuclideanSpace.single i 1 ∈ Ω)
    (x : E) (hx : x ∈ Ω') :
    (diffQuot i h v x) ^ 2 ≤
      ∫ s in Set.Ioc (0 : ℝ) 1,
        Ω.indicator (fun y => ((fderiv ℝ v y) (EuclideanSpace.single i 1)) ^ 2)
          (x + (s * h) • EuclideanSpace.single i 1) := by
  let _ := hΩ
  let _ := hΩ'
  have hbase :
      (diffQuot i h v x) ^ 2 ≤
        ∫ s in Set.Ioc (0 : ℝ) 1,
          ((fderiv ℝ v (x + (s * h) • EuclideanSpace.single i 1))
            (EuclideanSpace.single i 1)) ^ 2 :=
    sq_diffQuot_le_integral_sq_partialDeriv (d := d) hv i hh x
  have hpt :
      ∀ᵐ s : ℝ ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)),
        ((fderiv ℝ v (x + (s * h) • EuclideanSpace.single i 1))
            (EuclideanSpace.single i 1)) ^ 2 =
          Ω.indicator
            (fun y => ((fderiv ℝ v y) (EuclideanSpace.single i 1)) ^ 2)
            (x + (s * h) • EuclideanSpace.single i 1) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall ?_
    intro s hs
    have hin : x + (s * h) • EuclideanSpace.single i 1 ∈ Ω :=
      h_admissible x hx s hs
    rw [Set.indicator_of_mem hin]
  have heq :
      ∫ s in Set.Ioc (0 : ℝ) 1,
        ((fderiv ℝ v (x + (s * h) • EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1)) ^ 2 =
      ∫ s in Set.Ioc (0 : ℝ) 1,
        Ω.indicator
          (fun y => ((fderiv ℝ v y) (EuclideanSpace.single i 1)) ^ 2)
          (x + (s * h) • EuclideanSpace.single i 1) := by
    refine integral_congr_ae ?_
    exact hpt
  rw [← heq]
  exact hbase

omit [NeZero d] in
theorem lintegral_enorm_sq_diffQuot_le_lintegral_enorm_sq_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0) :
    ∫⁻ x : E, (‖diffQuot i h v x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure E) ≤
      ∫⁻ y : E,
        (‖(fderiv ℝ v y) (EuclideanSpace.single i 1)‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume : Measure E) := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  set H : E → ℝ≥0∞ := fun y => (‖(fderiv ℝ v y) e‖ₑ : ℝ≥0∞) ^ 2 with hH_def
  have hfd_cont : Continuous (fun y : E => fderiv ℝ v y) :=
    hv.continuous_fderiv one_ne_zero
  have h_partial_cont : Continuous (fun y : E => (fderiv ℝ v y) e) :=
    hfd_cont.clm_apply continuous_const
  have hH_meas : Measurable H := by
    rw [hH_def]
    exact h_partial_cont.measurable.enorm.pow_const 2
  have hPair_meas :
      Measurable (fun p : E × ℝ => H (p.1 + (p.2 * h) • e)) := by
    have h1 : Measurable (fun p : E × ℝ => p.1) := measurable_fst
    have h2 : Measurable (fun p : E × ℝ => p.2) := measurable_snd
    have h3 : Measurable (fun p : E × ℝ => p.2 * h) :=
      h2.mul measurable_const
    have h4 : Measurable (fun p : E × ℝ => (p.2 * h) • e) :=
      h3.smul measurable_const
    have h5 : Measurable (fun p : E × ℝ => p.1 + (p.2 * h) • e) :=
      h1.add h4
    exact hH_meas.comp h5
  have hpt : ∀ x : E,
      (‖diffQuot i h v x‖ₑ : ℝ≥0∞) ^ 2 ≤
        ∫⁻ s in Set.Ioc (0 : ℝ) 1, H (x + (s * h) • e) := by
    intro x
    have hreal := sq_diffQuot_le_integral_sq_partialDeriv (d := d) hv i hh x
    have hLHS_eq :
        (‖diffQuot i h v x‖ₑ : ℝ≥0∞) ^ 2 =
          ENNReal.ofReal ((diffQuot i h v x) ^ 2) := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
        sq_abs]
    have hgamma_cont : Continuous (fun s : ℝ => x + (s * h) • e) :=
      continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const)
    have hreal_int_cont : Continuous (fun s : ℝ =>
        ((fderiv ℝ v (x + (s * h) • e)) e) ^ 2) :=
      ((h_partial_cont.comp hgamma_cont)).pow 2
    have hreal_int :
        Integrable (fun s : ℝ => ((fderiv ℝ v (x + (s * h) • e)) e) ^ 2)
          ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
      hreal_int_cont.integrableOn_Ioc (a := 0) (b := 1)
    have hConvert :
        ENNReal.ofReal
            (∫ s in Set.Ioc (0 : ℝ) 1,
              ((fderiv ℝ v (x + (s * h) • e)) e) ^ 2) =
          ∫⁻ s in Set.Ioc (0 : ℝ) 1, H (x + (s * h) • e) := by
      rw [ofReal_integral_eq_lintegral_ofReal hreal_int
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
      refine lintegral_congr_ae ?_
      filter_upwards with s
      change ENNReal.ofReal (((fderiv ℝ v (x + (s * h) • e)) e) ^ 2) =
        (‖(fderiv ℝ v (x + (s * h) • e)) e‖ₑ : ℝ≥0∞) ^ 2
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
        sq_abs]
    rw [hLHS_eq, ← hConvert]
    exact ENNReal.ofReal_le_ofReal hreal
  have h_step12 :
      ∫⁻ x : E, (‖diffQuot i h v x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure E) ≤
        ∫⁻ x : E,
          (∫⁻ s in Set.Ioc (0 : ℝ) 1, H (x + (s * h) • e))
          ∂(volume : Measure E) := by
    refine lintegral_mono ?_
    intro x; exact hpt x
  have hAEMeas_pair : AEMeasurable
      (Function.uncurry (fun (x : E) (s : ℝ) => H (x + (s * h) • e)))
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine Measurable.aemeasurable ?_
    have : Measurable (Function.uncurry
        (fun (x : E) (s : ℝ) => H (x + (s * h) • e))) := hPair_meas
    exact this
  have h_swap :
      ∫⁻ x : E,
          ∫⁻ s in Set.Ioc (0 : ℝ) 1, H (x + (s * h) • e) =
        ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          ∫⁻ x : E, H (x + (s * h) • e) := by
    exact lintegral_lintegral_swap hPair_meas.aemeasurable
  have hTrans : ∀ s : ℝ,
      ∫⁻ x : E, H (x + (s * h) • e) ∂(volume : Measure E) =
        ∫⁻ y : E, H y ∂(volume : Measure E) := by
    intro s
    have hMP : MeasurePreserving
        (fun x : E => x + (s * h) • e) volume volume :=
      measurePreserving_add_right volume _
    exact hMP.lintegral_comp hH_meas
  have h_inner_eq :
      (fun s : ℝ => ∫⁻ x : E, H (x + (s * h) • e) ∂(volume : Measure E)) =
        fun _ => ∫⁻ y : E, H y ∂(volume : Measure E) := by
    funext s; exact hTrans s
  have hVol_unit : ((volume : Measure ℝ)) (Set.Ioc (0 : ℝ) 1) = 1 := by
    simp [Real.volume_Ioc]
  have h_lintegral_const :
      ∫⁻ s in Set.Ioc (0 : ℝ) 1,
        ∫⁻ x : E, H (x + (s * h) • e) ∂(volume : Measure E)
        ∂((volume : Measure ℝ)) = ∫⁻ y : E, H y ∂(volume : Measure E) := by
    rw [h_inner_eq]
    rw [lintegral_const]
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp [hVol_unit]
  calc ∫⁻ x : E, (‖diffQuot i h v x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure E)
      ≤ ∫⁻ x : E,
            (∫⁻ s in Set.Ioc (0 : ℝ) 1, H (x + (s * h) • e))
            ∂(volume : Measure E) := h_step12
    _ = ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            ∫⁻ x : E, H (x + (s * h) • e)
            ∂(volume : Measure E)
          ∂((volume : Measure ℝ)) := h_swap
    _ = ∫⁻ y : E, H y ∂(volume : Measure E) := h_lintegral_const

omit [NeZero d] in
theorem eLpNorm_diffQuot_le_eLpNorm_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0) :
    eLpNorm (diffQuot i h v) 2 (volume : Measure E) ≤
      eLpNorm (fun y =>
        (fderiv ℝ v y) (EuclideanSpace.single i 1)) 2 (volume : Measure E) := by
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h2_ne_zero h2_ne_top
      (continuous_diffQuot_of_continuous i h hv.continuous).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h2_ne_zero h2_ne_top
      ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable]
  have h2_toReal : ((2 : ℝ≥0∞)).toReal = 2 := by
    show ENNReal.toReal 2 = 2
    rfl
  rw [h2_toReal]
  have h_pow_eq :
      ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ (2 : ℕ) := by
    intro a
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
  conv_lhs =>
    rw [show
        (∫⁻ x : E, (‖diffQuot i h v x‖ₑ : ℝ≥0∞) ^ (2 : ℝ)
          ∂(volume : Measure E)) =
          ∫⁻ x : E, (‖diffQuot i h v x‖ₑ : ℝ≥0∞) ^ (2 : ℕ)
          ∂(volume : Measure E) from by
        refine lintegral_congr_ae ?_
        filter_upwards with x using h_pow_eq _]
  conv_rhs =>
    rw [show
        (∫⁻ y : E, (‖(fderiv ℝ v y) (EuclideanSpace.single i 1)‖ₑ : ℝ≥0∞) ^
              (2 : ℝ)
            ∂(volume : Measure E)) =
          ∫⁻ y : E,
              (‖(fderiv ℝ v y) (EuclideanSpace.single i 1)‖ₑ : ℝ≥0∞) ^
                (2 : ℕ)
              ∂(volume : Measure E) from by
        refine lintegral_congr_ae ?_
        filter_upwards with y using h_pow_eq _]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact lintegral_enorm_sq_diffQuot_le_lintegral_enorm_sq_partialDeriv
    (d := d) hv i hh

omit [NeZero d] in
theorem hasWeakPartialDeriv_of_diffQuot_tendsto_inner
    (i : Fin d) {v g : E → ℝ}
    (hv_memLp : MemLp v 2 (volume : Measure E))
    {hₙ : ℕ → ℝ} (hₙ_ne : ∀ n, hₙ n ≠ 0)
    (h_weak :
      ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        Tendsto (fun n =>
          ∫ x, diffQuot i (hₙ n) v x * φ x ∂(volume : Measure E))
          atTop
          (𝓝 (∫ x, g x * φ x ∂(volume : Measure E))))
    (h_dual :
      ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        Tendsto (fun n =>
          ∫ x, v x * diffQuot i (-(hₙ n)) φ x ∂(volume : Measure E))
          atTop
          (𝓝 (∫ x, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
            ∂(volume : Measure E)))) :
    DeGiorgi.HasWeakPartialDeriv i g v Set.univ := by
  intro φ hφ_smooth hφ_support _
  have hφ_C1 : ContDiff ℝ 1 φ := hφ_smooth.of_le (by norm_cast)
  have hφ_memLp : MemLp φ 2 volume :=
    hφ_smooth.continuous.memLp_of_hasCompactSupport hφ_support
  have hIBP : ∀ n : ℕ,
      ∫ x, diffQuot i (hₙ n) v x * φ x ∂(volume : Measure E) =
        -∫ x, v x * diffQuot i (-(hₙ n)) φ x ∂(volume : Measure E) := by
    intro n
    exact integral_diffQuot_mul_eq_neg_integral_mul_diffQuot
      (d := d) i (hₙ_ne n) hv_memLp hφ_memLp
  have hRHS_inner_tendsto :
      Tendsto (fun n =>
        ∫ x, v x * diffQuot i (-(hₙ n)) φ x ∂(volume : Measure E))
        atTop
        (𝓝 (∫ x, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
          ∂(volume : Measure E))) :=
    h_dual φ hφ_smooth hφ_support
  have hIBP_RHS_tendsto :
      Tendsto (fun n =>
        -∫ x, v x * diffQuot i (-(hₙ n)) φ x ∂(volume : Measure E))
        atTop
        (𝓝 (-∫ x, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
          ∂(volume : Measure E))) :=
    hRHS_inner_tendsto.neg
  have hLHS_tendsto :
      Tendsto (fun n =>
        ∫ x, diffQuot i (hₙ n) v x * φ x ∂(volume : Measure E))
        atTop
        (𝓝 (∫ x, g x * φ x ∂(volume : Measure E))) :=
    h_weak φ hφ_smooth hφ_support
  have hLHS_eq_RHS_tendsto :
      Tendsto (fun n =>
        ∫ x, diffQuot i (hₙ n) v x * φ x ∂(volume : Measure E))
        atTop
        (𝓝 (-∫ x, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
          ∂(volume : Measure E))) := by
    have heq :
        (fun n =>
            ∫ x, diffQuot i (hₙ n) v x * φ x ∂(volume : Measure E)) =
          fun n =>
            -∫ x, v x * diffQuot i (-(hₙ n)) φ x ∂(volume : Measure E) := by
      funext n; exact hIBP n
    rw [heq]
    exact hIBP_RHS_tendsto
  have h_eq_limits :=
    tendsto_nhds_unique hLHS_tendsto hLHS_eq_RHS_tendsto
  change ∫ x in Set.univ, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
    -∫ x in Set.univ, g x * φ x
  rw [setIntegral_univ, setIntegral_univ]
  linarith [h_eq_limits]

omit [NeZero d] in
private lemma eLpNorm_translate_eq {p : ℝ≥0∞} (i : Fin d) (h : ℝ) (f : E → ℝ) :
    eLpNorm (Sobolev.translate i h f) p (volume : Measure E) = eLpNorm f p (volume : Measure E) := by
  by_cases hf : AEStronglyMeasurable f (volume : Measure E)
  · exact eLpNorm_comp_measurePreserving hf (measurePreserving_translate i h)
  · have hemb : MeasurableEmbedding (fun x : E => x + h • EuclideanSpace.single i 1) :=
      (Homeomorph.addRight (h • EuclideanSpace.single i 1)).measurableEmbedding
    have hnot : ¬ AEStronglyMeasurable (Sobolev.translate i h f) (volume : Measure E) := by
      rw [show Sobolev.translate i h f =
        f ∘ (fun x : E => x + h • EuclideanSpace.single i 1) from rfl]
      rw [(measurePreserving_translate i h).aestronglyMeasurable_comp_iff hemb]
      exact hf
    rw [eLpNorm_of_not_aestronglyMeasurable hnot, eLpNorm_of_not_aestronglyMeasurable hf]

omit [NeZero d] in
theorem eLpNorm_diffQuot_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    (i : Fin d) {h : ℝ} (hh : h ≠ 0) (f : E → ℝ) :
    eLpNorm (diffQuot i h f) p (volume : Measure E) ≤
      (2 / ENNReal.ofReal |h|) * eLpNorm f p (volume : Measure E) := by
  have hdq : diffQuot i h f = h⁻¹ • (Sobolev.translate i h f - f) := by
    funext x
    rw [diffQuot_apply_of_ne (d := d) i hh f x]
    simp only [Pi.smul_apply, Pi.sub_apply, Sobolev.translate, div_eq_mul_inv, smul_eq_mul]
    ring
  have hsub : eLpNorm (Sobolev.translate i h f - f) p (volume : Measure E) ≤
      eLpNorm (Sobolev.translate i h f) p (volume : Measure E) +
        eLpNorm f p (volume : Measure E) :=
    eLpNorm_sub_le hp
  rw [eLpNorm_translate_eq i h f] at hsub
  have hcoef : (‖(h⁻¹ : ℝ)‖ₑ : ℝ≥0∞) = (ENNReal.ofReal |h|)⁻¹ := by
    rw [Real.enorm_eq_ofReal_abs, abs_inv]
    exact ENNReal.ofReal_inv_of_pos (abs_pos.mpr hh)
  rw [hdq, eLpNorm_const_smul, hcoef]
  calc (ENNReal.ofReal |h|)⁻¹ * eLpNorm (Sobolev.translate i h f - f) p (volume : Measure E)
      ≤ (ENNReal.ofReal |h|)⁻¹ *
          (eLpNorm f p (volume : Measure E) + eLpNorm f p (volume : Measure E)) := by
        gcongr
    _ = (2 / ENNReal.ofReal |h|) * eLpNorm f p (volume : Measure E) := by
        rw [ENNReal.div_eq_inv_mul,
          show eLpNorm f p (volume : Measure E) + eLpNorm f p (volume : Measure E) =
            2 * eLpNorm f p (volume : Measure E) from (two_mul _).symm]
        ring

end DifferentialGeometry.Analysis.Sobolev
