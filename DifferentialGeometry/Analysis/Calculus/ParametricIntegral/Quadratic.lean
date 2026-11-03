module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import DifferentialGeometry.Analysis.Calculus.Variation.Quadratic
public import DifferentialGeometry.Analysis.Integration.Lp.QuadraticBounds

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Analysis.Sobolev

section Measurability

private theorem aestronglyMeasurable_clm_apply
    {α X Y : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {μ : Measure α}
    {f : α → X →L[ℝ] Y} {u : α → X}
    (hf : AEStronglyMeasurable f μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => f x (u x)) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hf.prodMk hu)

private theorem aestronglyMeasurable_comp_of_continuousOn
    {α X Y : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {μ : Measure α} {f : X → Y} {V : Set X} (hV : MeasurableSet V)
    (hf : ContinuousOn f V) {u : α → X} (hu : AEStronglyMeasurable u μ)
    (huV : ∀ᵐ x ∂μ, u x ∈ V) : AEStronglyMeasurable (fun x => f (u x)) μ := by
  classical
  have hm : Measurable (V.piecewise f (fun _ => 0)) :=
    hf.measurable_piecewise continuousOn_const hV
  exact (hm.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable.congr
    (huV.mono fun x hx => Set.piecewise_eq_of_mem V f (fun _ => 0) hx)

end Measurability

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local instance metricFormNormedAdd : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance metricFormNormedSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance metricDerivNormedAdd : NormedAddCommGroup (F →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance metricDerivNormedSpace : NormedSpace ℝ (F →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace

theorem hasDerivAt_integral_quadratic_form
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {u φ : α → F} {v w : ι → α → F}
    {A : F → F →L[ℝ] F →L[ℝ] ℝ} {V K : Set F}
    (hu : AEStronglyMeasurable u μ) (hφm : AEStronglyMeasurable φ μ)
    (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V) (hK : IsCompact K) (hKV : K ⊆ V)
    (huK : ∀ᵐ x ∂μ, u x ∈ K) {P : ℝ} (hP : 0 ≤ P) (hφ : ∀ x, ‖φ x‖ ≤ P)
    (hv : ∀ j, MemLp (v j) 2 μ) (hw : ∀ j, MemLp (w j) 2 μ) :
    Integrable (fun x => (∑ j : ι,
      ((fderiv ℝ A (u x) (φ x)) (v j x) (v j x) +
        A (u x) (w j x) (v j x) + A (u x) (v j x) (w j x)))) μ ∧
    HasDerivAt (fun t : ℝ => ∫ x, ∑ j : ι,
      A (u x + t • φ x) (v j x + t • w j x) (v j x + t • w j x) ∂μ)
      (∫ x, (∑ j : ι, ((fderiv ℝ A (u x) (φ x)) (v j x) (v j x) +
        A (u x) (w j x) (v j x) + A (u x) (v j x) (w j x))) ∂μ) 0 := by
  classical
  borelize F (F →L[ℝ] F →L[ℝ] ℝ) (F →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ))
  obtain ⟨δ₀, hδ₀, C, hC, hbounds⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_compact_metric_range_bounds hV hA hK hKV P hP
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
  have hδ₀le : δ ≤ δ₀ := min_le_left _ _
  have hδone : δ ≤ 1 := min_le_right _ _
  let U := fun (t : ℝ) (x : α) => u x + t • φ x
  let W := fun (t : ℝ) (j : ι) (x : α) => v j x + t • w j x
  let f := fun (t : ℝ) (x : α) => ∑ j : ι, A (U t x) (W t j x) (W t j x)
  let f' := fun (t : ℝ) (x : α) => ∑ j : ι,
    ((fderiv ℝ A (U t x) (φ x)) (W t j x) (W t j x) +
      A (U t x) (w j x) (W t j x) + A (U t x) (W t j x) (w j x))
  have hbu (x : α) (hx : u x ∈ K) (t : ℝ) (ht : |t| < δ) :
      U t x ∈ V ∧ ‖A (U t x)‖ ≤ C ∧ ‖fderiv ℝ A (U t x)‖ ≤ C :=
    hbounds (u x) hx (φ x) (hφ x) t (ht.trans_le hδ₀le)
  have hUm (t : ℝ) : AEStronglyMeasurable (U t) μ := hu.add (hφm.const_smul t)
  have hWm (t : ℝ) (j : ι) : AEStronglyMeasurable (W t j) μ :=
    (hv j).aestronglyMeasurable.add ((hw j).aestronglyMeasurable.const_smul t)
  have hAm (t : ℝ) (ht : |t| < δ) : AEStronglyMeasurable (fun x => A (U t x)) μ :=
    aestronglyMeasurable_comp_of_continuousOn hV.measurableSet hA.continuousOn (hUm t)
      (huK.mono fun x hx => (hbu x hx t ht).1)
  have hDAm (t : ℝ) (ht : |t| < δ) :
      AEStronglyMeasurable (fun x => fderiv ℝ A (U t x)) μ :=
    aestronglyMeasurable_comp_of_continuousOn hV.measurableSet
      (hA.continuousOn_fderiv_of_isOpen hV le_rfl) (hUm t)
      (huK.mono fun x hx => (hbu x hx t ht).1)
  have hfm (t : ℝ) (ht : |t| < δ) : AEStronglyMeasurable (f t) μ := by
    have hh := Finset.aestronglyMeasurable_sum Finset.univ (fun (j : ι) _ =>
      aestronglyMeasurable_clm_apply
        (aestronglyMeasurable_clm_apply (hAm t ht) (hWm t j)) (hWm t j))
    convert hh using 1
    funext x
    simp only [f, Finset.sum_apply]
  have hf'm (t : ℝ) (ht : |t| < δ) : AEStronglyMeasurable (f' t) μ := by
    have hh := Finset.aestronglyMeasurable_sum Finset.univ (fun (j : ι) _ =>
      ((aestronglyMeasurable_clm_apply
        (aestronglyMeasurable_clm_apply (aestronglyMeasurable_clm_apply (hDAm t ht) hφm)
          (hWm t j)) (hWm t j)).add
        (aestronglyMeasurable_clm_apply
          (aestronglyMeasurable_clm_apply (hAm t ht) (hw j).aestronglyMeasurable) (hWm t j))).add
        (aestronglyMeasurable_clm_apply
          (aestronglyMeasurable_clm_apply (hAm t ht) (hWm t j)) (hw j).aestronglyMeasurable))
    convert hh using 1
    funext x
    simp only [f', Finset.sum_apply, Pi.add_apply]
  have hf0 : Integrable (f 0) μ := by
    refine (integrable_sum_norm_sq hv C).mono' (hfm 0 (by simpa using hδ)) ?_
    filter_upwards [huK] with x hx
    simp only [f, U, W, zero_smul, add_zero]
    calc
      ‖∑ j : ι, A (u x) (v j x) (v j x)‖ ≤
          ∑ j : ι, ‖A (u x) (v j x) (v j x)‖ := norm_sum_le _ _
      _ ≤ ∑ j : ι, C * ‖v j x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hAy : ‖A (u x)‖ ≤ C := by
          simpa only [U, zero_smul, add_zero] using (hbu x hx 0 (by simpa using hδ)).2.1
        calc
          _ ≤ ‖A (u x)‖ * ‖v j x‖ * ‖v j x‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ C * ‖v j x‖ * ‖v j x‖ := by gcongr
          _ = C * ‖v j x‖ ^ 2 := by ring
      _ = C * ∑ j : ι, ‖v j x‖ ^ 2 := (Finset.mul_sum ..).symm
  have hdiff (x : α) (hx : u x ∈ K) (t : ℝ) (ht : |t| < δ) :
      HasDerivAt (fun s => f s x) (f' t x) t := by
    have hh := HasDerivAt.sum (u := Finset.univ) (fun (j : ι) _ =>
      hasDerivAt_quadraticVariation A (u x) (φ x) (v j x) (w j x) t
        ((hA.contDiffAt (hV.mem_nhds (hbu x hx t ht).1)).differentiableAt (by norm_num)))
    convert hh using 1; try rfl
    funext s
    simp only [f, U, W, Finset.sum_apply]
  have hnear : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := f) (F' := f') (bound := fun x => C * ∑ j : ι,
      (P * (‖v j x‖ + ‖w j x‖) ^ 2 + 2 * ‖w j x‖ * (‖v j x‖ + ‖w j x‖))) hnear
    (by
      filter_upwards [hnear] with t ht
      exact hfm t (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht))
    hf0 (hf'm 0 (by simpa using hδ)) ?_
    (integrable_sum_quadratic_bound hv hw C P) ?_
  · simpa only [f, f', U, W, zero_smul, add_zero] using hresult
  · filter_upwards [huK] with x hx t ht
    have ht' : |t| < δ := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    dsimp only [f']
    calc
      ‖∑ j : ι, ((fderiv ℝ A (U t x) (φ x)) (W t j x) (W t j x) +
          A (U t x) (w j x) (W t j x) + A (U t x) (W t j x) (w j x))‖ ≤
        ∑ j : ι, ‖(fderiv ℝ A (U t x) (φ x)) (W t j x) (W t j x) +
          A (U t x) (w j x) (W t j x) + A (U t x) (W t j x) (w j x)‖ :=
      norm_sum_le _ _
      _ ≤ ∑ j : ι, C * (P * (‖v j x‖ + ‖w j x‖) ^ 2 +
          2 * ‖w j x‖ * (‖v j x‖ + ‖w j x‖)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hAt := (hA.contDiffAt (hV.mem_nhds (hbu x hx t ht').1)).differentiableAt
          (by norm_num)
        rw [← (hasDerivAt_quadraticVariation A (u x) (φ x) (v j x) (w j x) t hAt).deriv]
        exact norm_deriv_quadraticVariation_le A (u x) (φ x) (v j x) (w j x) t C P hAt
          (ht'.le.trans hδone) (hφ x) (hbu x hx t ht').2.1 (hbu x hx t ht').2.2
      _ = C * ∑ j : ι,
          (P * (‖v j x‖ + ‖w j x‖) ^ 2 + 2 * ‖w j x‖ * (‖v j x‖ + ‖w j x‖)) :=
        (Finset.mul_sum ..).symm
  · exact huK.mono fun x hx t ht => hdiff x hx t
      (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht)

end DifferentialGeometry.Analysis
