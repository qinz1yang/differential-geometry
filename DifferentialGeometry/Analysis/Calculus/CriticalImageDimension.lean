module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import DifferentialGeometry.Analysis.Integration.Measure.HausdorffDimension

public section

section

set_option autoImplicit false
open Set Metric Filter
open scoped NNReal ENNReal Topology
namespace DifferentialGeometry.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {s : Set E} {K : ℝ≥0}

theorem norm_sub_le_sq_of_fderiv_eq_zero (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hLip : LipschitzOnWith K (fderiv ℝ f) s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hz : fderiv ℝ f x = 0) :
    ‖f y - f x‖ ≤ (K : ℝ) * ‖y - x‖ ^ 2 := by
  have hseg : segment ℝ x y ⊆ s := hs.segment_subset hx hy
  have hbound (z : E) (hzm : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z‖ ≤ (K : ℝ) * ‖y - x‖ := by
    have hh := hLip.dist_le_mul z (hseg hzm) x hx
    rw [dist_eq_norm,hz,sub_zero,dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hzm) K.property)
  calc
    _ ≤ ((K : ℝ) * ‖y - x‖) * ‖y - x‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz => hf z (hseg hz)) hbound
        (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    _ = _ := by ring

theorem holderOnWith_fderiv_zeroSet (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hLip : LipschitzOnWith K (fderiv ℝ f) s) :
    HolderOnWith K 2 f {x ∈ s | fderiv ℝ f x = 0} := by
  intro x hx y hy
  have hh := norm_sub_le_sq_of_fderiv_eq_zero hs hf hLip hy.1 hx.1 hy.2
  rw [← dist_eq_norm,← dist_eq_norm] at hh
  rw [edist_dist,edist_dist,show ((2 : ℝ≥0) : ℝ) = 2 from rfl,ENNReal.rpow_two]
  have hcoe : (K : ℝ≥0∞) = ENNReal.ofReal (K : ℝ) := by simp
  rw [hcoe,← ENNReal.ofReal_pow (dist_nonneg : 0 ≤ dist x y)]
  erw [← ENNReal.ofReal_mul K.property]
  exact ENNReal.ofReal_le_ofReal hh

theorem exists_holderOnWith_fderiv_zeroSet_ball {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    ∃ K : ℝ≥0, ∃ r > 0,
      HolderOnWith K 2 f {y ∈ ball x r | fderiv ℝ f y = 0} := by
  obtain ⟨K, t, ht, hLip⟩ :=
    (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp (inter_mem ht hd)
  exact ⟨K, r, hr, holderOnWith_fderiv_zeroSet (convex_ball x r)
    (fun y hy => (hrt hy).2) (hLip.mono (fun y hy => (hrt hy).1))⟩

end DifferentialGeometry.Calculus

end

set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace DifferentialGeometry.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [SecondCountableTopology E] {f : E → F} {s : Set E}

theorem dimH_image_le_of_fderiv_eq_zero
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hz : ∀ x ∈ s, fderiv ℝ f x = 0) :
    dimH (f '' s) ≤ dimH s / 2 := by
  apply dimH_image_le_of_locally_holder_on (r := 2) (by norm_num)
  intro x hx
  obtain ⟨K, r, hr, hH⟩ := exists_holderOnWith_fderiv_zeroSet_ball (hf x hx)
  refine ⟨K, s ∩ ball x r, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)), ?_⟩
  exact hH.mono (fun y hy => ⟨hy.2, hz y hy.1⟩)

theorem addHaar_image_eq_zero_of_fderiv_eq_zero [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [Measure.IsAddHaarMeasure μ]
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hz : ∀ x ∈ s, fderiv ℝ f x = 0)
    (hd : dimH s / 2 < Module.finrank ℝ F) : μ (f '' s) = 0 :=
  DifferentialGeometry.Analysis.Integration.Measure.addHaar_eq_zero_of_dimH_lt μ
    ((dimH_image_le_of_fderiv_eq_zero hf hz).trans_lt hd)

theorem addHaar_image_eq_zero_of_fderiv_eq_zero_of_finrank_lt
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [Measure.IsAddHaarMeasure μ]
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hz : ∀ x ∈ s, fderiv ℝ f x = 0)
    (hd : Module.finrank ℝ E < 2 * Module.finrank ℝ F) : μ (f '' s) = 0 := by
  apply addHaar_image_eq_zero_of_fderiv_eq_zero μ hf hz
  have hb : dimH s ≤ (Module.finrank ℝ E : ℝ≥0∞) :=
    (dimH_mono (subset_univ s)).trans_eq (Real.dimH_univ_eq_finrank E)
  apply (ENNReal.div_le_div_right hb 2).trans_lt
  apply (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  exact_mod_cast (show Module.finrank ℝ E < Module.finrank ℝ F * 2 by omega)

end DifferentialGeometry.Calculus
