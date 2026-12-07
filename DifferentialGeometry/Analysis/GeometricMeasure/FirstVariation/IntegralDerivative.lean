/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.JacobianBounds
public import Mathlib.Analysis.Calculus.ParametricIntegral

public section
open Set Filter MeasureTheory Function Metric
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

namespace Varifold

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}


omit [BorelSpace E] in
theorem setIntegral_tangentialDivergence_eq_firstVariation
    (V : Varifold n U) (X : E → E)
    (K : Set (E)) (hsupport : tsupport X ⊆ K) :
    ∫ z in K ×ˢ (univ : Set (Grassmannian n E)),
      tangentialDivergence X z.1 z.2 ∂V.toMeasure = V.firstVariation X := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  by_contra hne
  have hmem : z ∈ support
      (fun z : E × Grassmannian n E ↦ tangentialDivergence X z.1 z.2) := hne
  have hsup := support_tangentialDivergence_subset X hmem
  exact hz ⟨hsupport hsup.1, mem_univ _⟩


theorem hasDerivAt_integral_tangentialJacobian_id_add_smul
    (V : Varifold n U) (X : E → E)
    (hX : ContDiff ℝ 1 X) (hXcompact : HasCompactSupport X)
    (K : Set (E)) (hK : IsCompact K) (hKU : K ⊆ U)
    (hsupport : tsupport X ⊆ K) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ z in K ×ˢ (univ : Set (Grassmannian n E)),
        tangentialJacobian (fun y ↦ y + t • X y) (z.1, z.2) ∂V.toMeasure)
      (V.firstVariation X) 0 := by
  obtain ⟨ε, C, hε, hC⟩ :=
    exists_uniform_lipschitzOnWith_tangentialJacobian (n := n) X hX hXcompact
  have hfinite := V.finite_on_compact K hK hKU
  have hzero : IntegrableOn
      (fun z : E × Grassmannian n E ↦
        tangentialJacobian (fun y ↦ y + (0 : ℝ) • X y) (z.1, z.2))
      (K ×ˢ (univ : Set (Grassmannian n E))) V.toMeasure := by
    simpa only [zero_smul, add_zero, tangentialJacobian_id] using
      (integrableOn_const hfinite : IntegrableOn
        (fun _ : E × Grassmannian n E ↦ (1 : ℝ))
        (K ×ˢ (univ : Set (Grassmannian n E))) V.toMeasure)
  have hlip : ∀ᵐ z ∂(V.toMeasure.restrict (K ×ˢ (univ : Set (Grassmannian n E)))),
      LipschitzOnWith (Real.nnabs (C : ℝ))
        (fun t : ℝ ↦ tangentialJacobian (fun y ↦ y + t • X y) (z.1, z.2))
        (ball 0 ε) := by
    filter_upwards with z
    simpa only [Real.nnabs_coe] using hC z.1 z.2
  have hdiff : ∀ᵐ z ∂(V.toMeasure.restrict (K ×ˢ (univ : Set (Grassmannian n E)))),
      HasDerivAt
        (fun t : ℝ ↦ tangentialJacobian (fun y ↦ y + t • X y) (z.1, z.2))
        (tangentialDivergence X z.1 z.2) 0 := by
    filter_upwards with z
    exact hasDerivAt_tangentialJacobian_id_add_smul X z.1 z.2
      hX.differentiable_one.differentiableAt
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (bound := fun _ : E × Grassmannian n E ↦ (C : ℝ))
    (Metric.ball_mem_nhds 0 hε)
    (Eventually.of_forall fun t ↦
      (continuous_tangentialJacobian (contDiff_id.add (hX.const_smul t))).aestronglyMeasurable)
    hzero
    (continuous_tangentialDivergence hX).aestronglyMeasurable hlip
    (integrableOn_const hfinite) hdiff
  rwa [setIntegral_tangentialDivergence_eq_firstVariation V X K hsupport] at hderiv


theorem eventually_integrableOn_tangentialJacobian_id_add_smul
    (V : Varifold n U) (X : E → E)
    (hX : ContDiff ℝ 1 X) (hXcompact : HasCompactSupport X)
    (K : Set (E)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ᶠ t : ℝ in 𝓝 0, IntegrableOn
      (fun z : E × Grassmannian n E ↦
        tangentialJacobian (fun y ↦ y + t • X y) (z.1, z.2))
      (K ×ˢ (univ : Set (Grassmannian n E))) V.toMeasure := by
  obtain ⟨ε, C, hε, hC⟩ :=
    exists_uniform_lipschitzOnWith_tangentialJacobian (n := n) X hX hXcompact
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  have hflow : ContDiff ℝ 1 (fun x ↦ x + t • X x) := contDiff_id.add (hX.const_smul t)
  apply Integrable.mono' (integrableOn_const (V.finite_on_compact K hK hKU)
    (C := (C : ℝ) * ε + 1))
    (continuous_tangentialJacobian hflow).aestronglyMeasurable
  filter_upwards with z
  have hlip := (hC z.1 z.2).dist_le_mul t ht 0 (mem_ball_self hε)
  simp only [zero_smul, add_zero, tangentialJacobian_id, Real.dist_eq, sub_zero] at hlip
  have hupper := (le_abs_self
    (tangentialJacobian (fun y ↦ y + t • X y) (z.1, z.2) - 1)).trans hlip
  have habs : |t| < ε := by simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
  rw [Real.norm_eq_abs, abs_of_nonneg (tangentialJacobian_nonneg _ _)]
  nlinarith [C.coe_nonneg]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem injective_id_add_smul_of_lipschitzWith
    (X : E → E) {L : ℝ≥0} (hX : LipschitzWith L X)
    {t : ℝ} (ht : |t| * (L : ℝ) < 1) :
    Injective (fun x ↦ x + t • X x) := by
  intro x y hxy
  have hsub : x - y + t • (X x - X y) = 0 := by
    calc
      _ = (x + t • X x) - (y + t • X y) := by module
      _ = 0 := sub_eq_zero.mpr hxy
  have heq : ‖x - y‖ = |t| * ‖X x - X y‖ := by
    rw [eq_neg_of_add_eq_zero_left hsub, norm_neg, norm_smul, Real.norm_eq_abs]
  have hLip : ‖X x - X y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hX.dist_le_mul x y
  have hle : ‖x - y‖ ≤ (|t| * (L : ℝ)) * ‖x - y‖ := by
    rw [heq]
    calc
      |t| * ‖X x - X y‖ ≤ |t| * ((L : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hLip (abs_nonneg t)
      _ = (|t| * (L : ℝ)) * (|t| * ‖X x - X y‖) := by rw [← heq]; ring
  have hz : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem eventually_injective_id_add_smul
    (X : E → E) (hX : ContDiff ℝ 1 X)
    (hXcompact : HasCompactSupport X) :
    ∀ᶠ t : ℝ in 𝓝 0, Injective (fun x ↦ x + t • X x) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hXcompact hX one_ne_zero
  have hc : Continuous (fun t : ℝ ↦ |t| * (L : ℝ)) := by fun_prop
  have ht : ∀ᶠ t : ℝ in 𝓝 0, |t| * (L : ℝ) < 1 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp)
  exact ht.mono fun _ ht ↦ injective_id_add_smul_of_lipschitzWith X hL ht


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem imageMap_preimage_cylinder_id_add_smul
    (X : E → E) (K : Set (E))
    (hsupport : tsupport X ⊆ K) (t : ℝ)
    (hinj : Injective (fun x ↦ x + t • X x)) :
    imageMap (n := n) (fun x ↦ x + t • X x) ⁻¹'
        (K ×ˢ (univ : Set (Grassmannian n E))) =
      K ×ˢ (univ : Set (Grassmannian n E)) := by
  let f : E → E := fun x ↦ x + t • X x
  have hfix : ∀ x, x ∉ K → f x = x := by
    intro x hx
    have hzero : X x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsupport h))
    simp [f, hzero]
  ext z
  change (f z.1 ∈ K ∧ True) ↔ (z.1 ∈ K ∧ True)
  simp only [and_true]
  constructor
  · intro hz
    by_contra hx
    exact hx ((hfix z.1 hx) ▸ hz)
  · intro hz
    by_contra hx
    have heq : f z.1 = z.1 := hinj (hfix (f z.1) hx)
    exact hx (heq.symm ▸ hz)


omit [BorelSpace E] in
theorem pushforwardMeasure_cylinder_toReal_eq_integral
    (V : Varifold n U) (X : E → E)
    (K : Set (E)) (hK : MeasurableSet K) (hsupport : tsupport X ⊆ K)
    (t : ℝ) (hinj : Injective (fun x ↦ x + t • X x))
    (hF : Measurable (imageMap (n := n) (fun x ↦ x + t • X x)))
    (hJ : AEStronglyMeasurable
      (fun z : E × Grassmannian n E ↦
        tangentialJacobian (fun x ↦ x + t • X x) (z.1, z.2))
      (V.toMeasure.restrict (K ×ˢ (univ : Set (Grassmannian n E))))) :
    (V.pushforwardMeasure (fun x ↦ x + t • X x)
      (K ×ˢ (univ : Set (Grassmannian n E)))).toReal =
      ∫ z in K ×ˢ (univ : Set (Grassmannian n E)),
        tangentialJacobian (fun x ↦ x + t • X x) (z.1, z.2) ∂V.toMeasure := by
  rw [V.pushforwardMeasure_apply _ hF (hK.prod MeasurableSet.univ),
    imageMap_preimage_cylinder_id_add_smul X K hsupport t hinj]
  simp only [tangentialJacobianENNReal]
  exact (integral_eq_lintegral_of_nonneg_ae
    (f := fun z : E × Grassmannian n E ↦
      tangentialJacobian (fun x ↦ x + t • X x) (z.1, z.2))
    (Eventually.of_forall fun z ↦ tangentialJacobian_nonneg _ _) hJ).symm


theorem eventually_pushforwardMeasure_cylinder_ne_top
    (V : Varifold n U) (X : E → E)
    (hX : ContDiff ℝ 1 X) (hXcompact : HasCompactSupport X)
    (K : Set (E)) (hK : IsCompact K) (hKU : K ⊆ U)
    (hsupport : tsupport X ⊆ K) :
    ∀ᶠ t : ℝ in 𝓝 0, V.pushforwardMeasure (fun x ↦ x + t • X x)
      (K ×ˢ (univ : Set (Grassmannian n E))) ≠ ∞ := by
  filter_upwards [eventually_injective_id_add_smul X hX hXcompact,
    V.eventually_integrableOn_tangentialJacobian_id_add_smul X hX hXcompact K hK hKU]
      with t hinj hJint
  have hF : Measurable (imageMap (n := n) (fun x ↦ x + t • X x)) :=
    measurable_imageMap (contDiff_id.add (hX.const_smul t)).continuous.measurable
  rw [V.pushforwardMeasure_apply _ hF (hK.measurableSet.prod MeasurableSet.univ),
    imageMap_preimage_cylinder_id_add_smul X K hsupport t hinj]
  simp only [tangentialJacobianENNReal]
  exact (lintegral_ofReal_ne_top_iff_integrable hJint.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ tangentialJacobian_nonneg _ _)).mpr hJint


theorem hasDerivAt_pushforwardMeasure_cylinder_id_add_smul
    (V : Varifold n U) (X : E → E)
    (hX : ContDiff ℝ 1 X) (hXcompact : HasCompactSupport X)
    (K : Set (E)) (hK : IsCompact K) (hKU : K ⊆ U)
    (hsupport : tsupport X ⊆ K) :
    HasDerivAt
      (fun t : ℝ ↦ (V.pushforwardMeasure (fun x ↦ x + t • X x)
        (K ×ˢ (univ : Set (Grassmannian n E)))).toReal)
      (V.firstVariation X) 0 := by
  apply (V.hasDerivAt_integral_tangentialJacobian_id_add_smul
    X hX hXcompact K hK hKU hsupport).congr_of_eventuallyEq
  filter_upwards [eventually_injective_id_add_smul X hX hXcompact] with t hinj
  have hflow : ContDiff ℝ 1 (fun x ↦ x + t • X x) := contDiff_id.add (hX.const_smul t)
  exact V.pushforwardMeasure_cylinder_toReal_eq_integral X K hK.measurableSet
    hsupport t hinj (measurable_imageMap hflow.continuous.measurable)
    (continuous_tangentialJacobian hflow).aestronglyMeasurable

end

end Varifold

end DifferentialGeometry.Analysis.GeometricMeasure
