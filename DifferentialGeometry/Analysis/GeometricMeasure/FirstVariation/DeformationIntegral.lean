/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.DeformationFamily

@[expose] public section
open Set Filter MeasureTheory Function Metric
open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.InnerProductSpace

private theorem hasDerivAt_integral_of_contDiffAt_on_compact
    {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace α] [T2Space α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α]
    (μ : Measure α) (C : Set α) (hC : IsCompact C) (hμ : μ C ≠ ∞)
    (e : α → E) (he : Continuous e) (g : ℝ × E → ℝ)
    (hg : ∀ z ∈ C, ContDiffAt ℝ 1 g (0, e z)) :
    HasDerivAt (fun t : ℝ ↦ ∫ z in C, g (t, e z) ∂μ)
      (∫ z in C, fderiv ℝ g (0, e z) (1, 0) ∂μ) 0 := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ C, ContDiffAt ℝ 1 g (t, e z) := by
    apply hC.eventually_forall_of_forall_eventually
    intro z hz
    have hc : ContinuousAt (fun p : ℝ × α ↦ (p.1, e p.2)) (0, z) :=
      (continuous_fst.prodMk (he.comp continuous_snd)).continuousAt
    exact hc.eventually ((hg z hz).eventually (by norm_num))
  obtain ⟨r, hr, hrr⟩ := Metric.mem_nhds_iff.mp hnear
  let T := closedBall (0 : ℝ) (r / 2) ×ˢ C
  have hT : IsCompact T := (isCompact_closedBall _ _).prod hC
  have hcd (p : ℝ × α) (hp : p ∈ T) : ContDiffAt ℝ 1 g (p.1, e p.2) :=
    hrr ((show dist p.1 0 ≤ r / 2 from hp.1).trans_lt (by linarith)) p.2 hp.2
  have hdercont : ContinuousOn (fun p : ℝ × α ↦
      fderiv ℝ g (p.1, e p.2) (1, 0)) T := by
    intro p hp
    exact (((hcd p hp).fderiv_right (m := 0) (by norm_num)).continuousAt.comp
      (f := fun q : ℝ × α ↦ (q.1, e q.2))
      (continuous_fst.prodMk (he.comp continuous_snd)).continuousAt).clm_apply
        continuousAt_const |>.continuousWithinAt
  obtain ⟨B, hB⟩ := hT.exists_bound_of_continuousOn hdercont
  have ht0 : (0 : ℝ) ∈ closedBall 0 (r / 2) := mem_closedBall_self (by linarith)
  have hcont (t : ℝ) (ht : t ∈ closedBall 0 (r / 2)) :
      ContinuousOn (fun z ↦ g (t, e z)) C := by
    intro z hz
    exact ((hcd (t, z) ⟨ht, hz⟩).continuousAt.comp
      (f := fun y : α ↦ (t, e y))
      (continuous_const.prodMk he).continuousAt).continuousWithinAt
  have hcont' : ContinuousOn (fun z ↦ fderiv ℝ g (0, e z) (1, 0)) C := by
    exact hdercont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz ↦ ⟨ht0, hz⟩)
  have hball : ∀ᶠ t : ℝ in 𝓝 0, t ∈ ball 0 (r / 2) :=
    ball_mem_nhds 0 (by linarith)
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.restrict C) (F := fun t z ↦ g (t, e z))
    (F' := fun t z ↦ fderiv ℝ g (t, e z) (1, 0))
    (bound := fun _ ↦ B) (s := ball 0 (r / 2))
    (ball_mem_nhds 0 (by linarith))
    (hball.mono fun t ht ↦
      (hcont t (ball_subset_closedBall ht)).aestronglyMeasurable hC.measurableSet)
    ((hcont 0 ht0).integrableOn_of_subset_isCompact hC hC.measurableSet Subset.rfl hμ)
    (hcont'.aestronglyMeasurable hC.measurableSet)
    (by
      filter_upwards [ae_restrict_mem hC.measurableSet] with z hz t ht
      exact hB (t, z) ⟨ball_subset_closedBall ht, hz⟩)
    (integrableOn_const hμ)
    (by
      filter_upwards [ae_restrict_mem hC.measurableSet] with z hz t ht
      exact ((hcd (t, z) ⟨ball_subset_closedBall ht, hz⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t (e z))))
  exact hd

namespace Varifold
noncomputable section
variable {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}

theorem contDiffAt_deformation
    {F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiffOn ℝ 2 F (Ioo (-1 : ℝ) 1 ×ˢ U))
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) : ContDiffAt ℝ 2 F (t, x) :=
  hF.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨ht, hx⟩)

theorem contDiffOn_deformation_slice
    {F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiffOn ℝ 2 F (Ioo (-1 : ℝ) 1 ×ˢ U))
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ContDiffOn ℝ 1 (fun x ↦ F (t, x)) U :=
  (hF.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hx ↦ ⟨ht, hx⟩)

theorem spatialDerivative_zero
    {F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiffOn ℝ 2 F (Ioo (-1 : ℝ) 1 ×ˢ U))
    (hU : IsOpen U) (hzero : ∀ x ∈ U, F (0, x) = x)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) :
    spatialDerivative F (0, x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
  rw [spatialDerivative_eq_fderiv F 0 x
    ((contDiffAt_deformation hF hU (by norm_num) hx).differentiableAt (by norm_num))]
  have he : (fun y ↦ F (0, y)) =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hzero y hy
  rw [he.fderiv_eq, fderiv_id]

theorem deformationJacobian_eq_tangentialJacobian
    (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N)))
    (hF : DifferentiableAt ℝ F (t, x)) :
    deformationJacobian F (t, (x, S)) = tangentialJacobian (fun y ↦ F (t, y)) (x, S) := by
  change linearTangentialJacobian S (spatialDerivative F (t, x)) = _
  rw [spatialDerivative_eq_fderiv F t x hF, linearTangentialJacobian_fderiv]

private def parametrizedJacobian
    (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p : ℝ × (EuclideanSpace ℝ (Fin N) ×
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))) : ℝ :=
  Real.sqrt (gramProjection (spatialDerivative F (p.1, p.2.1)) p.2.2).toLinearMap.det

private theorem parametrizedJacobian_apply
    (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N))) :
    parametrizedJacobian F (t, (x, S.starProjection)) = deformationJacobian F (t, (x, S)) := by
  change Real.sqrt (gramProjection (spatialDerivative F (t, x)) S.starProjection).toLinearMap.det =
    linearTangentialJacobian S (spatialDerivative F (t, x))
  exact (normDet_comp_subtype_eq_sqrt_det_gramProjection S.toSubmodule
    (spatialDerivative F (t, x))).symm

private theorem contDiffAt_parametrizedJacobian
    (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N)))
    (hF : ContDiffAt ℝ 2 F (0, x))
    (hzero : spatialDerivative F (0, x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) :
    ContDiffAt ℝ 1 (parametrizedJacobian F) (0, (x, S.starProjection)) := by
  have hd : ContDiffAt ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin N) =>
      spatialDerivative F (p.1, p.2)) (0, x) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const)
  have hproj : ContDiffAt ℝ 1 (fun p : ℝ × (EuclideanSpace ℝ (Fin N) ×
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) =>
      (p.1, p.2.1)) (0, (x, S.starProjection)) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
  have hd' : ContDiffAt ℝ 1 (fun p : ℝ × (EuclideanSpace ℝ (Fin N) ×
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) =>
      spatialDerivative F (p.1, p.2.1)) (0, (x, S.starProjection)) :=
    hd.fun_comp (0, (x, S.starProjection)) hproj
  have hpair : ContDiffAt ℝ 1 (fun p : ℝ × (EuclideanSpace ℝ (Fin N) ×
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) =>
      (spatialDerivative F (p.1, p.2.1), p.2.2)) (0, (x, S.starProjection)) :=
    hd'.prodMk (contDiff_snd.comp contDiff_snd).contDiffAt
  have hdet : (gramProjection (spatialDerivative F (0, x)) S.starProjection).toLinearMap.det ≠ 0 := by
    change (gramProjection (spatialDerivative F (0, x))
      S.toSubmodule.starProjection).toLinearMap.det ≠ 0
    rw [← normDet_comp_subtype_sq_eq_det_gramProjection]
    rw [hzero]
    change (LinearMap.normDet (S.toSubmodule.subtype)) ^ 2 ≠ 0
    rw [LinearMap.normDet_subtype]
    norm_num
  have hsq := contDiffAt_sqrt_det_gramProjection (A₀ := spatialDerivative F (0, x))
    (π₀ := S.starProjection) hdet
  have hcomp := hsq.fun_comp (0, (x, S.starProjection)) hpair
  change ContDiffAt ℝ 1 (fun p : ℝ × (EuclideanSpace ℝ (Fin N) ×
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) =>
      Real.sqrt (gramProjection (spatialDerivative F (p.1, p.2.1)) p.2.2).toLinearMap.det)
    (0, (x, S.starProjection))
  simpa only [Function.comp_apply, parametrizedJacobian] using hcomp

theorem hasDerivAt_integral_tangentialJacobian_family
    (V : Varifold n U) (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hF : ContDiffOn ℝ 2 F (Ioo (-1 : ℝ) 1 ×ˢ U))
    (hzero : ∀ x ∈ U, F (0, x) = x)
    (K : Set (EuclideanSpace ℝ (Fin N))) (hK : IsCompact K) (hKU : K ⊆ U) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ z in K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
        tangentialJacobian (fun y ↦ F (t, y)) (z.1, z.2) ∂V.toMeasure)
      (∫ z in K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
        tangentialDivergence (initialVelocity F) z.1 z.2 ∂V.toMeasure) 0 := by
  let C := K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
  let e : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) →
      EuclideanSpace ℝ (Fin N) ×
        (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun z ↦ (z.1, z.2.starProjection)
  have he : Continuous e :=
    continuous_fst.prodMk (Grassmannian.continuous_starProjection.comp continuous_snd)
  have hC : IsCompact C := hK.prod isCompact_univ
  have hg (z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))
      (hz : z ∈ C) :
      ContDiffAt ℝ 1 (parametrizedJacobian F) (0, e z) :=
    contDiffAt_parametrizedJacobian F z.1 z.2
      (contDiffAt_deformation hF V.isOpen_domain (by norm_num) (hKU hz.1))
      (spatialDerivative_zero hF V.isOpen_domain hzero (hKU hz.1))
  have hd := hasDerivAt_integral_of_contDiffAt_on_compact
    V.toMeasure C hC (V.finite_on_compact K hK hKU) e he (parametrizedJacobian F) hg
  have hcoeff : (∫ z in C, fderiv ℝ (parametrizedJacobian F) (0, e z) (1, 0) ∂V.toMeasure) =
      ∫ z in C, tangentialDivergence (initialVelocity F) z.1 z.2 ∂V.toMeasure := by
    apply setIntegral_congr_fun hC.measurableSet
    intro z hz
    have hh := ((hg z hz).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (e z)))
    have hgoal : HasDerivAt (fun t : ℝ => parametrizedJacobian F (t, e z))
        (tangentialDivergence (initialVelocity F) z.1 z.2) 0 := by
      have hfun : (fun t : ℝ => parametrizedJacobian F (t, e z)) =
          (fun t => linearTangentialJacobian z.2 (spatialDerivative F (t, z.1))) := by
        funext t
        exact parametrizedJacobian_apply F t z.1 z.2
      rw [hfun]
      exact hasDerivAt_linearTangentialJacobian F z.1 z.2
        (contDiffAt_deformation hF V.isOpen_domain (by norm_num) (hKU hz.1))
        (spatialDerivative_zero hF V.isOpen_domain hzero (hKU hz.1))
    exact hh.unique hgoal
  apply (hd.congr_deriv hcoeff).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with t ht
  apply setIntegral_congr_fun hC.measurableSet
  intro z hz
  exact (Eq.trans (parametrizedJacobian_apply F t z.1 z.2)
    (deformationJacobian_eq_tangentialJacobian F t z.1 z.2
      ((contDiffAt_deformation hF V.isOpen_domain ht (hKU hz.1)).differentiableAt
        (by norm_num)))).symm

theorem initialVelocity_eq_zero_of_fixed
    {F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiffOn ℝ 2 F (Ioo (-1 : ℝ) 1 ×ˢ U))
    (hU : IsOpen U) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hfix : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ U, x ∉ K → F (t, x) = x)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) (hxK : x ∉ K) : initialVelocity F x = 0 := by
  rw [initialVelocity_eq_deriv F x
    ((contDiffAt_deformation hF hU (by norm_num) hx).differentiableAt (by norm_num))]
  have he : (fun t ↦ F (t, x)) =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ x) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hfix t ht x hx hxK
  rw [he.deriv_eq, deriv_const]

theorem tangentialDivergence_initialVelocity_eq_zero_of_fixed
    {F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiffOn ℝ 2 F (Ioo (-1 : ℝ) 1 ×ˢ U))
    (hU : IsOpen U) {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsClosed K)
    (hfix : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ U, x ∉ K → F (t, x) = x)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) (hxK : x ∉ K)
    (S : Grassmannian n (EuclideanSpace ℝ (Fin N))) :
    tangentialDivergence (initialVelocity F) x S = 0 := by
  have he : initialVelocity F =ᶠ[𝓝 x] (fun _ ↦ (0 : EuclideanSpace ℝ (Fin N))) := by
    filter_upwards [(hU.sdiff hK).mem_nhds ⟨hx, hxK⟩] with y hy
    exact initialVelocity_eq_zero_of_fixed hF hU hfix hy.1 hy.2
  have hd : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : EuclideanSpace ℝ (Fin N))) x =
      0 := fderiv_const_apply (0 : EuclideanSpace ℝ (Fin N))
  simp only [tangentialDivergence, he.fderiv_eq, hd, ContinuousLinearMap.toLinearMap_zero,
    LinearMap.zero_comp, map_zero]

theorem setIntegral_tangentialDivergence_eq_firstVariation_of_fixed
    (V : Varifold n U) (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hF : ContDiffOn ℝ 2 F (Ioo (-1 : ℝ) 1 ×ˢ U))
    (K : Set (EuclideanSpace ℝ (Fin N))) (hK : IsClosed K)
    (hfix : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ U, x ∉ K → F (t, x) = x) :
    ∫ z in K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
      tangentialDivergence (initialVelocity F) z.1 z.2 ∂V.toMeasure =
      V.firstVariation (initialVelocity F) := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [V.ae_mem_domain] with z hz hnot
  exact tangentialDivergence_initialVelocity_eq_zero_of_fixed hF V.isOpen_domain hK hfix
    hz.1 (fun h ↦ hnot ⟨h, mem_univ _⟩) z.2

theorem imageMap_preimage_cylinder_ae_of_fixed
    (V : Varifold n U) {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hfU : MapsTo f U U) (hinj : InjOn f U)
    (hfix : ∀ x ∈ U, x ∉ K → f x = x) :
    imageMap (n := n) f ⁻¹' (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) =ᵐ[V.toMeasure]
      K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
  filter_upwards [V.ae_mem_domain] with z hz
  apply propext
  change (f z.1 ∈ K ∧ True) ↔ (z.1 ∈ K ∧ True)
  simp only [and_true]
  constructor
  · intro hf
    by_contra hx
    exact hx ((hfix z.1 hz.1 hx) ▸ hf)
  · intro hx
    by_contra hf
    have heq : z.1 = f z.1 :=
      hinj hz.1 (hfU hz.1) (hfix (f z.1) (hfU hz.1) hf).symm
    exact hf (heq ▸ hx)

theorem pushforwardMeasure_cylinder_toReal_eq_integral_of_fixed
    (V : Varifold n U) {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffOn ℝ 1 f U) {K : Set (EuclideanSpace ℝ (Fin N))} (hK : MeasurableSet K)
    (hfU : MapsTo f U U) (hinj : InjOn f U)
    (hfix : ∀ x ∈ U, x ∉ K → f x = x) :
    (V.pushforwardMeasure f (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))).toReal =
      ∫ z in K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
        tangentialJacobian f (z.1, z.2) ∂V.toMeasure := by
  rw [V.pushforwardMeasure_apply_of_contDiffOn hf (hK.prod MeasurableSet.univ),
    setLIntegral_congr (V.imageMap_preimage_cylinder_ae_of_fixed hfU hinj hfix)]
  exact (integral_eq_lintegral_of_nonneg_ae
    (f := fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
      tangentialJacobian f (z.1, z.2))
    (Eventually.of_forall fun z ↦ tangentialJacobian_nonneg f (z.1, z.2))
    (V.aestronglyMeasurable_tangentialJacobian hf).restrict).symm

theorem isProperMap_on_support_of_fixed
    (V : Varifold n U) {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ContinuousOn f U) {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKU : K ⊆ U)
    (hfU : MapsTo f U U) (hfix : ∀ x ∈ U, x ∉ K → f x = x) :
    IsProperMap (fun x : ↥(V.weight.support ∩ U) ↦ (⟨f x, hfU x.2.2⟩ : U)) := by
  let g : ↥(V.weight.support ∩ U) → U := fun x ↦ ⟨f x, hfU x.2.2⟩
  have hc : Continuous g :=
    ((continuousOn_iff_continuous_domRestrict.mp hf).comp
      (continuous_subtype_val.subtype_mk (fun x ↦ x.2.2))).subtype_mk _
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hc, ?_⟩
  intro A hA
  let B := (K ∪ (Subtype.val : U → EuclideanSpace ℝ (Fin N)) '' A) ∩ V.weight.support
  have hB : IsCompact B := (hK.union (hA.image continuous_subtype_val)).inter_right
    V.weight.isClosed_support
  have hBU : B ⊆ V.weight.support ∩ U := by
    rintro x ⟨hx, hs⟩
    refine ⟨hs, ?_⟩
    rcases hx with hx | ⟨y, _, rfl⟩
    · exact hKU hx
    · exact y.2
  have hB' : IsCompact ((Subtype.val : ↥(V.weight.support ∩ U) → EuclideanSpace ℝ (Fin N)) ⁻¹' B) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hB (by simpa using hBU)
  apply hB'.of_isClosed_subset (hA.isClosed.preimage hc)
  intro x hx
  refine ⟨?_, x.2.1⟩
  by_cases hxK : x.1 ∈ K
  · exact Or.inl hxK
  · exact Or.inr ⟨g x, hx, hfix x x.2.2 hxK⟩

theorem pushforwardMeasure_cylinder_ne_top_of_fixed
    (V : Varifold n U) {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffOn ℝ 1 f U) {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKU : K ⊆ U)
    (hfU : MapsTo f U U) (hfix : ∀ x ∈ U, x ∉ K → f x = x) :
    V.pushforwardMeasure f (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≠ ∞ :=
  V.pushforwardMeasure_finite_on_compact hf hfU
    (V.isProperMap_on_support_of_fixed hf.continuousOn hK hKU hfU hfix) K hK hKU

theorem hasDerivAt_mass_pushforward_of_deformation
    (V : Varifold n U) (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hF : ContDiffOn ℝ 2 F (Ioo (-1 : ℝ) 1 ×ˢ U))
    (hzero : ∀ x ∈ U, F (0, x) = x)
    (K : Set (EuclideanSpace ℝ (Fin N))) (hK : IsCompact K) (hKU : K ⊆ U)
    (hfU : ∀ t ∈ Ioo (-1 : ℝ) 1, MapsTo (fun x ↦ F (t, x)) U U)
    (hinj : ∀ t ∈ Ioo (-1 : ℝ) 1, InjOn (fun x ↦ F (t, x)) U)
    (hfix : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ U, x ∉ K → F (t, x) = x) :
    HasDerivAt
      (fun t : ℝ ↦ (V.pushforwardMeasure (fun x ↦ F (t, x))
        (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))).toReal)
      (V.firstVariation (initialVelocity F)) 0 := by
  have hd := V.hasDerivAt_integral_tangentialJacobian_family F hF hzero K hK hKU
  rw [V.setIntegral_tangentialDivergence_eq_firstVariation_of_fixed F hF K hK.isClosed hfix] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with t ht
  exact V.pushforwardMeasure_cylinder_toReal_eq_integral_of_fixed
    (contDiffOn_deformation_slice hF ht) hK.measurableSet (hfU t ht) (hinj t ht) (hfix t ht)

theorem firstVariation_congr_on
    (V : Varifold n U) {X Y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hXY : EqOn X Y U) : V.firstVariation X = V.firstVariation Y := by
  apply integral_congr_ae
  filter_upwards [V.ae_mem_domain] with z hz
  have he : X =ᶠ[𝓝 z.1] Y := by
    filter_upwards [V.isOpen_domain.mem_nhds hz.1] with x hx
    exact hXY hx
  simp only [tangentialDivergence, he.fderiv_eq]

theorem hasDerivAt_mass_pushforward_of_velocity
    (V : Varifold n U) (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hF : ContDiffOn ℝ 2 F (Ioo (-1 : ℝ) 1 ×ˢ U))
    (hzero : ∀ x ∈ U, F (0, x) = x)
    (K : Set (EuclideanSpace ℝ (Fin N))) (hK : IsCompact K) (hKU : K ⊆ U)
    (hfU : ∀ t ∈ Ioo (-1 : ℝ) 1, MapsTo (fun x ↦ F (t, x)) U U)
    (hinj : ∀ t ∈ Ioo (-1 : ℝ) 1, InjOn (fun x ↦ F (t, x)) U)
    (hfix : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ U, x ∉ K → F (t, x) = x)
    (X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hvelocity : ∀ x ∈ U, deriv (fun t ↦ F (t, x)) 0 = X x) :
    HasDerivAt
      (fun t : ℝ ↦ (V.pushforwardMeasure (fun x ↦ F (t, x))
        (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))).toReal)
      (V.firstVariation X) 0 := by
  have hX : V.firstVariation (initialVelocity F) = V.firstVariation X := by
    apply V.firstVariation_congr_on
    intro x hx
    rw [initialVelocity_eq_deriv F x
      ((contDiffAt_deformation hF V.isOpen_domain (by norm_num) hx).differentiableAt
        (by norm_num))]
    exact hvelocity x hx
  rw [← hX]
  exact V.hasDerivAt_mass_pushforward_of_deformation F hF hzero K hK hKU hfU hinj hfix

end
end Varifold

end DifferentialGeometry.Analysis.GeometricMeasure
