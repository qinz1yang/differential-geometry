/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
-/
module

public import DifferentialGeometry.Geometry.Metric.Comparison.CurveEnergy
public import DifferentialGeometry.Geometry.Metric.Distance.Ball

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ENNReal Manifold ContDiff Topology
open DifferentialGeometry

namespace DifferentialGeometry
namespace Geometry
namespace Metric

open DifferentialGeometry.Geometry.Metric.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem curveEnergy_nonneg (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) :
    0 ≤ curveEnergy (I := I) g γ a b := by
  apply intervalIntegral.integral_nonneg hab
  intro t _ht
  let v := mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
  rcases eq_or_ne v 0 with hv | hv
  · simp only [v, hv, map_zero]
    exact le_rfl
  · exact (g.pos (γ t) v hv).le

theorem riemannianEDistOf_toReal_sq_le_curveEnergy
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hE : IntegrableOn (fun t =>
      g.inner (γ t)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) (Icc a b)) :
    (riemannianEDistOf (I := I) g (γ a) (γ b)).toReal ^ 2 ≤
      (b - a) * curveEnergy (I := I) g γ a b := by
  have hENN := edistOf_le_energy (I := I) g hab hγ hE
  have hright : ENNReal.ofReal
      (Real.sqrt (b - a) * Real.sqrt (curveEnergy (I := I) g γ a b)) ≠
        (⊤ : ℝ≥0∞) :=
    ENNReal.ofReal_ne_top
  have hleft : riemannianEDistOf (I := I) g (γ a) (γ b) ≠
      (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top hright hENN
  have hreal := (ENNReal.toReal_le_toReal hleft hright).2 hENN
  have hlen : 0 ≤ b - a := sub_nonneg.mpr hab
  have henergy : 0 ≤ curveEnergy (I := I) g γ a b :=
    curveEnergy_nonneg (I := I) g hab
  rw [ENNReal.toReal_ofReal
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hreal
  have hsquare :=
    (sq_le_sq₀ ENNReal.toReal_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hreal
  calc
    (riemannianEDistOf (I := I) g (γ a) (γ b)).toReal ^ 2 ≤
        (Real.sqrt (b - a) *
          Real.sqrt (curveEnergy (I := I) g γ a b)) ^ 2 := hsquare
    _ = (b - a) * curveEnergy (I := I) g γ a b := by
      rw [mul_pow, Real.sq_sqrt hlen, Real.sq_sqrt henergy]

theorem arcLength_sq_le_curveEnergy (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hE : IntegrableOn (fun t => g.inner (γ t)
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) (Icc a b)) :
    Comparison.Variation.Curve.arcLength (I := I) g γ a b ^ 2 ≤ (b - a) * curveEnergy (I := I) g γ a b := by
  have h := arcLength_le_energy g hab hE
  have hs := (sq_le_sq₀ (show 0 ≤ Comparison.Variation.Curve.arcLength (I := I) g γ a b from
      intervalIntegral.integral_nonneg hab (fun _ _ => Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr h
  simpa only [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab),
    Real.sq_sqrt (curveEnergy_nonneg g hab)] using hs

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem riemannianEDistOf_toReal_le_arcLength (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    (riemannianEDistOf (I := I) g (γ a) (γ b)).toReal ≤ Comparison.Variation.Curve.arcLength (I := I) g γ a b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hbound := Comparison.Variation.Curve.riemannianEDist_le_arcLength (I := I) g hab hγ
    (fun t _ => TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g (γ t)
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1))
  have hfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hreal := (ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).mpr hbound
  simpa only [riemannianEDistOf, ENNReal.toReal_ofReal
    (show 0 ≤ Comparison.Variation.Curve.arcLength (I := I) g γ a b from
      intervalIntegral.integral_nonneg hab (fun _ _ => Real.sqrt_nonneg _))] using hreal

end Metric
end Geometry
end DifferentialGeometry

end

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem riemannianEDistOf_toReal_sq_le_curveEnergy_of_mem_Icc
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a b s t : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (riemannianEDistOf g (γ s) (γ t)).toReal ^ 2 ≤ (b - a) * Comparison.curveEnergy g γ a b := by
  have hE := Comparison.integrableOn_inner_mfderiv_self_of_contMDiffOn g hγ
  have hordered (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      (riemannianEDistOf g (γ u) (γ v)).toReal ^ 2 ≤ (b - a) * Comparison.curveEnergy g γ a b := by
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    have hd := riemannianEDistOf_toReal_sq_le_curveEnergy g huv (hγ.mono hsub) (hE.mono_set hsub)
    have hmono := Comparison.curveEnergy_mono g hu.1 huv hv.2 hE
    exact hd.trans ((mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr huv)).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1, hv.2]) (curveEnergy_nonneg g (hu.1.trans hu.2))))
  rcases le_total s t with hst | hts
  · exact hordered s t hs ht hst
  · rw [riemannianEDistOf_comm g (γ s) (γ t)]
    exact hordered t s ht hs hts

theorem riemannianEDistOf_ne_top_of_mem_Icc
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a b s t : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    riemannianEDistOf g (γ s) (γ t) ≠ ⊤ := by
  have hE := Comparison.integrableOn_inner_mfderiv_self_of_contMDiffOn g hγ
  have hordered (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      riemannianEDistOf g (γ u) (γ v) ≠ ⊤ := by
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (Comparison.edistOf_le_energy g huv (hγ.mono hsub) (hE.mono_set hsub))
  rcases le_total s t with hst | hts
  · exact hordered s t hs ht hst
  · rw [riemannianEDistOf_comm g (γ s) (γ t)]
    exact hordered t s ht hs hts

theorem sq_le_curveEnergy_of_not_mapsTo_of_ball_subset
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a b t r : ℝ} {U : Set M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (ht : t ∈ Icc a b) (hr : 0 ≤ r)
    (hball : riemannianBallOf g (γ t) r ⊆ U)
    (hexit : ¬ MapsTo γ (Icc a b) U) :
    r ^ 2 ≤ (b - a) * Comparison.curveEnergy g γ a b := by
  obtain ⟨s, hs, hsU⟩ : ∃ s ∈ Icc a b, γ s ∉ U := by
    simpa only [MapsTo, not_forall, exists_prop] using hexit
  have hfar : ENNReal.ofReal r ≤ riemannianEDistOf g (γ t) (γ s) := by
    apply le_of_not_gt
    intro hlt
    exact hsU (hball hlt)
  have hreal : r ≤ (riemannianEDistOf g (γ t) (γ s)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (riemannianEDistOf_ne_top_of_mem_Icc g hγ ht hs)).mp hfar
  exact (pow_le_pow_left₀ hr hreal 2).trans
    (riemannianEDistOf_toReal_sq_le_curveEnergy_of_mem_Icc g hγ ht hs)

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Metric

open _root_.Bundle MeasureTheory Set
open scoped Manifold ContDiff _root_.Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem continuousOn_mul_scalar_add_speedSq_of_isOpen
    (g : ℝ → SmoothRiemannianMetric I M) (R : ℝ → M → ℝ) (γ : ℝ → M)
    {s : Set ℝ} (hs : IsOpen s)
    (hG : Continuous (DifferentialGeometry.metricTimeBundleQuad g s))
    (hR : ContinuousOn (fun q : ℝ × M => R q.1 q.2) (s ×ˢ univ))
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s)
    (w : ℝ → ℝ) (hw : ContinuousOn w s) :
    ContinuousOn (fun t => w t * (R t (γ t) +
      (g t).inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ t 1))) s := by
  have hunit : Continuous (fun tau : ℝ =>
      (⟨tau, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hvelWithin : ContinuousOn
      (fun tau : ℝ => tangentMapWithin 𝓘(ℝ, ℝ) I γ s
        (⟨tau, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) s :=
    (hγ.continuousOn_tangentMapWithin le_rfl hs.uniqueMDiffOn).comp
      hunit.continuousOn (fun _ htau => htau)
  have hvelOn : ContinuousOn
      (fun tau : ℝ => tangentMap 𝓘(ℝ, ℝ) I γ
        (⟨tau, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) s := by
    refine hvelWithin.congr ?_
    intro tau htau
    simp only [tangentMapWithin, tangentMap, mfderivWithin_of_isOpen hs htau]
  let timeLift : s → {t : ℝ // t ∈ s} := fun tau => ⟨tau.1, tau.2⟩
  let velocityLift : s → TangentBundle I M := fun tau =>
    tangentMap 𝓘(ℝ, ℝ) I γ
      (⟨tau.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
  have htime : Continuous timeLift := continuous_subtype_val.subtype_mk _
  have hvel : Continuous velocityLift :=
    continuousOn_iff_continuous_domRestrict.mp hvelOn
  have hspeed : ContinuousOn (fun tau =>
      (g tau).inner (γ tau) (mfderiv 𝓘(ℝ, ℝ) I γ tau 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ tau 1)) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hG.comp (htime.prodMk hvel) using 1
    funext tau
    rfl
  have hpair : ContinuousOn (fun tau : ℝ => (tau, γ tau)) s :=
    continuousOn_id.prodMk hγ.continuousOn
  have hmaps : MapsTo (fun tau : ℝ => (tau, γ tau)) s (s ×ˢ univ) :=
    fun _ htau => ⟨htau, mem_univ _⟩
  have hscalar : ContinuousOn (fun tau => R tau (γ tau)) s := by
    simpa only [Function.comp_def] using hR.comp hpair hmaps
  exact hw.mul (hscalar.add hspeed)

omit [FiniteDimensional ℝ E] in
theorem integrableOn_mul_scalar_add_speedSq_of_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (R : ℝ → M → ℝ) (γ : ℝ → M)
    {a b : ℝ}
    (hG : Continuous (DifferentialGeometry.metricTimeBundleQuad g (Icc a b)))
    (hR : ContinuousOn (fun q : ℝ × M => R q.1 q.2) (Icc a b ×ˢ univ))
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc a b)) :
    IntegrableOn (fun t => w t * (R t (γ t) +
      (g t).inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ t 1))) (Icc a b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · let v (t : ℝ) : TangentSpace I (γ t) :=
      mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t 1
    have hunit : Continuous (fun t : ℝ =>
        (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have hv : ContinuousOn (fun t => TotalSpace.mk' E (γ t) (v t)) (Icc a b) :=
      (hγ.continuousOn_tangentMapWithin le_rfl
        (uniqueDiffOn_Icc hab).uniqueMDiffOn).comp hunit.continuousOn (fun _ ht => ht)
    let timeLift : Icc a b → {t : ℝ // t ∈ Icc a b} := fun t => ⟨t.1, t.2⟩
    let velocityLift : Icc a b → TangentBundle I M :=
      fun t => TotalSpace.mk' E (γ t.val) (v t.val)
    have htime : Continuous timeLift := continuous_subtype_val.subtype_mk _
    have hvel : Continuous velocityLift := hv.domRestrict
    have hkin : ContinuousOn (fun t => (g t).inner (γ t) (v t) (v t)) (Icc a b) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert hG.comp (htime.prodMk hvel) using 1
      funext t
      rfl
    have hpair : ContinuousOn (fun t : ℝ => (t, γ t)) (Icc a b) :=
      continuousOn_id.prodMk hγ.continuousOn
    have hmaps : MapsTo (fun t : ℝ => (t, γ t)) (Icc a b) (Icc a b ×ˢ univ) :=
      fun _ ht => ⟨ht, mem_univ _⟩
    have hscalar : ContinuousOn (fun t => R t (γ t)) (Icc a b) := by
      simpa only [Function.comp_def] using hR.comp hpair hmaps
    apply (hw.mul (hscalar.add hkin)).integrableOn_compact isCompact_Icc |>.congr
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [Pi.mul_apply, Pi.add_apply, v]
    rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  · rw [Icc_self]
    exact IntegrableOn.of_measure_zero (measure_singleton a)
  · simp [Icc_eq_empty_of_lt hba]

end DifferentialGeometry.Geometry.Metric
