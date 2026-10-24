import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Defs
import DifferentialGeometry.Geometry.Metric.Defs

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman

open Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {D : RealTimeInterval}

theorem continuousOn_lDensity
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (gamma : ℝ → M) {s : Set ℝ}
    (hs : IsOpen s) (hG : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hR : ContinuousOn (fun q : ℝ × M => S.scalar q.1 q.2) (D.carrier ×ˢ univ))
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma s)
    (hback : MapsTo (fun tau : ℝ => T - tau) s D.carrier) :
    ContinuousOn (lDensity S T gamma) s := by
  have hunit : Continuous (fun tau : ℝ =>
      (⟨tau, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hvelWithin : ContinuousOn
      (fun tau : ℝ => tangentMapWithin 𝓘(ℝ, ℝ) I gamma s
        (⟨tau, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) s :=
    (hgamma.continuousOn_tangentMapWithin le_rfl hs.uniqueMDiffOn).comp
      hunit.continuousOn (fun _ htau => htau)
  have hvelOn : ContinuousOn
      (fun tau : ℝ => tangentMap 𝓘(ℝ, ℝ) I gamma
        (⟨tau, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) s := by
    refine hvelWithin.congr ?_
    intro tau htau
    simp only [tangentMapWithin, tangentMap, mfderivWithin_of_isOpen hs htau]
  let timeLift : s → D.carrier := fun tau => ⟨T - tau.1, hback tau.2⟩
  let velocityLift : s → TangentBundle I M := fun tau =>
    tangentMap 𝓘(ℝ, ℝ) I gamma
      (⟨tau.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
  have htime : Continuous timeLift :=
    (continuous_const.sub continuous_subtype_val).subtype_mk _
  have hvel : Continuous velocityLift :=
    continuousOn_iff_continuous_domRestrict.mp hvelOn
  have hquad := metricTimeBundleQuad_cont_of_metricFamilySmoothOn
    S.family.metric hG (K := D.carrier) Subset.rfl
  have hspeed : ContinuousOn (lSpeedSq S T gamma) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (hquad.comp (htime.prodMk hvel)).congr
    intro tau
    rfl
  have hpair : ContinuousOn (fun tau : ℝ => (T - tau, gamma tau)) s :=
    (continuous_const.sub continuous_id).continuousOn.prodMk hgamma.continuousOn
  have hmaps : MapsTo (fun tau : ℝ => (T - tau, gamma tau)) s (D.carrier ×ˢ univ) :=
    fun _ htau => ⟨hback htau, mem_univ _⟩
  have hscalar : ContinuousOn (fun tau : ℝ => S.scalar (T - tau) (gamma tau)) s := by
    simpa only [Function.comp_def] using hR.comp hpair hmaps
  change ContinuousOn (fun tau : ℝ =>
    Real.sqrt tau * (S.scalar (T - tau) (gamma tau) + lSpeedSq S T gamma tau)) s
  exact Real.continuous_sqrt.continuousOn.mul (hscalar.add hspeed)

theorem aestronglyMeasurable_lDensity
    (S : SolutionOn (I := I) (M := M) D) (T a b : ℝ) (gamma : ℝ → M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hR : ContinuousOn (fun q : ℝ × M => S.scalar q.1 q.2) (D.carrier ×ˢ univ))
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Ioo a b))
    (hback : MapsTo (fun tau : ℝ => T - tau) (Ioo a b) D.carrier) :
    AEStronglyMeasurable (lDensity S T gamma) (volume.restrict (Ioc a b)) := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact (continuousOn_lDensity S T gamma isOpen_Ioo hG hR hgamma hback).aestronglyMeasurable
    measurableSet_Ioo

theorem integrableOn_mul_scalar_add_speedSq_of_contMDiffOn
    (S : SolutionOn (I := I) (M := M) D) (gamma : ℝ → M) {a b : ℝ}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hR : ContinuousOn (fun q : ℝ × M => S.scalar q.1 q.2) (D.carrier ×ˢ univ))
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc a b))
    (hcarrier : Icc a b ⊆ D.carrier) (weight : ℝ → ℝ)
    (hweight : ContinuousOn weight (Icc a b)) :
    IntegrableOn (fun t => weight t *
      (S.scalar t (gamma t) + (S.base.metric t).inner (gamma t)
        (lVelocity gamma t) (lVelocity gamma t))) (Icc a b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · let v (t : ℝ) : TangentSpace I (gamma t) :=
      mfderivWithin 𝓘(ℝ, ℝ) I gamma (Icc a b) t (1 : ℝ)
    have hunit : Continuous (fun t : ℝ =>
        (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have hv : ContinuousOn (fun t => TotalSpace.mk' E (gamma t) (v t)) (Icc a b) :=
      (hgamma.continuousOn_tangentMapWithin le_rfl
        (uniqueDiffOn_Icc hab).uniqueMDiffOn).comp hunit.continuousOn (fun _ ht => ht)
    let timeLift : Icc a b → D.carrier := fun t => ⟨t.val, hcarrier t.property⟩
    let velocityLift : Icc a b → TangentBundle I M :=
      fun t => TotalSpace.mk' E (gamma t.val) (v t.val)
    have htime : Continuous timeLift := continuous_subtype_val.subtype_mk _
    have hvel : Continuous velocityLift := hv.domRestrict
    have hquad := metricTimeBundleQuad_cont_of_metricFamilySmoothOn
      S.family.metric hG (K := D.carrier) Subset.rfl
    have hkin : ContinuousOn (fun t => (S.base.metric t).inner (gamma t) (v t) (v t))
        (Icc a b) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hquad.comp (htime.prodMk hvel)
    have hpair : ContinuousOn (fun t : ℝ => (t, gamma t)) (Icc a b) :=
      continuousOn_id.prodMk hgamma.continuousOn
    have hmaps : MapsTo (fun t : ℝ => (t, gamma t)) (Icc a b) (D.carrier ×ˢ univ) :=
      fun _ ht => ⟨hcarrier ht, mem_univ _⟩
    have hscalar : ContinuousOn (fun t => S.scalar t (gamma t)) (Icc a b) := by
      simpa only [Function.comp_def] using hR.comp hpair hmaps
    apply (hweight.mul (hscalar.add hkin)).integrableOn_compact isCompact_Icc |>.congr
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [Pi.mul_apply, Pi.add_apply, v, lVelocity]
    rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  · rw [Icc_self]
    exact IntegrableOn.of_measure_zero (measure_singleton a)
  · simp [Icc_eq_empty_of_lt hba]

end DifferentialGeometry.RicciFlow.Perelman
