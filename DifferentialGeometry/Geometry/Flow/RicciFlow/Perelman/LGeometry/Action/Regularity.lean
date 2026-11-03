module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Defs
public import DifferentialGeometry.Geometry.Metric.CurveEnergy

@[expose] public section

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
  let g : ℝ → SmoothRiemannianMetric I M := fun tau => S.base.metric (T - tau)
  let R : ℝ → M → ℝ := fun tau x => S.scalar (T - tau) x
  have hquad0 : Continuous (metricTimeBundleQuad S.family.metric D.carrier) :=
    metricTimeBundleQuad_cont_of_metricFamilySmoothOn S.family.metric hG
      (K := D.carrier) Subset.rfl
  have hquad : Continuous (metricTimeBundleQuad g s) := by
    let timeLift : s → {t : ℝ // t ∈ D.carrier} :=
      fun tau => ⟨T - tau.1, hback tau.2⟩
    let input : s × TangentBundle I M →
        {t : ℝ // t ∈ D.carrier} × TangentBundle I M :=
      fun q => (timeLift q.1, q.2)
    have htime : Continuous timeLift :=
      (continuous_const.sub continuous_subtype_val).subtype_mk _
    have hinput : Continuous input := (htime.comp continuous_fst).prodMk continuous_snd
    convert hquad0.comp hinput using 1
    funext q
    rfl
  have hR' : ContinuousOn (fun q : ℝ × M => R q.1 q.2) (s ×ˢ univ) := by
    have hpair : ContinuousOn (fun q : ℝ × M => (T - q.1, q.2)) (s ×ˢ univ) :=
      ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    have hmaps : MapsTo (fun q : ℝ × M => (T - q.1, q.2)) (s ×ˢ univ)
        (D.carrier ×ˢ univ) := fun q hq => ⟨hback hq.1, mem_univ _⟩
    simpa only [R, Function.comp_def] using hR.comp hpair hmaps
  have h := DifferentialGeometry.Geometry.Metric.continuousOn_mul_scalar_add_speedSq_of_isOpen
    (g := g) (R := R) (γ := gamma) (s := s) hs hquad hR' hgamma
    (w := Real.sqrt) (hw := Real.continuous_sqrt.continuousOn)
  change ContinuousOn (fun t => Real.sqrt t *
    (S.scalar (T - t) (gamma t) +
      (S.base.metric (T - t)).inner (gamma t)
        (mfderiv 𝓘(ℝ, ℝ) I gamma t 1) (mfderiv 𝓘(ℝ, ℝ) I gamma t 1))) s
  exact h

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
  have hquad : Continuous (metricTimeBundleQuad S.family.metric (Icc a b)) :=
    metricTimeBundleQuad_cont_of_metricFamilySmoothOn S.family.metric hG
      (K := Icc a b) hcarrier
  have hR' : ContinuousOn (fun q : ℝ × M => S.scalar q.1 q.2) (Icc a b ×ˢ univ) :=
    hR.mono (Set.prod_mono hcarrier (Set.subset_univ _))
  have h := DifferentialGeometry.Geometry.Metric.integrableOn_mul_scalar_add_speedSq_of_contMDiffOn
    (g := S.base.metric) (R := S.scalar) (γ := gamma) (a := a) (b := b)
    (hG := by simpa only [SolutionOn.family_metric] using hquad) hR' hgamma weight hweight
  change IntegrableOn (fun t => weight t *
    (S.scalar t (gamma t) + (S.base.metric t).inner (gamma t)
      (mfderiv 𝓘(ℝ, ℝ) I gamma t 1) (mfderiv 𝓘(ℝ, ℝ) I gamma t 1))) (Icc a b)
  exact h

end DifferentialGeometry.RicciFlow.Perelman
