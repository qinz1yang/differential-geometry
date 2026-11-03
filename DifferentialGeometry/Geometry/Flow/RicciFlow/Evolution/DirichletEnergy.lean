module

public import DifferentialGeometry.Analysis.Integration.Measure.Family.LocalVariation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.DifferentialOperator
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
public import DifferentialGeometry.Geometry.Metric.Variation.GradientNorm

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem hasDerivAt_integral_normGradSqFun_of_ricciFlow
    (S : DifferentialGeometry.RicciFlow.SolutionOn (I := I) (M := M) D)
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn S)
    {u : ℝ → M → ℝ} {ut : M → ℝ} {t : ℝ} (ht : t ∈ D.regular)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hut : ContMDiff I 𝓘(ℝ, ℝ) ∞ ut)
    (htime : ∀ x, HasDerivAt (fun s => u s x) (ut x) t) :
    HasDerivAt
      (fun s => ∫ x, normGradSqFun (I := I) (S.family.metric s) (u s) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric s)))
      (∫ x, 2 * (S.family.metric t).inner x
          (gradientFun (I := I) (S.family.metric t) ut x)
          (gradientFun (I := I) (S.family.metric t) (u t) x) +
        2 * ricciTensor (I := I) (S.family.metric t) x
          (gradientFun (I := I) (S.family.metric t) (u t) x)
          (gradientFun (I := I) (S.family.metric t) (u t) x) -
        S.scalar t x * normGradSqFun (I := I) (S.family.metric t) (u t) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t))) t := by
  have hslice (s : ℝ) (hs : s ∈ D.regular) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (u s) := by
    intro x
    exact (hu.contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩)).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)
  have hswap := DifferentialGeometry.fixedBaseOnRegularity_of_timeDerivWithin
    (I := I) (timeSet := D.regular) (regularSet := {t}) (u := (univ : Set M))
    (F := u) (Ft := fun _ => ut)
    (by intro s hs; rcases mem_singleton_iff.mp hs with rfl; exact ht)
    (by intro s hs; rcases mem_singleton_iff.mp hs with rfl
        exact D.regular_isOpen.mem_nhds ht)
    (by
      intro s hs x _
      rcases mem_singleton_iff.mp hs with rfl
      exact (hu.contMDiffAt
        ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun s hs x _ => (hslice s hs).mdifferentiable (by simp) x)
    (fun _ _ x _ => hut.mdifferentiable (by simp) x)
    (by intro s hs x; rcases mem_singleton_iff.mp hs with rfl
        exact (htime x).hasDerivWithinAt)
  have hgram := fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
    (Set.Subset.rfl) α i j
  have hgrad := gradSq_joint (I := I) S.family.metric D.regular_isOpen hgram u hu
  have hfirst := first_var_joint (I := I) (M := M)
    (f := fun s x => (S.family.metric s).inner x
      (gradientFun (I := I) (S.family.metric s) (u s) x)
      (gradientFun (I := I) (S.family.metric s) (u s) x))
    D.regular_isOpen ht hgram hgrad
  change HasDerivAt
    (fun s => ∫ x, normGradSqFun (I := I) (S.family.metric s) (u s) x
      ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric s))) _ t at hfirst
  have hpde (x : M) (v w : TangentSpace I x) :
      HasDerivAt (fun s => (S.family.metric s).inner x v w)
        (-2 * ricciTensor (I := I) (S.family.metric t) x v w) t := by
    have h := DifferentialGeometry.RicciFlow.metricDerivAt S hS ⟨t, ht⟩ x v w
    change HasDerivAt _
      (-2 * metricRicciAt (I := I) (S.family.metric t) x (vec2 v w)) t at h
    simpa only [metricRicciAt_apply_eq_ricciTensor] using h
  have htrace := DifferentialGeometry.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow
    (I := I) S.family.metric hpde
  refine hfirst.congr_deriv ?_
  apply integral_congr_ae
  filter_upwards [] with x
  have hdf (v : TangentSpace I x) :
      HasDerivAt (fun s => mvfderiv (I := I) (u s) x v)
        (mvfderiv (I := I) ut x v) t :=
    (hswap t (mem_singleton t) x (mem_univ x) v).hasDerivAt
      (D.regular_isOpen.mem_nhds ht)
  have hnorm := Geometry.hasDerivAt_normGradSq (I := I) S.family.metric u ut (S.ricciAt t x)
    (DifferentialGeometry.RicciFlow.metricDerivAt S hS ⟨t, ht⟩ x) hdf
  rw [hnorm.deriv, htrace x]
  simp only [DifferentialGeometry.RicciFlow.SolutionOn.ricciAt,
    DifferentialGeometry.RicciFlow.SolutionFamily.ricciAt,
    DifferentialGeometry.RicciFlow.SolutionOn.scalar,
    DifferentialGeometry.RicciFlow.SolutionFamily.scalar,
    DifferentialGeometry.RicciFlow.SolutionOn.family_metric]
  rw [show (fun a : Fin 2 => if a = 0 then
      gradientFun (I := I) (S.base.metric t) (u t) x
    else gradientFun (I := I) (S.base.metric t) (u t) x) =
      vec2 (gradientFun (I := I) (S.base.metric t) (u t) x)
        (gradientFun (I := I) (S.base.metric t) (u t) x) from rfl]
  rw [metricRicciAt_apply_eq_ricciTensor]
  rw [show (S.base.metric t).inner x
      (gradientFun (I := I) (S.base.metric t) (u t) x)
      (gradientFun (I := I) (S.base.metric t) (u t) x) =
    normGradSqFun (I := I) (S.base.metric t) (u t) x from rfl]
  ring

end DifferentialGeometry.PDE.RicciFlow
