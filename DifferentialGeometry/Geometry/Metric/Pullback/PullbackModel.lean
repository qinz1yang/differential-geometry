module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Connection.TensorNabla.FixedChart.Models
public import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
public import DifferentialGeometry.Geometry.Metric.Pullback.Local.Defs
public import DifferentialGeometry.Geometry.Metric.Pullback.FinitePullbackMetric
public import DifferentialGeometry.Topology.Manifold.InteriorChart
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Scalar
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry Bundle Filter Set DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.TensorNabla DifferentialGeometry.Manifold
open DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Pullback

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
private local instance : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
private local instance sourceC1_O43 : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

def bilinearTensor02 (B : E →L[ℝ] E →L[ℝ] ℝ) : Tensor0SModel 2 ℝ E :=
  ((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap.comp B).uncurryLeft

theorem bilinearTensor02_contDiff :
    ContDiff ℝ ∞ (bilinearTensor02 (E := E)) := by
  let L₁ := (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap
  let L₂ := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℝ).symm.toContinuousLinearMap
  exact L₂.contDiff.comp ((contDiff_const (c := L₁)).clm_comp contDiff_id)

def pullbackErrorExpression (g : SmoothRiemannianMetric J N)
    (G : SmoothRiemannianMetric I M) (p : M) (q : N)
    (z : E × F × (E →L[ℝ] F)) : Tensor0SModel 2 ℝ E :=
  bilinearTensor02 (pullbackForm
    (pullbackMetricCoefficients g (interiorChart J ∞ q).symm z.2.1, z.2.2) -
      pullbackMetricCoefficients G (interiorChart I ∞ p).symm z.1)

omit [FiniteDimensional ℝ F] in
theorem pullbackError_model_eq
    (g : SmoothRiemannianMetric J N) (G : SmoothRiemannianMetric I M)
    (f : M → N) (p : M) (q : N) {y : E}
    (hy : y ∈ (interiorChart I ∞ p).target)
    (hf : MDifferentiableAt I J f ((extChartAt I p).symm y))
    (hfy : f ((extChartAt I p).symm y) ∈ (interiorChart J ∞ q).source) :
    tensor0SModelInChart (I := I) (M := M) 2 p
        (fun z : M =>
          ((continuousMultilinearCurryFin1 ℝ (TangentSpace I z) ℝ).symm.toContinuousLinearMap.comp
          (localPullInner g f z - G.inner z)).uncurryLeft) y =
      pullbackErrorExpression g G p q
        (y, (extChartAt J q ∘ f ∘ (extChartAt I p).symm) y,
          fderiv ℝ (extChartAt J q ∘ f ∘ (extChartAt I p).symm) y) := by
  let c := interiorChart I ∞ p
  let d := interiorChart J ∞ q
  let z := (extChartAt I p).symm y
  have hz : z ∈ (chartAt H p).source := (c.map_target' hy).1
  have hcy : extChartAt I p z = y := c.right_inv' hy
  have hRange : Set.range I ∈ 𝓝 y :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hy)
      (fun w hw => extChartAt_target_subset_range p (interior_subset hw))
  have hsource : (trivializationAt E (TangentSpace I) p).symmL ℝ z =
      mfderiv 𝓘(ℝ, E) I c.symm y := by
    rw [TangentBundle.symmL_trivializationAt hz, hcy,
      mfderivWithin_of_mem_nhds hRange]
    rfl
  have hc : MDifferentiableAt 𝓘(ℝ, E) I c.symm y :=
    (c.contMDiffOn_invFun.contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hfc : MDifferentiableAt 𝓘(ℝ, E) J (f ∘ c.symm) y := hf.comp y hc
  let A : ∀ w : M, Tensor0SSpace 2 I w := fun w =>
    ((continuousMultilinearCurryFin1 ℝ (TangentSpace I w) ℝ).symm.toContinuousLinearMap.comp
      (localPullInner g f w - G.inner w)).uncurryLeft
  change tensor0SModelInChart (I := I) (M := M) 2 p A y = _
  ext slots
  refine (FixedChart.tensor0SModelInChart_apply (I := I) (M := M) 2 p A y slots).trans ?_
  change localPullInner g f z
      ((trivializationAt E (TangentSpace I) p).symmL ℝ z (slots 0))
      ((trivializationAt E (TangentSpace I) p).symmL ℝ z (slots 1)) -
      G.inner z ((trivializationAt E (TangentSpace I) p).symmL ℝ z (slots 0))
        ((trivializationAt E (TangentSpace I) p).symmL ℝ z (slots 1)) = _
  rw [hsource, localPullInner_apply]
  have htarget := pullbackMetricCoefficients_fderiv_symm g d.symm hfc hfy
    (slots 0) (slots 1)
  have hchain := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := I) (I'' := J)
    (f := c.symm) (g := f) y hf hc
  rw [hchain] at htarget
  change _ = pullbackMetricCoefficients g d.symm
      ((d ∘ f ∘ c.symm) y)
      (fderiv ℝ (d ∘ f ∘ c.symm) y (slots 0))
      (fderiv ℝ (d ∘ f ∘ c.symm) y (slots 1)) -
        pullbackMetricCoefficients G c.symm y (slots 0) (slots 1)
  exact congrArg (fun a => a - G.inner z
    (mfderiv 𝓘(ℝ, E) I c.symm y (slots 0))
    (mfderiv 𝓘(ℝ, E) I c.symm y (slots 1))) htarget.symm


theorem exists_leftInverse_bilinearTensor02 :
    ∃ γ : Tensor0SModel 2 ℝ (EuclideanSpace ℝ (Fin 3)) →L[ℝ]
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      ∀ B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        γ (bilinearTensor02 B) = B := by
  refine ⟨(ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3))
      (Tensor0SModel 1 ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).toContinuousLinearMap).comp
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 3)) ℝ).toContinuousLinearMap,
    fun B => ?_⟩
  ext v w
  simp [bilinearTensor02]

end DifferentialGeometry.Geometry.Metric.Pullback
