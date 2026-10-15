import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorEvolution
import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorTraceLaplacian
import DifferentialGeometry.Analysis.Calculus.Trace

noncomputable section
open Bundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

private theorem hasDerivWithinAt_of_trace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {f : ℝ → X →L[ℝ] X} {f' : X →L[ℝ] X} {g : ℝ → ℝ} {g' : ℝ}
    {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (hd : HasDerivWithinAt f f' J t)
    (htrace : ∀ s ∈ J, LinearMap.trace ℝ X (f s).toLinearMap = g s)
    (hderiv : LinearMap.trace ℝ X f'.toLinearMap = g') :
    HasDerivWithinAt g g' J t := by
  exact ((DifferentialGeometry.Analysis.hasDerivWithinAt_linearMap_trace hd).congr
    (fun s hs => (htrace s hs).symm) (htrace t ht).symm).congr_deriv hderiv

private theorem hasDerivWithinAt_of_trace_add
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {f : ℝ → X →L[ℝ] X} {A B : X →L[ℝ] X} {g : ℝ → ℝ} {a b : ℝ}
    {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (hd : HasDerivWithinAt f (A + B) J t)
    (htrace : ∀ s ∈ J, LinearMap.trace ℝ X (f s).toLinearMap = g s)
    (hA : LinearMap.trace ℝ X A.toLinearMap = a)
    (hB : LinearMap.trace ℝ X B.toLinearMap = b) :
    HasDerivWithinAt g (a + b) J t := by
  refine hasDerivWithinAt_of_trace ht hd htrace ?_
  change LinearMap.trace ℝ X (A.toLinearMap + B.toLinearMap) = a + b
  exact (map_add (LinearMap.trace ℝ X) A.toLinearMap B.toLinearMap).trans
    (congrArg₂ (fun u v : ℝ => u + v) hA hB)

theorem metricScalarAt_hasDerivWithinAt_of_ricci_ode
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x) {J : Set ℝ} (ht : (t : ℝ) ∈ J)
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (hmetric : ∀ s ∈ J, ∀ x v w, (S.family.metric s).inner x (ι s x v) (ι s x w) = ⟪v, w⟫)
    (x : M) (hdim : Module.finrank ℝ F = 3)
    (hode : ∀ v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) :
    HasDerivWithinAt (fun s => metricScalarAt (S.family.metric s) x)
      (laplacian (LeviCivita (S.family.metric t)) (S.family.metric t)
        (metricScalarAt (S.family.metric t)) x +
        2 * Tensor0SBundle.normSq0S (S.family.metric t) x 2 (metricRicciAt (S.family.metric t) x)) J t := by
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := Bundle.ExteriorPower.vector_bundle F V 2
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  have hd := traceNormalizedCurvatureEndomorphism_pullback_hasDerivWithinAt_of_ricci_ode
    (F := F) (V := V) S hS t ι hι (hmetric t ht) x
    ((VectorBundle.finrank_eq ℝ F V x).trans hdim) hode
  have htrace (s : ℝ) (hs : s ∈ J) :=
    trace_traceNormalizedCurvatureEndomorphism_metric_pullback (S.family.metric s)
      (RiemannianMetric.ofInnerProductSpace V) (ι s) (hmetric s hs) x
      ((VectorBundle.finrank_eq ℝ F V x).trans hdim)
  have hlap := trace_rawBundleEndomorphismConnLap_metric_pullback
    (F := F) (V := V) (S.family.metric t) (ι t) hι (hmetric t ht) hdim x
  have hreact := trace_curvatureOperatorReactionEndomorphism3_metric_pullback (S.family.metric t)
    (RiemannianMetric.ofInnerProductSpace V) (ι t) (hmetric t ht) x
    ((VectorBundle.finrank_eq ℝ F V x).trans hdim)
  exact hasDerivWithinAt_of_trace_add ht hd htrace hlap hreact

end DifferentialGeometry.PDE.RicciFlow
