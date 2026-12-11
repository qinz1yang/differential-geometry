module

public import DifferentialGeometry.Analysis.Calculus.Trace
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorTraceLaplacian
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorEvolution
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.InnerProductSpace.ExteriorPower
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

noncomputable section
open Bundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.RicciFlow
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
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (t : D.RegularTime)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x) {J : Set ℝ} (ht : (t : ℝ) ∈ J)
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (hmetric : ∀ s ∈ J, ∀ x v w, (S.metric s).inner x (ι s x v) (ι s x w) = ⟪v, w⟫)
    (x : M) (hdim : Module.finrank ℝ F = 3)
    (hode : ∀ v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (I := I) (S.metric t) x (ι t x v)) J t) :
    HasDerivWithinAt (fun s => metricScalarAt (S.metric s) x)
      (laplacian (leviCivitaConnection (S.metric t)) (S.metric t)
        (metricScalarAt (S.metric t)) x +
        2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) x 2 (metricRicciAt (S.metric t) x)) J t := by
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let hV : RiemannianMetric V := RiemannianMetric.ofInnerProductSpace V
  let hmetric_t := hmetric t ht
  have hdimV : Module.finrank ℝ (V x) = 3 :=
    (VectorBundle.finrank_eq ℝ F V x).trans hdim
  have hd := metricScalarAt_traceNormalizedCurvatureEndomorphism_hasDerivWithinAt
    S hS t ι hι hmetric_t x hdimV hode
  have htrace (s : ℝ) (hs : s ∈ J) :=
    trace_traceNormalizedCurvatureEndomorphism_metric_pullback (S.metric s)
      hV (ι s) (hmetric s hs) x hdimV
  have hlap := trace_rawBundleEndomorphismConnLap_metric_pullback
    (F := F) (V := V) (S.metric t) (ι t) hι hmetric_t hdim x
  have hreact := trace_curvatureOperatorReactionEndomorphism3_metric_pullback (S.metric t)
    hV (ι t) hmetric_t x hdimV
  exact hasDerivWithinAt_of_trace_add ht hd htrace hlap hreact
where
  metricScalarAt_traceNormalizedCurvatureEndomorphism_hasDerivWithinAt
      {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
      (hS : IsSolutionOn S D) (t : D.RegularTime)
      (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
      (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
        (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
      (hmetric : ∀ x v w, (S.metric t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫)
      (x : M) (hdim : Module.finrank ℝ (V x) = 3)
      (hode : ∀ v, HasDerivWithinAt (fun s => ι s x v)
        (ricciSharp (I := I) (S.metric t) x (ι t x v)) J t) :
      letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
      letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
      letI := Bundle.ExteriorPower.fiberBundle F V 2
      letI := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
      letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
      let hι₁ := hι.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
      let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun y => (ι t y).toLinearEquiv) hι₁.clm_bundle_map (leviCivitaConnection (S.metric t))
      let R := fun s y => exteriorPower.traceNormalizedCurvatureEndomorphism
        ((S.rm04 s y).compContinuousLinearMap (fun _ => (ι s y).toContinuousLinearMap))
        (by
          have hT := mem_algebraicCurvatureTensorSubmodule.mp
            (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.metric s) y)
          exact hT.compContinuousLinearMap (ι s y).toContinuousLinearMap)
      HasDerivWithinAt (fun s => R s x)
        (rawBundleEndomorphismConnLap (S.metric t) (cov.exteriorPower 2) (R t) x +
          (curvatureOperatorReactionEndomorphism3 (R t x).toLinearMap).toContinuousLinearMap) J t := by
    let : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    let := Bundle.ExteriorPower.totalSpaceTopology F V 2
    let := Bundle.ExteriorPower.fiberBundle F V 2
    let := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
    let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    intro hι₁ cov R
    exact traceNormalizedCurvatureEndomorphism_pullback_hasDerivWithinAt_of_ricci_ode
      (F := F) (V := V) S hS t ι hι hmetric x hdim hode

end DifferentialGeometry.RicciFlow
