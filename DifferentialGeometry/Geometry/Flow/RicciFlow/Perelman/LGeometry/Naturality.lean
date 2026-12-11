module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobian.Naturality
public import DifferentialGeometry.Geometry.Operator.Pullback
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

public section

set_option autoImplicit false

section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative (chartRep_congr_curve covDerivAlong_congr_curve)

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  {D : Analysis.TimeInterval.RealTimeInterval}

private theorem lEulerPair_comp_of_localPullMetric
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N))
    {Phi : M → N} (hPhi : IsLocalDiffeomorph I J ∞ Phi) {T v : ℝ}
    (hmetric : ∀ t, S.metric t = localPullMetric (S'.metric t) Phi hPhi)
    {gamma : ℝ → M} (hgamma : IsLGeodesic S D T gamma (Ioo 0 v))
    {tau : ℝ} (htau : tau ∈ Ioo 0 v) (Z : TangentSpace I (gamma tau)) :
    lEulerPair S' T (Phi ∘ gamma) tau (mfderiv I J Phi (gamma tau) Z) = 0 := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma tau := hgamma.mdiffAt htau
  have hvel : DifferentiableAt ℝ
      (chartRepAt (I := I) gamma (fun r : ℝ => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) tau) tau :=
    hgamma.velocityDiffAt htau
  have hmet : ∀ x (v w : TangentSpace I x),
      (S'.metric (T - tau)).inner (Phi x)
          (mfderiv I J Phi x v) (mfderiv I J Phi x w) =
        (S.metric (T - tau)).inner x v w := by
    intro x v w
    rw [hmetric (T - tau), localPullMetric_inner]
  have hvelEv : ∀ᶠ r in 𝓝 tau,
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (Phi ∘ gamma) r : F) =
        (mfderiv I J Phi (gamma r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) : F) := by
    filter_upwards [Ioo_mem_nhds htau.1 htau.2] with r hr
    exact congrArg (fun z : TangentSpace J (Phi (gamma r)) => (z : F))
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity_comp_of_isLocalDiffeomorph hPhi (hgamma.mdiffAt hr))
  have hcovPush := DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.mfderiv_covDerivAlong_of_isLocalDiffeomorph
    (S.metric (T - tau)) (S'.metric (T - tau)) hPhi hmet gamma
    (fun r : ℝ => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) hmd hvel
  have hcovEq : (covDerivAlong (I := J) (S'.metric (T - tau)) (Phi ∘ gamma)
      (fun r : ℝ => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (Phi ∘ gamma) r) tau : F) =
      (covDerivAlong (I := J) (S'.metric (T - tau)) (Phi ∘ gamma)
        (fun r : ℝ => mfderiv I J Phi (gamma r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r)) tau : F) :=
    covDerivAlong_congr_curve (g := S'.metric (T - tau))
      (γ := Phi ∘ gamma) (γ' := Phi ∘ gamma)
      (V := fun r : ℝ => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (Phi ∘ gamma) r)
      (V' := fun r : ℝ => mfderiv I J Phi (gamma r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r))
      (t := tau) (Eventually.of_forall fun _ => rfl) hvelEv
  have hcov : (covDerivAlong (I := J) (S'.metric (T - tau)) (Phi ∘ gamma)
      (fun r : ℝ => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (Phi ∘ gamma) r) tau : F) =
      mfderiv I J Phi (gamma tau)
        (covDerivAlong (I := I) (S.metric (T - tau)) gamma
          (fun r : ℝ => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) tau) :=
    hcovEq.trans hcovPush.symm
  have hscalar : S.scalar (T - tau) = S'.scalar (T - tau) ∘ Phi := by
    funext x
    change metricScalarAt (S.metric (T - tau)) x =
      metricScalarAt (S'.metric (T - tau)) (Phi x)
    rw [hmetric (T - tau), metricScalarAt_localPull]
  have hgrad : mfderiv I J Phi (gamma tau)
      (gradientFun (I := I) (S.metric (T - tau)) (S.scalar (T - tau)) (gamma tau)) =
      gradientFun (I := J) (S'.metric (T - tau)) (S'.scalar (T - tau))
        (Phi (gamma tau)) := by
    have h := gradientFun_localPull (I := I) (J := J) (S'.metric (T - tau))
      Phi hPhi (S'.scalar (T - tau)) (gamma tau)
      ((scalarSmoothOfSolution S' (T - tau)).contMDiffAt.mdifferentiableAt (by simp))
    rw [← hscalar, ← hmetric (T - tau)] at h
    rw [h, ← hPhi.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (hPhi.mfderivToContinuousLinearEquiv (by simp) (gamma tau)).apply_symm_apply _
  have hricci : S'.ricciAt (T - tau) (Phi (gamma tau))
      (vec2 (mfderiv I J Phi (gamma tau) Z)
        (mfderiv I J Phi (gamma tau) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau))) =
      S.ricciAt (T - tau) (gamma tau) (vec2 Z (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau)) := by
    change metricRicciAt (S'.metric (T - tau)) (Phi (gamma tau))
        (vec2 (mfderiv I J Phi (gamma tau) Z)
          (mfderiv I J Phi (gamma tau) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau))) =
      metricRicciAt (S.metric (T - tau)) (gamma tau)
        (vec2 Z (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau))
    rw [metricRicciAt_apply_eq_ricciTensor, metricRicciAt_apply_eq_ricciTensor,
      hmetric (T - tau), ← ricciTensor_localPull (I := I) (J := J)
        (S'.metric (T - tau)) Phi hPhi (gamma tau) Z
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau)]
  have hzero : lEulerPair S T gamma tau Z = 0 := hgamma.euler htau Z
  unfold lEulerPair at hzero ⊢
  simp only [Function.comp_apply] at hzero ⊢
  rw [hcov, hvelEv.self_of_nhds, hmet (gamma tau) Z
      (covDerivAlong (I := I) (S.metric (T - tau)) gamma
        (fun r : ℝ => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) tau),
    ← hgrad, hmet (gamma tau)
      (gradientFun (I := I) (S.metric (T - tau)) (S.scalar (T - tau))
        (gamma tau)) Z,
    hmet (gamma tau) Z (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau), hricci]
  exact hzero

private theorem hasLEquationAt_comp_of_localPullMetric
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N))
    {Phi : M → N} (hPhi : IsLocalDiffeomorph I J ∞ Phi) {T v : ℝ}
    (hmetric : ∀ t, S.metric t = localPullMetric (S'.metric t) Phi hPhi)
    {gamma : ℝ → M} (hgamma : IsLGeodesic S D T gamma (Ioo 0 v))
    {tau : ℝ} (htau : tau ∈ Ioo 0 v) :
    HasLEquationAt S' T (Phi ∘ gamma) tau := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma tau := hgamma.mdiffAt htau
  have hvel : DifferentiableAt ℝ
      (chartRepAt (I := I) gamma (fun r : ℝ => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) tau) tau :=
    hgamma.velocityDiffAt htau
  have hvelEv : ∀ᶠ r in 𝓝 tau,
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (Phi ∘ gamma) r : F) =
        (mfderiv I J Phi (gamma r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) : F) := by
    filter_upwards [Ioo_mem_nhds htau.1 htau.2] with r hr
    exact congrArg (fun z : TangentSpace J (Phi (gamma r)) => (z : F))
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity_comp_of_isLocalDiffeomorph hPhi (hgamma.mdiffAt hr))
  have hmdTarget : MDifferentiableAt 𝓘(ℝ, ℝ) J (Phi ∘ gamma) tau :=
    ((hPhi (gamma tau)).mdifferentiableAt (by simp)).comp tau hmd
  have hvelPushed : DifferentiableAt ℝ
      (chartRepAt (I := J) (Phi ∘ gamma)
        (fun r : ℝ => mfderiv I J Phi (gamma r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r)) tau) tau :=
    DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.differentiableAt_chartRepAt_comp_of_isLocalDiffeomorph hPhi gamma
      (fun r : ℝ => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) hmd hvel
  have hvelTarget : DifferentiableAt ℝ
      (chartRepAt (I := J) (Phi ∘ gamma)
        (fun r : ℝ => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (Phi ∘ gamma) r) tau) tau := by
    have hEq := chartRep_congr_curve (I := J)
      (V := fun r : ℝ => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (Phi ∘ gamma) r)
      (V' := fun r : ℝ => mfderiv I J Phi (gamma r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r))
      (t := tau) (Eventually.of_forall fun _ => rfl) hvelEv
    exact hEq.differentiableAt_iff.mpr hvelPushed
  refine ⟨hmdTarget, hvelTarget, ?_⟩
  intro Y
  obtain ⟨Z, rfl⟩ :=
    (hPhi.mfderivToContinuousLinearEquiv (by simp) (gamma tau)).surjective Y
  exact lEulerPair_comp_of_localPullMetric S S' hPhi hmetric hgamma htau Z

theorem isLGeodesic_comp_of_localPullMetric
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N))
    {Phi : M → N} (hPhi : IsLocalDiffeomorph I J ∞ Phi) {T v : ℝ}
    (hmetric : ∀ t, S.metric t = localPullMetric (S'.metric t) Phi hPhi)
    {gamma : ℝ → M} (hgamma : IsLGeodesic S D T gamma (Ioo 0 v)) :
    IsLGeodesic S' D T (Phi ∘ gamma) (Ioo 0 v) := by
  constructor
  · intro tau htau
    exact ⟨htau.1, hgamma.regular htau⟩
  · intro tau htau
    exact hasLEquationAt_comp_of_localPullMetric S S' hPhi hmetric hgamma htau

end DifferentialGeometry.RicciFlow.Perelman
