module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CkErrNaturality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ForwardWindowDef
public import DifferentialGeometry.Geometry.Metric.Gluing
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorLieDeriv Bundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Manifold
open Set Filter TopologicalSpace Manifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem ckErr_localPull (H : FiniteVolumeHyperbolicModel.{u}) {N M' : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M']
    (m : SmoothRiemannianMetric (𝓡 3) M') (ψ : N → M') (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
    (hψs : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) (φ : H.Carrier → N) (W : Opens H.Carrier)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ W) (c : ℝ) (j : ℕ) (p : H.Carrier) (hp : p ∈ W) :
    metricPullbackError H (localPullMetric (I := 𝓡 3) (J := 𝓡 3) m ψ hψ) c φ j p =
      metricPullbackError H m c (fun z => ψ (φ z)) j p := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  change LongTime.metricPullbackError H _ c φ j p = LongTime.metricPullbackError H m c _ j p
  unfold LongTime.metricPullbackError
  congr 1
  refine iteratedMetricCovariantDerivative_congr_open H.metric _ _ W.isOpen ?_ j p hp
  intro q hq
  have key : localPullInner (I := 𝓡 3) (localPullMetric (I := 𝓡 3) (J := 𝓡 3) m ψ hψ) φ q =
      localPullInner (I := 𝓡 3) m (fun z => ψ (φ z)) q := by
    ext v w
    rw [localPullInner_apply, localPullInner_apply, localPullMetric_inner]
    have hφq : MDifferentiableAt (𝓡 3) (𝓡 3) φ q :=
      (hφ.contMDiffAt (W.isOpen.mem_nhds hq)).mdifferentiableAt hinf
    have hcomp : ∀ a : TangentSpace (𝓡 3) q,
        mfderiv (𝓡 3) (𝓡 3) (fun z => ψ (φ z)) q a =
          mfderiv (𝓡 3) (𝓡 3) ψ (φ q) (mfderiv (𝓡 3) (𝓡 3) φ q a) := fun a =>
      mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) q
        ((hψs (φ q)).mdifferentiableAt hinf) hφq (v := a)
    rw [hcomp v, hcomp w]
  rw [key]

end DifferentialGeometry.RicciFlow.LongTime
