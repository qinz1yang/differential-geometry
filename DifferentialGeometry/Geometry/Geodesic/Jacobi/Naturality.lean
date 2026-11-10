module

public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Basic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness

attribute [local instance] leviCivitaConnection_contMDiffCovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

theorem isJacobiAt_map_of_local_isometry
    (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric J N)
    {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f)
    (hmetric : ∀ (x : M) (v w : TangentSpace I x),
      gM.inner x v w =
        gN.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    {γ : ℝ → M} {V : ∀ s, TangentSpace I (γ s)} {t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ s)
    (hV : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (chartRepAt (I := I) γ V s) s)
    (hDV : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun r => covDerivAlong gM γ V r) s) s)
    (hJac : IsJacobiAt gM γ V t) :
    IsJacobiAt gN (fun s => f (γ s))
      (fun s => mfderiv I J f (γ s) (V s)) t := by
  let gP := localPullMetric gN f hf
  have hg : gM = gP := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    exact (hmetric x v w).trans
      (localPullMetric_inner gN f hf x v w).symm
  have hJacP : IsJacobiAt gP γ V t := hg ▸ hJac
  have hmet : ∀ (x : M) (v w : TangentSpace I x),
      gN.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) = gP.inner x v w := by
    intro x v w
    rw [localPullMetric_inner]
  have hγt : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t := hγ.self_of_nhds
  have hVt : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t := hV.self_of_nhds
  have hDVt : DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun r => covDerivAlong gP γ V r) t) t := by
    simpa only [hg] using hDV.self_of_nhds
  have hnat : ∀ᶠ s in 𝓝 t,
      mfderiv I J f (γ s) (covDerivAlong gP γ V s) =
        covDerivAlong gN (fun r => f (γ r))
          (fun r => mfderiv I J f (γ r) (V r)) s := by
    filter_upwards [hγ, hV] with s hγs hVs
    exact mfderiv_covDerivAlong_of_isLocalDiffeomorph (t := s) gP gN hf hmet γ V
      (hγs.mdifferentiableAt (by simp)) hVs
  have hsecond : mfderiv I J f (γ t)
      (covDerivAlong gP γ (fun r => covDerivAlong gP γ V r) t) =
      covDerivAlong gN (fun r => f (γ r))
        (fun r => mfderiv I J f (γ r) (covDerivAlong gP γ V r)) t :=
    mfderiv_covDerivAlong_of_isLocalDiffeomorph (t := t) gP gN hf hmet γ
      (fun r => covDerivAlong gP γ V r)
      (hγt.mdifferentiableAt (by simp)) hDVt
  have hsecond' : mfderiv I J f (γ t)
      (covDerivAlong gP γ (fun r => covDerivAlong gP γ V r) t) =
      covDerivAlong gN (fun r => f (γ r))
        (fun r => covDerivAlong gN (fun s => f (γ s))
          (fun s => mfderiv I J f (γ s) (V s)) r) t :=
    hsecond.trans (covDerivAlong_congr_curve (I := J) gN
      (fun r => mfderiv I J f (γ r) (covDerivAlong gP γ V r))
      (fun r => covDerivAlong gN (fun s => f (γ s))
        (fun s => mfderiv I J f (γ s) (V s)) r)
      (EventuallyEq.refl _ _) hnat)
  have hcurv : ∀ u v w : TangentSpace I (γ t),
      mfderiv I J f (γ t) (riemannOp (leviCivitaConnection gP) (γ t) u v w) =
        riemannOp (leviCivitaConnection gN) (f (γ t))
          (mfderiv I J f (γ t) u) (mfderiv I J f (γ t) v) (mfderiv I J f (γ t) w) := by
    intro u v w
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let : CompleteSpace F := FiniteDimensional.complete ℝ F
    let e := hf.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) (γ t)
    have he : ∀ z : TangentSpace I (γ t),
        e z = mfderiv I J f (γ t) z := by
      intro z
      exact congrArg (fun A : TangentSpace I (γ t) →L[ℝ] TangentSpace J (f (γ t)) => A z)
        (hf.mfderivToContinuousLinearEquiv_coe (by decide : (∞ : WithTop ℕ∞) ≠ 0) (γ t))
    apply tangentFlatLinear_injective (I := J) gN (f (γ t))
    ext z
    simp only [tangentFlatLinear_apply]
    obtain ⟨q, hq⟩ := e.surjective z
    have hq' : mfderiv I J f (γ t) q = z := hq
    rw [← hq']
    have h := metricRm04StandardAt_localPullMetric (I := I) (J := J) gN f hf
      (γ t) u v w q
    rw [metricRm04StandardAt_eq_inner_riemannOp,
      metricRm04StandardAt_eq_inner_riemannOp, localPullMetric_inner] at h
    exact (gN.symm (f (γ t)) _ _).trans (h.trans (gN.symm (f (γ t)) _ _))
  have hvel : mfderiv I J f (γ t) (curveVelocity γ t) =
      curveVelocity (fun s => f (γ s)) t := by
    change mfderiv I J f (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) =
      mfderiv 𝓘(ℝ) J (fun s => f (γ s)) t (1 : ℝ)
    exact (mfderiv_comp_apply t ((hf (γ t)).mdifferentiableAt (by simp))
      (hγt.mdifferentiableAt (by simp)) (1 : ℝ)).symm
  have hcurvV : mfderiv I J f (γ t)
      (riemannOp (leviCivitaConnection gP) (γ t) (V t)
        (curveVelocity γ t) (curveVelocity γ t)) =
      riemannOp (leviCivitaConnection gN) (f (γ t))
        (mfderiv I J f (γ t) (V t))
        (curveVelocity (fun s => f (γ s)) t)
        (curveVelocity (fun s => f (γ s)) t) := by
    simpa only [hvel] using hcurv (V t) (curveVelocity γ t) (curveVelocity γ t)
  have hmain := congrArg (fun z : TangentSpace I (γ t) => mfderiv I J f (γ t) z) hJacP
  simp only [LeviCivita_eq_leviCivitaConnection] at hmain
  rw [map_add, hsecond', hcurvV, map_zero] at hmain
  exact hmain

end DifferentialGeometry.Geometry.Riemannian.Geodesic
