module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.FiniteJetCongruence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CkErrDef
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered
public import DifferentialGeometry.Topology.Order.Interval
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorLieDeriv Bundle
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem iteratedMetricCovariantDerivative_congr_open {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 3) M) {s : ℕ}
    (A B : (x : M) → Tensor0SSpace s (𝓡 3) x) {V : Set M} (hV : IsOpen V)
    (hAB : ∀ x ∈ V, A x = B x) (k : ℕ) :
    ∀ x ∈ V, iteratedMetricCovariantDerivative g s A k x =
      iteratedMetricCovariantDerivative g s B k x := by
  induction k with
  | zero => exact hAB
  | succ k ih =>
    intro x hx
    change metricCovariantDerivative g (s + k) (iteratedMetricCovariantDerivative g s A k) x =
      metricCovariantDerivative g (s + k) (iteratedMetricCovariantDerivative g s B k) x
    apply metricCovariantDerivative_eq_of_coordinate_one_jet
    · rw [ModelWithCorners.range_eq_univ]; exact univ_mem
    · intro j _
      have hev : tensor0SModelInChart (s + k) x (iteratedMetricCovariantDerivative g s A k)
          =ᶠ[𝓝 (extChartAt (𝓡 3) x x)]
          tensor0SModelInChart (s + k) x (iteratedMetricCovariantDerivative g s B k) := by
        have hc : ContinuousAt (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x) :=
          continuousAt_extChartAt_symm x
        have hmem : V ∈ 𝓝 ((extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x)) := by
          rw [extChartAt_to_inv]; exact hV.mem_nhds hx
        filter_upwards [hc hmem] with y hy
        simp only [tensor0SModelInChart]
        rw [ih _ hy]
      exact hev.iteratedFDeriv ℝ j |>.eq_of_nhds

theorem inner_mfderiv_symm (H H' : FiniteVolumeHyperbolicModel.{u})
    (e : H.Carrier ≃ H'.Carrier) (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (he' : ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm)
    (hiso : ∀ p, localPullInner H'.metric e p = H.metric.inner p)
    (y : H'.Carrier) (a b : TangentSpace (𝓡 3) y) :
    H.metric.inner (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y a)
      (mfderiv (𝓡 3) (𝓡 3) e.symm y b) = H'.metric.inner y a b := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hcomp : ∀ c : TangentSpace (𝓡 3) y,
      mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y c) = c := by
    intro c
    have h1 := mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) y
      ((he (e.symm y)).mdifferentiableAt hinf) ((he' y).mdifferentiableAt hinf) (v := c)
    have h2 : (e ∘ e.symm) = id := funext e.apply_symm_apply
    rw [← h1, h2, mfderiv_id]
    rfl
  have key := congrArg (fun L => L (mfderiv (𝓡 3) (𝓡 3) e.symm y a)
    (mfderiv (𝓡 3) (𝓡 3) e.symm y b)) (hiso (e.symm y))
  simp only [localPullInner_apply, hcomp] at key
  rw [← key]
  have hy : e (e.symm y) = y := e.apply_symm_apply y
  have hgen : ∀ z : H'.Carrier, z = y → H'.metric.inner z a b = H'.metric.inner y a b := by
    rintro z rfl; rfl
  exact hgen _ hy

theorem localPullInner_comp_isometry_target {Hs : FiniteVolumeHyperbolicModel.{u}}
    (H H' : FiniteVolumeHyperbolicModel.{u}) (e : H.Carrier ≃ H'.Carrier)
    (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e) (he' : ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm)
    (hiso : ∀ p, localPullInner H'.metric e p = H.metric.inner p)
    (U : TopologicalSpace.Opens Hs.Carrier) (f : Hs.Carrier → H'.Carrier)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U) (q : Hs.Carrier) (hq : q ∈ U) :
    localPullInner (I := 𝓡 3) H.metric (fun z => e.symm (f z)) q =
      localPullInner (I := 𝓡 3) H'.metric f q := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  ext v w
  rw [localPullInner_apply, localPullInner_apply]
  have hfq : MDifferentiableAt (𝓡 3) (𝓡 3) f q :=
    (hf.contMDiffAt (U.isOpen.mem_nhds hq)).mdifferentiableAt hinf
  have hcomp : ∀ c : TangentSpace (𝓡 3) q,
      mfderiv (𝓡 3) (𝓡 3) (fun z => e.symm (f z)) q c =
        mfderiv (𝓡 3) (𝓡 3) e.symm (f q) (mfderiv (𝓡 3) (𝓡 3) f q c) := fun c =>
    mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) q
      ((he' (f q)).mdifferentiableAt hinf) hfq (v := c)
  rw [hcomp v, hcomp w]
  exact inner_mfderiv_symm H H' e he he' hiso (f q) _ _

theorem ckErr_comp_isometry_target (Hs H H' : FiniteVolumeHyperbolicModel.{u})
    (e : H.Carrier ≃ H'.Carrier) (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (he' : ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm)
    (hiso : ∀ p, localPullInner H'.metric e p = H.metric.inner p)
    (U : TopologicalSpace.Opens Hs.Carrier) (f : Hs.Carrier → H'.Carrier)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U) (c : ℝ) (j : ℕ) (p : Hs.Carrier) (hp : p ∈ U) :
    LongTime.metricPullbackError Hs H.metric c (fun q => e.symm (f q)) j p = LongTime.metricPullbackError Hs H'.metric c f j p := by
  unfold LongTime.metricPullbackError
  congr 1
  refine iteratedMetricCovariantDerivative_congr_open Hs.metric _ _ U.isOpen ?_ j p hp
  intro q hq
  rw [localPullInner_comp_isometry_target H H' e he he' hiso U f hf q hq]

end DifferentialGeometry.RicciFlow.LongTime
