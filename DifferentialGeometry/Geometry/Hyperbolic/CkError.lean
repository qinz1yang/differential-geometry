module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.FiniteJetLocality
public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError
public import DifferentialGeometry.Geometry.Hyperbolic.IsometrySmooth
public import DifferentialGeometry.Geometry.Metric.Pullback.DerivativeNorm
public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Geometry.Metric.Scaling
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorLieDeriv Bundle
open Set Filter TopologicalSpace Manifold
open scoped Manifold ContDiff Topology
universe u

namespace DifferentialGeometry.Geometry.Hyperbolic

theorem ckErr_localPull (H : FiniteVolumeHyperbolicModel.{u}) {N M' : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M']
    (m : SmoothRiemannianMetric (𝓡 3) M') (ψ : N → M') (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
    (hψs : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) (φ : H.Carrier → N) (W : Opens H.Carrier)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ W) (c : ℝ) (j : ℕ) (p : H.Carrier) (hp : p ∈ W) :
    ckErr H (localPullMetric (I := 𝓡 3) (J := 𝓡 3) m ψ hψ) c φ j p =
      ckErr H m c (fun z => ψ (φ z)) j p := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  change ckErr H _ c φ j p = ckErr H m c _ j p
  unfold ckErr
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

theorem ckErr_comp_isometry_target (Hs H H' : FiniteVolumeHyperbolicModel.{u})
    (e : H.Carrier ≃ H'.Carrier) (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (he' : ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm)
    (hiso : ∀ p, localPullInner H'.metric e p = H.metric.inner p)
    (U : TopologicalSpace.Opens Hs.Carrier) (f : Hs.Carrier → H'.Carrier)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U) (c : ℝ) (j : ℕ) (p : Hs.Carrier) (hp : p ∈ U) :
    ckErr Hs H.metric c (fun q => e.symm (f q)) j p = ckErr Hs H'.metric c f j p := by
  unfold ckErr
  congr 1
  refine iteratedMetricCovariantDerivative_congr_open Hs.metric _ _ U.isOpen ?_ j p hp
  intro q hq
  rw [localPullInner_comp_isometry_target H H' e he he' hiso U f hf q hq]

theorem ckErr_congr_open (H : FiniteVolumeHyperbolicModel.{u}) {M' : Type u}
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    (m : SmoothRiemannianMetric (𝓡 3) M') (f f' : H.Carrier → M') (W : Opens H.Carrier)
    (hff : ∀ q ∈ W, f q = f' q) (c : ℝ) (j : ℕ) (p : H.Carrier) (hp : p ∈ W) :
    ckErr H m c f j p = ckErr H m c f' j p := by
  unfold ckErr
  congr 1
  refine iteratedMetricCovariantDerivative_congr_open H.metric _ _ W.isOpen ?_ j p hp
  intro q hq
  have hev : f =ᶠ[𝓝 q] f' :=
    Filter.eventually_of_mem (W.isOpen.mem_nhds hq) (fun z hz => hff z hz)
  have hd : mfderiv (𝓡 3) (𝓡 3) f q = mfderiv (𝓡 3) (𝓡 3) f' q := hev.mfderiv_eq
  have hq' := hff q hq
  have key : localPullInner (I := 𝓡 3) m f q = localPullInner (I := 𝓡 3) m f' q := by
    ext v w
    rw [localPullInner_apply, localPullInner_apply, hd, hq']
  rw [key]

theorem ckErr_one_eq_raw (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 3) N) (F : H.Carrier → N) (j : ℕ) (p : H.Carrier) :
    ckErr H g 1 F j p = tensor0SFiberNorm H.metric p (2 + j)
      (iteratedMetricCovariantDerivative H.metric 2
        (DifferentialGeometry.Geometry.Metric.Pullback.rawPullbackError g H.metric F) j p) := by
  unfold ckErr DifferentialGeometry.Geometry.Metric.Pullback.rawPullbackError
  simp only [one_smul]

theorem ckErr_eq_scale (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (hc : 0 < c) (F : H.Carrier → N) (j : ℕ)
    (p : H.Carrier) :
    ckErr H g c F j p = ckErr H (scaleMetric c hc g) 1 F j p := by
  have h : ∀ q : H.Carrier, c • localPullInner (I := 𝓡 3) g F q =
      (1 : ℝ) • localPullInner (I := 𝓡 3) (scaleMetric c hc g) F q := by
    intro q
    ext v w
    simp [localPullInner_apply, scaleMetric_inner]
  unfold ckErr
  simp only [h]

end DifferentialGeometry.Geometry.Hyperbolic
