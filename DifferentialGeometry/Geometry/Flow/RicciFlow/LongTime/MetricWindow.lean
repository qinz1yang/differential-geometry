module

public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Calculus.Matrix.Continuity
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem physical_metric_of_heq (H : FiniteVolumeHyperbolicModel.{u})
    {Q₁ Q₂ : OrientedThreeStage.{u}} (hQ : Q₁ = Q₂) (m₁ : Q₁.Metric) (m₂ : Q₂.Metric)
    (hm : HEq m₁ m₂) (ψ : H.Carrier → Q₁.Carrier) (f : H.Carrier → Q₂.Carrier)
    (A : Set H.Carrier) (hA : IsOpen A) (hψf : ∀ p ∈ A, HEq (ψ p) (f p)) {t : ℝ} (ht : 0 < t)
    (hf : ∀ p ∈ A, ∀ w : TangentSpace (𝓡 3) p,
      t⁻¹ * m₂.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w) ≤
        2 * H.metric.inner p w w) :
    ∀ p ∈ A, ∀ w : TangentSpace (𝓡 3) p,
      m₁.inner (ψ p) (mfderiv (𝓡 3) (𝓡 3) ψ p w) (mfderiv (𝓡 3) (𝓡 3) ψ p w) ≤
        4 * t * H.metric.inner p w w := by
  subst hQ
  have hm' := eq_of_heq hm
  subst hm'
  intro p hp w
  have hψ : ψ =ᶠ[nhds p] f :=
    Filter.eventuallyEq_of_mem (hA.mem_nhds hp) fun q hq => eq_of_heq (hψf q hq)
  have hd : mfderiv (𝓡 3) (𝓡 3) ψ p = mfderiv (𝓡 3) (𝓡 3) f p := hψ.mfderiv_eq
  have hpt : ψ p = f p := eq_of_heq (hψf p hp)
  have h1 := mul_le_mul_of_nonneg_left (hf p hp w) ht.le
  rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h1
  rw [hd, hpt]
  have h2 : 0 ≤ H.metric.inner p w w := metric_inner_self_nonneg _ _ _
  nlinarith

end DifferentialGeometry.RicciFlow.LongTime
