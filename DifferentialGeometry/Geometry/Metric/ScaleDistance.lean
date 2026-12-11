module

public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Topology.Manifold.Background

namespace DifferentialGeometry

universe u

theorem edist_reparam_of_scaled {Z : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : Z.Metric)
    {c : ℝ} (hc : 0 < c) (gamma : ℝ → Z.Carrier) {L : ℝ}
    (hmin : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
      riemannianEDistOf (scaleMetric c hc h) (gamma a) (gamma b) = ENNReal.ofReal |a - b|) :
    ∀ σ ∈ Icc (0 : ℝ) (L / Real.sqrt c), ∀ τ ∈ Icc (0 : ℝ) (L / Real.sqrt c),
      riemannianEDistOf h (gamma (Real.sqrt c * σ)) (gamma (Real.sqrt c * τ)) =
        ENNReal.ofReal |σ - τ| := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hmem : ∀ σ ∈ Icc (0 : ℝ) (L / Real.sqrt c), Real.sqrt c * σ ∈ Icc (0 : ℝ) L := by
    intro σ hσ
    refine ⟨mul_nonneg hsc.le hσ.1, ?_⟩
    have := mul_le_mul_of_nonneg_left hσ.2 hsc.le
    rwa [mul_div_cancel₀ _ hsc.ne'] at this
  intro σ hσ τ hτ
  have h1 := hmin _ (hmem σ hσ) _ (hmem τ hτ)
  rw [edistOf_scale, ← mul_sub, abs_mul, abs_of_pos hsc, ENNReal.ofReal_mul hsc.le] at h1
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hsc).ne' ENNReal.ofReal_ne_top).mp h1

theorem closedBall_scaleMetric_four {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
    [IsManifold ThreeModel ∞ N] (X : SmoothRiemannianMetric ThreeModel N) (y : N) (ρ : ℝ) :
    riemannianClosedBallOf (scaleMetric 4 four_pos X) y ρ = riemannianClosedBallOf X y (ρ / 2) := by
  have h := riemannianClosedBallOf_scaleMetric 4 four_pos X y (ρ / 2)
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq4, show 2 * (ρ / 2) = ρ by ring] at h
  exact h

end DifferentialGeometry
