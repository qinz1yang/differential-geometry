module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.Defs
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Calculus.Matrix.Continuity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem pair_ball_gradient_of_spatial
    {P : OrientedThreeStage.{u}} (g : P.Metric) (p x : P.Carrier)
    {ε C1 C2 q B ℓ ρ : ℝ} (hℓ : 0 < ℓ)
    (hd : riemannianEDistOf g p x < ENNReal.ofReal B) (hregion : B + 2 * ℓ ≤ ρ)
    (hspatial : ∀ z ∈ riemannianBallOf g p ρ, q ≤ metricScalarAt g z →
      Nonempty (Geometry.Neck.SpatialCanonicalWitness g ε C1 C2 z))
    (z : P.Carrier)
    (hz : z ∈ riemannianBallOf g p (2 * ℓ) ∨ z ∈ riemannianBallOf g x (2 * ℓ))
    (hR : q < metricScalarAt g z) (ξ : TangentSpace ThreeModel z) :
    |(show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt g) z ξ)| ≤
      C2.toNNReal * metricScalarAt g z * Real.sqrt (metricScalarAt g z) *
        Real.sqrt (g.inner z ξ ξ) := by
  have hB : 0 < B := ENNReal.ofReal_pos.mp (bot_le.trans_lt hd)
  have hzρ : z ∈ riemannianBallOf g p ρ := by
    rcases hz with hz | hz
    · exact riemannianBallOf_mono g p (by linarith) hz
    · have hsum : ENNReal.ofReal B + ENNReal.ofReal (2 * ℓ) ≤ ENNReal.ofReal ρ := by
        rw [← ENNReal.ofReal_add hB.le (by positivity)]
        exact ENNReal.ofReal_le_ofReal hregion
      exact (riemannianEDistOf_triangle g p x z).trans_lt
        ((ENNReal.add_lt_add hd hz).trans_le hsum)
  obtain ⟨W⟩ := hspatial z hzρ hR.le
  refine (W.gradient ξ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C2) W.Q_pos.le

end DifferentialGeometry.RicciFlow.LongTime
