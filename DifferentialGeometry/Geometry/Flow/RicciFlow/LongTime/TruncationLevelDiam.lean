import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TruncationLevelCollar
import DifferentialGeometry.Geometry.Exponential.Flat.HoroballFlat
import DifferentialGeometry.Geometry.Metric.PathDiameter

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime
variable {H : FiniteVolumeHyperbolicModel.{u}}

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_uniform_speed_path (C : HyperbolicCusp) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : Torus, ∃ c : ℝ → Torus,
      ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ c ∧ c 0 = x ∧ c 1 = y ∧
      ∀ s, C.torusMetric.inner (c s) (mfderiv 𝓘(ℝ, ℝ) torusModel c s 1)
        (mfderiv 𝓘(ℝ, ℝ) torusModel c s 1) ≤ D ^ 2 := by
  exact DifferentialGeometry.Geometry.Metric.exists_uniform_speed_path
    (I := torusModel) (M := Torus) C.torusMetric

theorem truncationAtLevel_slice_diam (T : HyperbolicTruncation H) {S : ℝ} (hS : 2 ≤ S)
    (i : Fin T.count) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x y : Torus) {z : ℝ}, 0 ≤ z →
    ∃ f : ℝ → H.Carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ f ∧
      f 0 = (truncationAtLevel T hS).cuspMap i (x, halfSpaceOneLift z) ∧
      f 1 = (truncationAtLevel T hS).cuspMap i (y, halfSpaceOneLift z) ∧
      ∀ s, H.metric.inner (f s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f s 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f s 1) ≤
        (Real.exp (-(S + z) / 2) * D) ^ 2 ∧ Real.exp (-(S + z) / 2) ≤ Real.exp (-S / 2) := by
  obtain ⟨D, hD0, hD⟩ := exists_uniform_speed_path (T.cusp i)
  refine ⟨D, hD0, fun x y z hz => ?_⟩
  obtain ⟨c, hc, h0, h1, hs⟩ := hD x y
  exact truncationAtLevel_slice_connect T hS i x y c hc h0 h1 hs hz

end DifferentialGeometry.RicciFlow.LongTime
