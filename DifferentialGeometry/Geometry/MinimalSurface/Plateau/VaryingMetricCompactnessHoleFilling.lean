import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ExistenceReduction
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenSubmanifoldTransport
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.BoundarySmoothness
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.VaryingMetricCompactnessQuasiMinimality
import DifferentialGeometry.Topology.LoopSpace.WeaklyMonotone.Fibers
import DifferentialGeometry.Geometry.MinimalSurface.HoleFilling

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Bundle Manifold TopologicalSpace
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem interior_hole_filling [T3Space M] {G : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (W : Opens M) (Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) W) {O : Set M}
    (hHR : HomogeneouslyRegularMetric Ghat) (hOW : O ⊆ (W : Set M))
    (hagree : ∀ x : W, (x : M) ∈ O → Ghat.inner x = G.inner x) :
    ∃ ε₀ K : ℝ, 0 < ε₀ ∧ 0 < K ∧ ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M,
      (∀ (x : W) (v : TangentSpace 𝓘(ℝ, E) x), g.inner x v v ≤ 2 * Ghat.inner x v v) →
      (∀ x ∈ O, ∀ v : TangentSpace 𝓘(ℝ, E) x, G.inner x v v ≤ 2 * g.inner x v v) →
      ∀ (Γ : freeLoop M) (u : C(closedDisk, M)), IsSmoothEmbeddedLoop (E := E) Γ →
      IsMorreyDisk g Γ u → range u ⊆ O →
      ∀ (b : ℂ) (r : ℝ), 0 < r → ‖b‖ + 2 * r < 1 →
      (∫ z in {z : ℂ | dist z b ∈ Icc r (2 * r)},
        diskMapEnergyDensity G (diskExtension u) z) < ε₀ →
      (∫ z in closedBall b r, diskMapEnergyDensity G (diskExtension u) z) ≤
        K * ∫ z in {z : ℂ | dist z b ∈ Icc r (2 * r)},
          diskMapEnergyDensity G (diskExtension u) z :=
  exists_uniform_hole_filling_energy G W Ghat hHR hOW hagree

end DifferentialGeometry.Geometry
