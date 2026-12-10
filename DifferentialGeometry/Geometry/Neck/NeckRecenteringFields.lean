module

public import DifferentialGeometry.Geometry.Neck.NeckRecenter

@[expose] public section

noncomputable section

open Set Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

universe u

structure NeckRecenteringFields {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (k : ℕ) (δ : ℝ) (c : ℝ)
    (N : StaticCap.NormalizedNeck g δ k) (side : Bool) where
  buffer : ∀ x : StaticCap.neckBuffer (c * δ),
    (x.1.1, (if side then (1 : ℝ) else -1) * (1 + x.1.2)) ∈ StaticCap.neckBuffer δ
  neck : StaticCap.NormalizedNeck g (c * δ) k
  mark_eq : neck.sphereMark = N.sphereMark
  chart_eq : ∀ x : StaticCap.neckBuffer (c * δ),
    neck.chart x =
      N.chart ⟨(x.1.1, (if side then (1 : ℝ) else -1) * (1 + x.1.2)), buffer x⟩
  center_eq : ∃ hcenter : (N.sphereMark, (if side then (1 : ℝ) else -1)) ∈ StaticCap.neckBuffer δ,
    neck.center = N.chart ⟨(N.sphereMark, (if side then (1 : ℝ) else -1)), hcenter⟩
  scale_comparison : |neck.scale / N.scale - 1| ≤ c * δ

theorem exists_neckRecenteringFields :
    ∃ c : ℝ, 4 ≤ c ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (k : ℕ), 2 ≤ k →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ N : StaticCap.NormalizedNeck g δ k, ∀ side : Bool,
          Nonempty (NeckRecenteringFields g k δ c N side) := by
  obtain ⟨c, hc, δ₀, hδ₀, H⟩ := Geometry.Neck.exists_universal_neck_recenter_constants
  refine ⟨c, hc, δ₀, hδ₀, ?_⟩
  intro M _ _ _ _ _ g k hk δ hδ hδle N side
  obtain ⟨hbuffer, N', hmark, hchart, hcenter, hscale⟩ := H M g k hk δ hδ hδle N side
  refine ⟨⟨hbuffer, N', hmark, ?_, hcenter, hscale⟩⟩
  intro x
  exact hchart x

end DifferentialGeometry.Geometry.Neck
