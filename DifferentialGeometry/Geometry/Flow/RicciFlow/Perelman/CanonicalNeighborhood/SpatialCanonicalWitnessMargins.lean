module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def HasMargins {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps C1 C2 : ℝ}
    {x : M} (W : SpatialCanonicalWitness g eps C1 C2 x) (m : ℝ) : Prop :=
  ((∃ n, W.alternative = SpatialCanonicalAlternative.neck n) ∨ ∃ c d, W.alternative = SpatialCanonicalAlternative.cap c d) ∧
    (1 + m) / Real.sqrt (metricScalarAt g x) ≤ W.radius ∧
    riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x ((1 + m) * W.radius) ⊆ W.domain.carrier ∧
    W.domain.carrier ⊆ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x ((2 - m) * W.radius) ∧
    ∀ c d, W.alternative = SpatialCanonicalAlternative.cap c d →
      ∀ y ∈ c.tube, (10000 + m) / Real.sqrt (metricScalarAt g x) ≤ Neck.metricDistance g x y

variable {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps C1 C2 m : ℝ} {x : M}

theorem HasMargins.enlarge_constants
    {W : SpatialCanonicalWitness g eps C1 C2 x} (h : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.HasMargins W m)
    {C1' C2' : ℝ} (h1 : C1 ≤ C1') (h2 : C2 ≤ C2') :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.HasMargins (W.enlargeConstants h1 h2) m := by
  obtain ⟨hshape, hrad, hin, hout, hdeep⟩ := h
  have halt : (W.enlargeConstants h1 h2).alternative =
      W.alternative.monoConstant (zero_lt_one.trans_le W.one_le_comparison_constant) h2
        W.Q_pos.le := rfl
  refine ⟨?_, hrad, hin, hout, ?_⟩
  · rw [halt]
    rcases hshape with ⟨n, hn⟩ | ⟨c, d, hcd⟩
    · exact Or.inl ⟨n, by rw [hn]; rfl⟩
    · exact Or.inr ⟨c, d, by rw [hcd]; rfl⟩
  · intro c d heq
    rw [halt] at heq
    cases hW : W.alternative with
    | neck data =>
      rw [hW] at heq
      cases heq
    | cap data deep =>
      rw [hW] at heq
      change SpatialCanonicalAlternative.cap data deep = SpatialCanonicalAlternative.cap c d
        at heq
      cases heq
      exact hdeep _ _ hW
    | positive whole data sec =>
      rw [hW] at heq
      cases heq
    | round whole data =>
      rw [hW] at heq
      cases heq

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
