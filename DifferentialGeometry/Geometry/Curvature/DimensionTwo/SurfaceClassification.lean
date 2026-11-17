module

public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SectionalCurvature
public import DifferentialGeometry.Topology.Manifold.ClosedOriented
public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.ClosedSurfaceType
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface.SurfaceTypes
public import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectional

@[expose] public section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

universe u

theorem closedOrientedSurface_sphere_or_flat_torus
    (Z : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 2)
    {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2
      (TangentSpace (𝓡 2) : Z.Carrier → Type _))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    Nonempty (Z.Carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) ∨
      (Nonempty (Z.Carrier ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ T2) ∧
        ∀ x (v w : TangentSpace (𝓡 2) x), k.sectionalCurvature x v w = 0) :=
  DifferentialGeometry.Geometry.Collapse.finiteSurface_sphere_or_flat_torus Z.orientation hn k hK

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]

theorem finiteSurface_compact_types (o : ManifoldOrientation (𝓡 2) Z 2) {n : ℕ∞ω}
    (hn : (2 : ℕ∞ω) ≤ n)
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : Z → Type _))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    Nonempty (Z ≃ₜ S2) ∨
      (Nonempty (Z ≃ₜ T2) ∧ ∀ x (v w : TangentSpace (𝓡 2) x), k.sectionalCurvature x v w = 0) := by
  rcases DifferentialGeometry.Geometry.Collapse.finiteSurface_sphere_or_flat_torus o hn k hK with hS | ⟨hT, hflat⟩
  · obtain ⟨Φ⟩ := hS
    exact Or.inl ⟨Φ.toHomeomorph⟩
  · obtain ⟨Φ⟩ := hT
    exact Or.inr ⟨⟨Φ.toHomeomorph⟩, hflat⟩

theorem smoothSurface_sphere_or_flat_torus (o : ManifoldOrientation (𝓡 2) Z 2)
    (g : SmoothRiemannianMetric (𝓡 2) Z) (hg : SectionalBoundedBelow g 0) :
    Nonempty (Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) ∨
      (Nonempty (Z ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ T2) ∧
        ∀ x (v w : TangentSpace (𝓡 2) x), g.sectionalCurvature x v w = 0) :=
  DifferentialGeometry.Geometry.Collapse.finiteSurface_sphere_or_flat_torus o (by simp) g
    (DifferentialGeometry.Geometry.MetricSmoothing.sectionalCurvature_nonneg_of_sectionalBoundedBelow_zero g hg)

variable {Z : Type*} [MetricSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [RiemannianBundle (fun x : Z => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) Z]
  [CompleteSpace Z] [ConnectedSpace Z]

theorem finiteSurface_noncompact_plane_or_cylinder [NoncompactSpace Z]
    (o : ManifoldOrientation (𝓡 2) Z 2) {r : ℕ∞}
    (k : ContMDiffRiemannianMetric (𝓡 2) ((r : ℕ∞ω) + 1) E2 (TangentSpace (𝓡 2) : Z → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : Z) (w : TangentSpace (𝓡 2) x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (k.inner x w w)))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    Nonempty (Z ≃ₜ E2) ∨ Nonempty (Z ≃ₜ AddCircle (1 : ℝ) × ℝ) := by
  have htypes := DifferentialGeometry.Geometry.Collapse.finiteSurface_types o k hr hnorm hK
  rcases htypes with ⟨hc, -⟩ | ⟨-, h⟩
  · exact absurd hc (not_compactSpace_iff.mpr inferInstance)
  · exact h

end DifferentialGeometry.Geometry
