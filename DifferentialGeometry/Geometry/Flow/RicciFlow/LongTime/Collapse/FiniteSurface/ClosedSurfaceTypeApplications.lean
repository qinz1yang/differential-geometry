module

public import DifferentialGeometry.Geometry.Comparison.SurfaceFlatOrPositiveApplications
public import DifferentialGeometry.Geometry.Curvature.Surface.PeriodicGaussBonnetBinding
public import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectional
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereProduct
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceTopology
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.ClosedSurfaceType

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface

public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface

universe u

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

theorem closedOrientedSurface_sphere_or_flat_torus (Z : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 2)
    {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : Z.Carrier → Type _))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    Nonempty (Z.Carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) ∨
      (Nonempty (Z.Carrier ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ T2) ∧
        ∀ x (v w : TangentSpace (𝓡 2) x), k.sectionalCurvature x v w = 0) :=
  finiteSurface_sphere_or_flat_torus Z.orientation hn k hK

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]

theorem finiteSurface_compact_types (o : ManifoldOrientation (𝓡 2) Z 2) {n : ℕ∞ω}
    (hn : (2 : ℕ∞ω) ≤ n)
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : Z → Type _))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    Nonempty (Z ≃ₜ S2) ∨
      (Nonempty (Z ≃ₜ T2) ∧ ∀ x (v w : TangentSpace (𝓡 2) x), k.sectionalCurvature x v w = 0) := by
  rcases finiteSurface_sphere_or_flat_torus o hn k hK with hS | ⟨hT, hflat⟩
  · obtain ⟨Φ⟩ := hS
    exact Or.inl ⟨Φ.toHomeomorph⟩
  · obtain ⟨Φ⟩ := hT
    exact Or.inr ⟨⟨Φ.toHomeomorph⟩, hflat⟩

theorem smoothSurface_sphere_or_flat_torus (o : ManifoldOrientation (𝓡 2) Z 2)
    (g : SmoothRiemannianMetric (𝓡 2) Z) (hg : SectionalBoundedBelow g 0) :
    Nonempty (Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) ∨
      (Nonempty (Z ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ T2) ∧
        ∀ x (v w : TangentSpace (𝓡 2) x), g.sectionalCurvature x v w = 0) :=
  finiteSurface_sphere_or_flat_torus o (by simp) g
    (DifferentialGeometry.Geometry.Metric.Approximation.sectionalCurvature_nonneg_of_sectionalBoundedBelow_zero g hg)

private theorem roundTwoSphere_finiteSurface_sphere : Nonempty (S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) := by
  have :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 3)) (r := 1) (by norm_num))
  have : Nonempty S2 := ConnectedSpace.toNonempty
  let x : S2 := Classical.arbitrary _
  obtain ⟨v, w, hvw⟩ :=
    DimensionTwo.exists_linearIndependent_pair_of_finrank_eq_two (I := 𝓡 2) finrank_euclideanSpace_fin x
  exact finiteSurface_sphere_of_sectionalCurvature_pos (sphereOrientation 2 (by norm_num))
    le_rfl (DifferentialGeometry.Geometry.Metric.Approximation.toMetric2 roundTwoSphereShrinkerMetric)
    (fun y a b => (DifferentialGeometry.Geometry.Metric.Approximation.sectionalCurvature_toMetric2 roundTwoSphereShrinkerMetric y a b).symm ▸
      DifferentialGeometry.Geometry.Metric.Approximation.sectionalCurvature_nonneg_of_sectionalBoundedBelow_zero
        roundTwoSphereShrinkerMetric roundTwoSphereShrinkerMetric_sectionalBoundedBelow_zero y a b)
    (DifferentialGeometry.Geometry.roundTwoSphereShrinkerMetric_sectionalCurvature_pos x hvw)

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface
