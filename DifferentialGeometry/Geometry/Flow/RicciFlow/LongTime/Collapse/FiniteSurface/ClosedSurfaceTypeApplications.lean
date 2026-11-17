module

public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.ClosedSurfaceTypeApplications
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.ClosedSurfaceType

@[expose] public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]

theorem roundTwoSphere_finiteSurface_sphere : Nonempty (S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) := by
  have :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 3)) (r := 1) (by norm_num))
  have : Nonempty S2 := ConnectedSpace.toNonempty
  let x : S2 := Classical.arbitrary _
  obtain ⟨v, w, hvw⟩ :=
    exists_linearIndependent_pair_of_finrank_eq_two (I := 𝓡 2) finrank_euclideanSpace_fin x
  exact finiteSurface_sphere_of_sectionalCurvature_pos (sphereOrientation 2 (by norm_num))
    le_rfl (MetricSmoothing.SmoothRiemannianMetric.toMetric2 roundTwoSphereShrinkerMetric)
    (fun y a b => (MetricSmoothing.sectionalCurvature_toMetric2 roundTwoSphereShrinkerMetric y a b).symm ▸
      MetricSmoothing.sectionalCurvature_nonneg_of_sectionalBoundedBelow_zero
        roundTwoSphereShrinkerMetric roundTwoSphereShrinkerMetric_sectionalBoundedBelow_zero y a b)
    (DifferentialGeometry.Geometry.roundTwoSphereShrinkerMetric_sectionalCurvature_pos x hvw)

end DifferentialGeometry.Geometry.Collapse
