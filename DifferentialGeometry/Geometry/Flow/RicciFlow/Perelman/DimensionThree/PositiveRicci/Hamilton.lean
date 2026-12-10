module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.DimensionThree.PositiveRicci.Classification
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceForm
public import DifferentialGeometry.Topology.ThreeManifold.Closed
public import DifferentialGeometry.Geometry.Curvature.SphericalCover
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace RicciFlow.Perelman.DimensionThree.PositiveRicci


open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Topology.ThreeManifold

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [I.Boundaryless] [NeZero (Module.finrank Real E)] in
theorem hamilton_positive_ricci
    (hM : isClosedThreeManifold (I := I) (M := M))
    (hpos : admitsPositiveRicci (I := I) (M := M)) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) ∧
      isSphericalSpaceForm (I := I) (M := M) := by
  have : I.Boundaryless := hM.2.2.1
  have : NeZero (Module.finrank Real E) := ⟨by
    rw [hM.2.2.2]; norm_num⟩
  have hconst :
      admitsConstantPositiveSectionalCurvature (I := I) (M := M) :=
    hamilton_admits_constant_positive_sectional_curvature
      (I := I) (M := M) hM hpos
  exact ⟨hconst,
    (constant_positive_sectional_curvature_iff_spherical_space_form
      (I := I) (M := M) hM).1 hconst⟩


end RicciFlow.Perelman.DimensionThree.PositiveRicci
end DifferentialGeometry

section Cover

open Manifold
open scoped ContDiff

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [SigmaCompactSpace M]

theorem exists_spherical_cover_of_admits_positive_ricci
    (hM : isClosedThreeManifold (I := 𝓡 3) (M := M))
    (hpos : admitsPositiveRicci (I := 𝓡 3) (M := M)) :
    (∃ p : SphereThree → M, IsCoveringMap p ∧ Function.Surjective p ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) ∧
      ∀ x : M, Finite (FundamentalGroup M x) := by
  exact exists_spherical_cover_of_admits_constant_positive_sectional_curvature hM
    (DifferentialGeometry.RicciFlow.Perelman.DimensionThree.PositiveRicci.hamilton_positive_ricci
      (I := 𝓡 3) (M := M) hM hpos).1

end DifferentialGeometry.Geometry

end Cover
