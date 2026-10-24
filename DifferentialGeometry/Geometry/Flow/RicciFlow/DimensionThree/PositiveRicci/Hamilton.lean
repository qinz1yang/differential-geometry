import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Classification
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceForm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.DimensionThree.PositiveRicci.Classification
import DifferentialGeometry.Geometry.Curvature.Metric.Conditions
import DifferentialGeometry.Topology.ThreeManifold.Closed

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace RicciFlow
namespace HamiltonPositiveRicci

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] in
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

end HamiltonPositiveRicci
end RicciFlow
end DifferentialGeometry
