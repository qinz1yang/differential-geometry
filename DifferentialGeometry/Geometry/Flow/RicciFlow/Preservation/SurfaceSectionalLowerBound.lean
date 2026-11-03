module

public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SectionalScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.ScalarMinimum

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M]

theorem sectionalBoundedBelow_preserved_of_finrank_eq_two
    (hdim : Module.finrank ℝ E = 2) {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b c : ℝ}
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hinit : SectionalBoundedBelow (S.base.metric a) c) :
    ∀ t ∈ Icc a b, SectionalBoundedBelow (S.base.metric t) c := by
  have h0 := (sectionalBoundedBelow_iff_two_mul_le_scalar_of_finrank_eq_two hdim).1 hinit
  intro t ht
  refine (sectionalBoundedBelow_iff_two_mul_le_scalar_of_finrank_eq_two hdim).2 fun x => ?_
  exact scalar_lower_bound_of_compact S hS hslab hregular (c := 2 * c) h0 t ht x

end DifferentialGeometry.RicciFlow
