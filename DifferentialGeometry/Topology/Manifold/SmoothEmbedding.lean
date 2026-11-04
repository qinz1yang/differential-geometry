module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem range_subset_interior_of_boundary_subset_interior {n : ℕ}
    {H H' M N : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} (hf : ContMDiff I J ∞ f)
    (hbij : ∀ x, Bijective (mfderiv I J f x))
    (h : f '' I.boundary M ⊆ J.interior N) :
    range f ⊆ J.interior N := by
  rintro _ ⟨x, rfl⟩
  by_cases hx : I.IsInteriorPoint x
  · exact (hf.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (hbij x).2 hx
  · exact h ⟨x, I.isBoundaryPoint_iff_not_isInteriorPoint x |>.mpr hx, rfl⟩

end DifferentialGeometry.Topology.Manifold
