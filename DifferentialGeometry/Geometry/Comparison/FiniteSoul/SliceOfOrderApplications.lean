module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SliceOfOrder

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold Bundle
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem maxSliceDimOfOrder_of_isOpen {k : ℕ∞} {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    maxSliceDimOfOrder I (k : WithTop ℕ∞) U = Module.finrank ℝ E :=
  le_antisymm (maxSliceDimOfOrder_le U)
    (le_maxSliceDimOfOrder ⟨U, hne, subset_rfl, IsEmbeddedSliceOfOrder.of_isOpen hU⟩)

theorem maxSliceLocusOfOrder_of_isOpen {k : ℕ∞} {U : Set M} (hU : IsOpen U) :
    maxSliceLocusOfOrder I (k : WithTop ℕ∞) U = U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact Subset.antisymm maxSliceLocusOfOrder_subset (empty_subset _)
  refine Subset.antisymm maxSliceLocusOfOrder_subset (subset_maxSliceLocusOfOrder subset_rfl ?_)
  rw [maxSliceDimOfOrder_of_isOpen hU hne]
  exact IsEmbeddedSliceOfOrder.of_isOpen hU

theorem relBoundaryOfOrder_of_isOpen {k : ℕ∞} {U : Set M} (hU : IsOpen U) :
    relBoundaryOfOrder I (k : WithTop ℕ∞) U = ∅ :=
  relBoundaryOfOrder_eq_empty_iff.2 (maxSliceLocusOfOrder_of_isOpen hU)

theorem isTotallyGeodesicFinite_univ [T2Space M] {r : ℕ∞} (hr : 1 ≤ r)
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _)) :
    IsTotallyGeodesicFinite g (univ : Set M) :=
  IsTotallyGeodesicFinite.of_isOpen hr g isOpen_univ

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
theorem isEmbeddedSliceOfOrder_affineSubspace_of_smooth {k : ℕ∞} (A : AffineSubspace ℝ E)
    [FiniteDimensional ℝ A.direction] :
    IsEmbeddedSliceOfOrder 𝓘(ℝ, E) (k : WithTop ℕ∞) (Module.finrank ℝ A.direction) (A : Set E) :=
  IsEmbeddedSliceOfOrder.of_isEmbeddedSlice
    (isEmbeddedSliceOfOrder_top_iff.1 (IsEmbeddedSliceOfOrder.of_affineSubspace A))

end DifferentialGeometry.Geometry.FiniteSoul
