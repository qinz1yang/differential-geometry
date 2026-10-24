import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialMap
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexCollapse

open Set

namespace Geometry

namespace SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def imageSubcomplex (T : SimplicialComplex ℝ E) (A : SimplicialComplex ℝ F)
    (φ : E → F) : SimplicialComplex ℝ F where
  faces := {t | t ∈ A.faces ∧ ∃ s ∈ T.faces, (t : Set F) ⊆ φ '' (s : Set E)}
  isRelLowerSet_faces := by
    rintro t ⟨ht, s, hs, hts⟩
    refine ⟨A.nonempty_of_mem_faces ht, fun g hgt hg => ⟨A.down_closed ht hgt hg, s, hs, ?_⟩⟩
    exact (Finset.coe_subset.mpr hgt).trans hts
  indep h := A.indep h.1
  inter_subset_convexHull h₁ h₂ := A.inter_subset_convexHull h₁.1 h₂.1

theorem imageSubcomplex_faces_subset (T : SimplicialComplex ℝ E)
    (A : SimplicialComplex ℝ F) (φ : E → F) :
    (T.imageSubcomplex A φ).faces ⊆ A.faces := fun _ ht => ht.1

theorem imageSubcomplex_space [FiniteDimensional ℝ E]
    (T : SimplicialComplex ℝ E) (A : SimplicialComplex ℝ F) (φ : E → F)
    (hface : ∀ s ∈ T.faces, ∃ t ∈ A.faces, (t : Set F) = φ '' (s : Set E)) :
    (T.imageSubcomplex A φ).space =
      DifferentialGeometry.Topology.PiecewiseLinear.simplicialMap T φ '' T.space := by
  classical
  apply Subset.antisymm
  · intro y hy
    obtain ⟨t, ⟨-, s, hs, hts⟩, hyt⟩ := mem_space_iff.mp hy
    have hy' : y ∈ convexHull ℝ (φ '' (s : Set E)) := convexHull_mono hts hyt
    rw [← Finset.coe_image,
      ← DifferentialGeometry.Topology.PiecewiseLinear.image_convexHull_simplicialMap_of_finiteDimensional
        T φ hs] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨x, T.convexHull_subset_space hs hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, hts⟩ := hface s hs
    have hmem : DifferentialGeometry.Topology.PiecewiseLinear.simplicialMap T φ x ∈
        convexHull ℝ (t : Set F) := by
      rw [hts, ← Finset.coe_image,
        ← DifferentialGeometry.Topology.PiecewiseLinear.image_convexHull_simplicialMap_of_finiteDimensional
          T φ hs]
      exact mem_image_of_mem _ hxs
    exact (T.imageSubcomplex A φ).convexHull_subset_space ⟨ht, s, hs, hts.subset⟩ hmem

end SimplicialComplex

end Geometry
