module

public import DifferentialGeometry.Topology.SphereSeparation.Incidence
public import DifferentialGeometry.Topology.SphereSeparation.LocalNormalForm
import all DifferentialGeometry.Topology.SphereSeparation.LocalNormalForm

@[expose] public section

set_option autoImplicit false

open Function Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

namespace EmbeddedSphereNormalChart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
  {e : SphereTwo → N} {x : SphereTwo}

private noncomputable def toGeneralChart (c : EmbeddedSphereNormalChart e x) :
    DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart
      (m := 2) e x :=
  { normalForm := c.normalForm
    neighborhood := c.neighborhood
    isOpen_neighborhood := c.isOpen_neighborhood
    image_mem_neighborhood := c.image_mem_neighborhood
    neighborhood_subset_codChart_source := c.neighborhood_subset_codChart_source
    tangent_mem_domChart_target := c.tangent_mem_domChart_target
    neighborhood_inter_range_subset_image := c.neighborhood_inter_range_subset_image }

private theorem central_subset_closure_half
    (c : EmbeddedSphereNormalChart e x) (sign : ℝ)
    (hsign : sign = 1 ∨ sign = -1) :
    c.neighborhood ∩ Set.range e ⊆
      closure (c.neighborhood ∩
        {y | 0 < sign * c.normalCoordinate y}) := by
  have h := (toGeneralChart c).central_subset_closure_half sign hsign
  simpa [toGeneralChart, normalCoordinate,
    DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.normalCoordinate]
    using h

theorem central_subset_closure_positiveHalf
    (c : EmbeddedSphereNormalChart e x) :
    c.neighborhood ∩ Set.range e ⊆ closure c.positiveHalf := by
  simpa only [positiveHalf, one_mul] using
    c.central_subset_closure_half 1 (Or.inl rfl)

theorem central_subset_closure_negativeHalf
    (c : EmbeddedSphereNormalChart e x) :
    c.neighborhood ∩ Set.range e ⊆ closure c.negativeHalf := by
  have h := c.central_subset_closure_half (-1) (Or.inr rfl)
  simpa only [negativeHalf, neg_mul, one_mul, neg_pos] using h

end EmbeddedSphereNormalChart

theorem locallyTwoSided_range_of_isSmoothEmbedding
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    {e : SphereTwo → N}
    (he : Manifold.IsSmoothEmbedding (𝓡 2)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) :
    LocallyTwoSided (Set.range e) := by
  intro y hy
  rcases hy with ⟨x, rfl⟩
  obtain ⟨c, hpos, hneg⟩ :=
    exists_embeddedSphereNormalChart_connected_halves he x
  exact ⟨{
    neighborhood := c.neighborhood
    negative := c.negativeHalf
    positive := c.positiveHalf
    isOpen_neighborhood := c.isOpen_neighborhood
    mem_neighborhood := c.image_mem_neighborhood
    isConnected_negative := hneg
    isConnected_positive := hpos
    disjoint := c.disjoint_positiveHalf_negativeHalf.symm
    punctured_eq := c.neighborhood_diff_range_eq_halves.trans
      (union_comm _ _)
    central_subset_closure_negative :=
      c.central_subset_closure_negativeHalf
    central_subset_closure_positive :=
      c.central_subset_closure_positiveHalf
  }⟩

end DifferentialGeometry.Topology.SphereSeparation
