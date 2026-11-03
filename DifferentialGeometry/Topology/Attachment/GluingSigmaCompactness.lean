module

public import Mathlib.Topology.Gluing
public import Mathlib.Topology.Compactness.SigmaCompact
public import DifferentialGeometry.Topology.Attachment.TransitionGluing

@[expose] public section

open Set

namespace TopCat.GlueData

universe u
variable (D : TopCat.GlueData.{u})

theorem sigmaCompactSpace [Countable D.J] [∀ i, SigmaCompactSpace (D.U i)] :
    SigmaCompactSpace D.toGlueData.glued := by
  rw [← isSigmaCompact_univ_iff]
  rw [← Set.range_eq_univ.mpr (D.isOpenQuotientMap_sigma_ι).surjective]
  exact isSigmaCompact_range (D.isOpenQuotientMap_sigma_ι).continuous

end TopCat.GlueData
