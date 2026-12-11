module

public import DifferentialGeometry.Topology.FundamentalGroup.Retraction
public import DifferentialGeometry.Topology.Homotopy.ConvexProduct

public section

noncomputable section

open Topology Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology

theorem fundamentalGroup_map_real_level_bijective
    {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {Y Z : Set X} (c : (M × ℝ) ≃ₜ Y) (t : ℝ)
    (hZ : range (fun x => (c (x, t) : X)) = Z) (hZY : Z ⊆ Y) (x : Z) :
    Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hZY, continuous_inclusion hZY⟩ : C(Z, Y)) x) := by
  let f : M → X := fun p => (c (p, t) : X)
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp
    (c.isEmbedding.comp (isEmbedding_prodMkLeft t))
  let eZ := hf.toHomeomorph.trans (Homeomorph.setCongr hZ)
  let ep := (Homeomorph.refl M).prodCongr (Homeomorph.Set.univ ℝ).symm
  let e := (c.symm.toHomotopyEquiv.trans (ep.toHomotopyEquiv.trans
    (DifferentialGeometry.Topology.Homotopy.HomotopyEquiv.productConvex M convex_univ ⟨t, mem_univ t⟩))).trans
      eZ.toHomotopyEquiv
  apply bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse e
  intro z
  have hz : (z : X) ∈ range (fun p => (c (p, t) : X)) := by
    rw [hZ]
    exact z.property
  obtain ⟨p, hp⟩ := hz
  have hiz : Set.inclusion hZY z = c (p, t) := Subtype.ext hp.symm
  apply Subtype.ext
  change (c ((c.symm (Set.inclusion hZY z)).1, t) : X) = z
  rw [hiz, c.symm_apply_apply]
  exact hp

end DifferentialGeometry.Topology
