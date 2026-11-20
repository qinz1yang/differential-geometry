module

public import Mathlib.Analysis.Convex.Contractible
public import DifferentialGeometry.Topology.FundamentalGroup.SimplyConnectedComponents
public import DifferentialGeometry.Topology.VanKampen.FreeFactors.ThinOverlapGroups
public import DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation
public import DifferentialGeometry.Topology.Connected.RealLine

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContinuousMap
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.VanKampen
namespace DifferentialGeometry.Topology
universe u v

variable {S : Type v} [TopologicalSpace S] {X : Type u} [TopologicalSpace X]
  {e : S → X} (c : TwoSidedCollar e)

theorem collar_overlap_image : ((Set.range e)ᶜ : Set X) ∩ c.range =
    c.toFun '' ((univ : Set S) ×ˢ ({0}ᶜ : Set ℝ)) := by
  ext x
  constructor
  · rintro ⟨hx, p, rfl⟩
    refine ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩
    change p.2 ≠ 0
    intro ht
    apply hx
    exact ⟨p.1, (c.zero_eq p.1).symm.trans (congrArg c.toFun (Prod.ext rfl ht.symm))⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨c.toFun_mem_complement_of_ne_zero p.1 hp.2, ⟨p, rfl⟩⟩

noncomputable def collarOverlapHomeomorph :
    ↥(((Set.range e)ᶜ : Set X) ∩ c.range) ≃ₜ S × ({0}ᶜ : Set ℝ) :=
  (Homeomorph.setCongr (collar_overlap_image c)).trans
    ((c.isOpenEmbedding_toFun.toIsEmbedding.homeomorphImage
      ((univ : Set S) ×ˢ ({0}ᶜ : Set ℝ))).symm.trans
      ((Homeomorph.Set.prod univ ({0}ᶜ : Set ℝ)).trans
        ((Homeomorph.Set.univ S).prodCongr (Homeomorph.refl _))))

theorem collar_overlap_paths_thin [SimplyConnectedSpace S]
    (x y : ↥(((Set.range e)ᶜ : Set X) ∩ c.range)) :
    Subsingleton (Path.Homotopic.Quotient x y) :=
  subsingleton_pathHomotopicQuotient_of_homotopyEquiv
    (collarOverlapHomeomorph c).toHomotopyEquiv
    (subsingleton_pathHomotopicQuotient_prod (fun _ _ => inferInstance) subsingleton_pathHomotopicQuotient_puncturedReal) x y

theorem simplyConnectedSpace_collar_range [SimplyConnectedSpace S] :
    SimplyConnectedSpace c.range := by
  let e : S × ℝ ≃ₕ S :=
    ((ContinuousMap.HomotopyEquiv.refl S).prodCongr
      (ContractibleSpace.hequiv_unit ℝ).some).trans
        (Homeomorph.prodUnique S Unit).toHomotopyEquiv
  exact (c.homeomorphRange.symm.toHomotopyEquiv.trans e).simplyConnectedSpace

include c in
theorem isFreeFactor_collar_complement [CompactSpace S] [SimplyConnectedSpace S]
    [T2Space X] [PathConnectedSpace ((Set.range e)ᶜ : Set X)] (x : ((Set.range e)ᶜ : Set X)) :
    DifferentialGeometry.GroupTheory.IsFreeFactor (FundamentalGroup ((Set.range e)ᶜ : Set X) x)
      (FundamentalGroup X x.val) := by
  let : SimplyConnectedSpace c.range := simplyConnectedSpace_collar_range c
  let s : S := Classical.choice inferInstance
  let z : ↥(((Set.range e)ᶜ : Set X) ∩ c.range) :=
    ⟨c.toFun (s, -1), c.toFun_mem_complement_of_ne_zero s (by norm_num), ⟨(s, -1), rfl⟩⟩
  have h := isFreeFactor_fundamentalGroup_thinOverlap ((Set.range e)ᶜ : Set X) c.range z
    c.isOpen_complement c.isOpen_range c.complement_union_range (collar_overlap_paths_thin c)
  let p : Path (coreBase ((Set.range e)ᶜ : Set X) c.range z) x := PathConnectedSpace.somePath _ _
  exact h.congr (FundamentalGroup.fundamentalGroupMulEquivOfPath p)
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map continuous_subtype_val))

end DifferentialGeometry.Topology
