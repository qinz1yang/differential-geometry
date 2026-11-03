module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.UnitInterval
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion

@[expose] public section

namespace DifferentialGeometry.Topology

open Set unitInterval
open scoped ContinuousMap

variable {X : Type*} [TopologicalSpace X]

theorem IsSimplyConnected.paths_homotopic_in_ambient {s : Set X}
    (hs : IsSimplyConnected s) {x y : X} (p q : Path x y)
    (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) : p.Homotopic q := by
  let x' : s := ⟨x, p.source ▸ hp 0⟩
  let y' : s := ⟨y, p.target ▸ hp 1⟩
  let p' : Path x' y' :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let q' : Path x' y' :=
    { toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  have : SimplyConnectedSpace s := hs
  exact (SimplyConnectedSpace.paths_homotopic p' q').map ⟨Subtype.val, continuous_subtype_val⟩

set_option backward.isDefEq.respectTransparency false in
theorem simplyConnectedSpace_of_open_cover {U V : Set X}
    (hUo : IsOpen U) (hVo : IsOpen V) (hcover : U ∪ V = univ)
    (hU : IsSimplyConnected U) (hV : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) : SimplyConnectedSpace X := by
  obtain ⟨x₀, hx₀⟩ := hUV.nonempty
  let : SimplyConnectedSpace U := hU
  let : SimplyConnectedSpace V := hV
  let : PathConnectedSpace ↥(U ∩ V) := isPathConnected_iff_pathConnectedSpace.mp hUV
  exact DifferentialGeometry.Topology.VanKampen.simplyConnectedSpace_of_open_cover
    U V hUo hVo hcover x₀ hx₀

theorem isSimplyConnected_union_of_isOpen {U V : Set X}
    (hUo : IsOpen U) (hVo : IsOpen V)
    (hU : IsSimplyConnected U) (hV : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) : IsSimplyConnected (U ∪ V) := by
  let f : (U ∪ V : Set X) → X := Subtype.val
  have he (s : Set X) (hs : s ⊆ U ∪ V) :
      Nonempty ((f ⁻¹' s) ≃ₜ s) :=
    ⟨_root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (fun x hx => ⟨⟨x, hs hx⟩, rfl⟩)⟩
  have hsc (s : Set X) (hs : s ⊆ U ∪ V) (h : IsSimplyConnected s) :
      IsSimplyConnected (f ⁻¹' s) := by
    have : SimplyConnectedSpace s := h
    exact (he s hs).some.toHomotopyEquiv.simplyConnectedSpace
  apply simplyConnectedSpace_of_open_cover (U := f ⁻¹' U) (V := f ⁻¹' V)
    (hUo.preimage continuous_subtype_val) (hVo.preimage continuous_subtype_val)
  · ext x
    exact iff_true_intro x.property
  · exact hsc U subset_union_left hU
  · exact hsc V subset_union_right hV
  · rw [← preimage_inter]
    have : PathConnectedSpace (U ∩ V : Set X) :=
      isPathConnected_iff_pathConnectedSpace.mp hUV
    have := (he (U ∩ V) (inter_subset_left.trans subset_union_left)).some.symm.pathConnectedSpace
    exact isPathConnected_iff_pathConnectedSpace.mpr this

end DifferentialGeometry.Topology
