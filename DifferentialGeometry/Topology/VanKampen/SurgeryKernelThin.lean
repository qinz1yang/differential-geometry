module

public import DifferentialGeometry.Topology.FundamentalGroup.SimplyConnectedComponents
public import DifferentialGeometry.Topology.VanKampen.DisjointSimplyConnectedCover

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace DifferentialGeometry.Topology.VanKampen

universe u v

theorem injective_of_thin_overlap {Y : Type u} [TopologicalSpace Y] (U W : Set Y)
    (hU : IsOpen U) (hW : IsOpen W) (hcover : U ∪ W = univ) [PathConnectedSpace U]
    {ι : Type v} (V : ι → Set Y) (hV : ∀ i, IsOpen (V i))
    (hdisj : Pairwise fun i j => Disjoint (V i) (V j))
    (hsc : ∀ i, SimplyConnectedSpace (V i)) (hUW : U ∩ W = ⋃ i, V i) (x : U) :
    Function.Injective (FundamentalGroup.map (subsetToAmbient U) x) := by
  refine injective_fundamentalGroup_map_of_open_cover_of_overlap_components U W hU hW hcover
    ?_ x
  intro a b
  exact subsingleton_pathHomotopicQuotient_of_homotopyEquiv
    (Homeomorph.setCongr hUW).toHomotopyEquiv
    (subsingleton_pathHomotopicQuotient_iUnion_of_pairwise_disjoint V hV hdisj hsc) a b

end DifferentialGeometry.Topology.VanKampen
