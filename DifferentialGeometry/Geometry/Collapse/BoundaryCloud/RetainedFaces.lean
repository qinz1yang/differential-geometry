module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

set_option autoImplicit false
open Set

namespace DifferentialGeometry.Geometry.Collapse.BoundaryCloud

theorem mem_preimage_iff_of_fiber {M H B K : Type*} {E : M → H} (π : H → B) {J : H → K}
    (J' : B → K) (hJ : ∀ h, J h = J' (π h)) {T : Set K} {p q : M} (hpq : π (E p) = π (E q)) :
    p ∈ E ⁻¹' (J ⁻¹' T) ↔ q ∈ E ⁻¹' (J ⁻¹' T) := by
  simp only [mem_preimage, hJ, hpq]

variable {M : Type*} [TopologicalSpace M]

theorem eq_of_isClosed_of_isOpen_subtype {Hs F : Set M} (hFH : F ⊆ Hs) (hconn : IsConnected Hs)
    (hne : F.Nonempty) (hclosed : IsClosed F)
    (hopen : IsOpen ((Subtype.val : Hs → M) ⁻¹' F)) : F = Hs := by
  have : ConnectedSpace Hs := isConnected_iff_connectedSpace.mp hconn
  obtain ⟨x, hx⟩ := hne
  have hclopen : IsClopen ((Subtype.val : Hs → M) ⁻¹' F) :=
    ⟨hclosed.preimage continuous_subtype_val, hopen⟩
  have huniv := hclopen.eq_univ ⟨⟨x, hFH hx⟩, hx⟩
  refine Subset.antisymm hFH fun y hy => ?_
  have : (⟨y, hy⟩ : Hs) ∈ (Subtype.val : Hs → M) ⁻¹' F := by rw [huniv]; exact mem_univ _
  exact this

theorem union_union_compl_interior (Z C : Set M) : Z ∪ C ∪ (interior (Z ∪ C))ᶜ = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ interior (Z ∪ C)
  · exact Or.inl (interior_subset hx)
  · exact Or.inr hx

theorem disjoint_compl_interior_of_isOpen_subset {Z C N : Set M} (hN : IsOpen N) (hNC : N ⊆ C) :
    Disjoint N (interior (Z ∪ C))ᶜ :=
  disjoint_compl_right_iff_subset.mpr
    (interior_maximal (hNC.trans subset_union_right) hN)

theorem isCompact_compl_interior [CompactSpace M] (S : Set M) : IsCompact (interior S)ᶜ :=
  isOpen_interior.isClosed_compl.isCompact

end DifferentialGeometry.Geometry.Collapse.BoundaryCloud
