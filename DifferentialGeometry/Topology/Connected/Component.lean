module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Homeomorph.Lemmas
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem Homeomorph.image_connectedComponentIn_eq_of_mem_connectedComponentIn
    {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X) {S T : Set X} (hST : h '' S = T)
    {x : X} (hxS : x ∈ S) (hmem : h x ∈ connectedComponentIn T x) :
    h '' connectedComponentIn S x = connectedComponentIn T (h x) := by
  rw [Homeomorph.image_connectedComponentIn h hxS, ← connectedComponentIn_eq hmem, hST]
  exact (connectedComponentIn_eq hmem).symm

theorem exists_component_of_contractibleLoop {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] [CompactSpace X]
    (γ : C(DifferentialGeometry.RicciFlow.Surgery.Topology.Circle, X))
    (hγ : DifferentialGeometry.RicciFlow.Surgery.Topology.IsContractibleLoop γ) :
    ∃ U : TopologicalSpace.Opens X,
      (U : Set X) = connectedComponent (γ 0) ∧ IsClosed (U : Set X) ∧
      IsCompact (U : Set X) ∧ IsConnected (U : Set X) ∧
      (∀ θ, γ θ ∈ (U : Set X)) ∧
      (∀ u : C(closedDisk, X),
        (∀ θ, u (diskBoundary θ) ∈ (U : Set X)) → ∀ z, u z ∈ U) ∧
      ∃ γ₀ : C(DifferentialGeometry.RicciFlow.Surgery.Topology.Circle, U),
        (∀ θ, (γ₀ θ : X) = γ θ) ∧
          DifferentialGeometry.RicciFlow.Surgery.Topology.IsContractibleLoop γ₀ := by
  let U : TopologicalSpace.Opens X :=
    ⟨connectedComponent (γ 0), isOpen_connectedComponent⟩
  have hγnull : ContinuousMap.Nullhomotopic γ := hγ
  refine ⟨U, rfl, isClosed_connectedComponent (x := γ 0), ?_,
    isConnected_connectedComponent, ?_, ?_, ?_⟩
  · exact (isClosed_connectedComponent (x := γ 0)).isCompact
  · intro θ
    exact loop_mem_component γ θ
  · intro u hu z
    change u z ∈ connectedComponent (γ 0)
    have hpre : IsPreconnected (range u) := isPreconnected_range u.continuous
    have hsub : range u ⊆ connectedComponent (u (diskBoundary 0)) :=
      hpre.subset_connectedComponent (mem_range_self _)
    have heq : connectedComponent (u (diskBoundary 0)) = connectedComponent (γ 0) :=
      (connectedComponent_eq (hu 0)).symm
    exact heq ▸ hsub (mem_range_self z)
  · refine ⟨loopInComponent γ, ?_, ?_⟩
    · intro θ
      rfl
    · exact loopInComponent_nullhomotopic γ hγnull

theorem subsingleton_of_pathConnectedSpace_of_totallyDisconnectedSpace {X : Type*}
    [TopologicalSpace X] [PathConnectedSpace X] [TotallyDisconnectedSpace X] :
    Subsingleton X :=
  subsingleton_of_preconnected_totallyDisconnected

theorem image_connectedComponentIn_of_isEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y} (he : Topology.IsEmbedding e) (S : Set X) (x : X) :
    e '' connectedComponentIn S x = connectedComponentIn (e '' S) (e x) := by
  by_cases hx : x ∈ S
  · apply Subset.antisymm
    · refine (isPreconnected_connectedComponentIn.image e he.continuous.continuousOn)
        |>.subset_connectedComponentIn (mem_image_of_mem e (mem_connectedComponentIn hx))
        (image_mono (connectedComponentIn_subset S x))
    · have hsub : connectedComponentIn (e '' S) (e x) ⊆ range e :=
        (connectedComponentIn_subset _ _).trans (image_subset_range e S)
      have hpre : IsPreconnected (e ⁻¹' connectedComponentIn (e '' S) (e x)) := by
        rw [← he.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
        exact isPreconnected_connectedComponentIn
      have hS : e ⁻¹' connectedComponentIn (e '' S) (e x) ⊆ S := by
        intro z hz
        obtain ⟨w, hw, hwz⟩ := connectedComponentIn_subset _ _ hz
        rwa [← he.injective hwz]
      have hxmem : x ∈ e ⁻¹' connectedComponentIn (e '' S) (e x) :=
        mem_connectedComponentIn (mem_image_of_mem e hx)
      have h := hpre.subset_connectedComponentIn hxmem hS
      calc connectedComponentIn (e '' S) (e x)
          = e '' (e ⁻¹' connectedComponentIn (e '' S) (e x)) :=
            (image_preimage_eq_of_subset hsub).symm
        _ ⊆ e '' connectedComponentIn S x := image_mono h
  · rw [connectedComponentIn_eq_empty hx, image_empty, connectedComponentIn_eq_empty]
    rintro ⟨w, hw, hwx⟩
    exact hx (he.injective hwx ▸ hw)


theorem range_eq_connectedComponentIn {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f)
    {S : Set Y} {y₀ : Y} (hy₀ : y₀ ∈ range f) (hS : range f ⊆ S)
    (hopen : ∀ x, ∃ O, IsOpen O ∧ f x ∈ O ∧ O ∩ S ⊆ range f) :
    range f = connectedComponentIn S y₀ := by
  refine subset_antisymm ((isConnected_range hf).isPreconnected.subset_connectedComponentIn hy₀ hS)
    ?_
  choose O hO hxO hOS using hopen
  set W := ⋃ x, O x with hW
  have hWo : IsOpen W := isOpen_iUnion hO
  have hcl : IsClosed (range f) := (isCompact_range hf).isClosed
  have hR := (isPreconnected_connectedComponentIn (F := S) (x := y₀))
  rcases isPreconnected_iff_subset_of_disjoint.mp hR W (range f)ᶜ hWo hcl.isOpen_compl
    (fun y hy => by
      by_cases hy : y ∈ range f
      · obtain ⟨x, rfl⟩ := hy
        exact Or.inl (mem_iUnion.mpr ⟨x, hxO x⟩)
      · exact Or.inr hy)
    (by
      ext y
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hyR hyW hyc
      obtain ⟨x, hx⟩ := mem_iUnion.mp hyW
      exact hyc (hOS x ⟨hx, connectedComponentIn_subset S y₀ hyR⟩)) with h | h
  · intro y hy
    obtain ⟨x, hx⟩ := mem_iUnion.mp (h hy)
    exact hOS x ⟨hx, connectedComponentIn_subset S y₀ hy⟩
  · exact absurd hy₀ (h (mem_connectedComponentIn (hS hy₀)))

end DifferentialGeometry.Topology
