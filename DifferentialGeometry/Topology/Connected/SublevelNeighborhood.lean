module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Compactness.LocallyCompact
public import DifferentialGeometry.Topology.CompactSetConnectedNeighborhood

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_isOpen_isConnected_isCompact_closure_sublevel_subset
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [LocallyPathConnectedSpace X]
    {C : Set X} (hCopen : IsOpen C) (hCclosed : IsClosed C) (hCconn : IsConnected C)
    {f : X → ℝ} (_hf : Continuous f) {A : ℝ}
    (hK : IsCompact {x : X | x ∈ C ∧ f x ≤ A})
    (hne : ({x : X | x ∈ C ∧ f x ≤ A}).Nonempty) :
    ∃ U : Set X, IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧
      closure U ⊆ C ∧ {x : X | x ∈ C ∧ f x ≤ A} ⊆ U ∧
      ∀ x ∈ frontier (closure U), A < f x := by
  classical
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp hCconn
  let : LocallyPathConnectedSpace C := hCopen.locallyPathConnectedSpace
  let : LocallyCompactSpace C := hCopen.locallyCompactSpace
  let K : Set C := {y | f y ≤ A}
  have hK' : IsCompact K := by
    have hclosed : _root_.Topology.IsClosedEmbedding (Subtype.val : C → X) := by
      refine ⟨_root_.Topology.IsEmbedding.subtypeVal, ?_⟩
      have heq : range (Subtype.val : C → X) = C := by
        ext z
        exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
      rw [heq]
      exact hCclosed
    have h := hclosed.isCompact_preimage hK
    convert h using 1
    ext y
    simp [K]
  obtain ⟨x, hxK⟩ := hne
  let xC : C := ⟨x, hxK.1⟩
  obtain ⟨V, hVopen, hVconn, hxV, hKV, hVcompact⟩ :=
    DifferentialGeometry.exists_isOpen_isConnected_isCompact_closure_superset xC hK'
  let U : Set X := Subtype.val '' V
  have hUsubC : U ⊆ C := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hUopen : IsOpen U := hCopen.isOpenMap_subtype_val _ hVopen
  have hUconn : IsConnected U := hVconn.image Subtype.val continuous_subtype_val.continuousOn
  have hcompactImage : IsCompact (Subtype.val '' closure V : Set X) :=
    hVcompact.image continuous_subtype_val
  have hclosureImage : closure U ⊆ Subtype.val '' closure V :=
    closure_minimal (image_mono subset_closure) hcompactImage.isClosed
  have hUcompact : IsCompact (closure U) :=
    hcompactImage.of_isClosed_subset isClosed_closure hclosureImage
  have hUclosure : closure U ⊆ C := closure_minimal hUsubC hCclosed
  refine ⟨U, hUopen, hUconn, hUcompact, hUclosure, ?_, ?_⟩
  · intro z hz
    exact ⟨⟨z, hz.1⟩, hKV hz.2, rfl⟩
  · intro z hz
    apply lt_of_not_ge
    intro hzA
    have hzcl : z ∈ closure U := by simpa only [closure_closure] using hz.1
    have hzC : z ∈ C := hUclosure hzcl
    have hzU : z ∈ U := ⟨⟨z, hzC⟩, hKV hzA, rfl⟩
    exact hz.2 (interior_maximal subset_closure hUopen hzU)

end DifferentialGeometry.Topology
