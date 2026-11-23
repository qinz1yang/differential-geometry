module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier

@[expose] public section

open Set Topology
open scoped Uniformity

universe u

theorem LocallyPathConnectedSpace.exists_uniform_path_diameter {α : Type*} [UniformSpace α]
    [CompactSpace α] [LocallyPathConnectedSpace α] {U : Set (α × α)} (hU : U ∈ 𝓤 α) :
    ∃ V ∈ 𝓤 α, ∀ x y : α, (x, y) ∈ V → ∃ γ : Path x y, ∀ t, (x, γ t) ∈ U := by
  obtain ⟨W, hW, hWsymm, hWU⟩ := comp_symm_mem_uniformity_sets hU
  have hneigh : ∀ x : α, ∃ N : Set α, N ∈ 𝓝 x ∧ IsPathConnected N ∧ N ⊆ UniformSpace.ball x W := by
    intro x
    obtain ⟨N, ⟨hN, hNpath⟩, hNW⟩ :=
      (path_connected_basis x).mem_iff.mp (UniformSpace.ball_mem_nhds x hW)
    exact ⟨N, hN, hNpath, hNW⟩
  choose N hNmem hNpath hNW using hneigh
  obtain ⟨V, hV, hVcover⟩ := lebesgue_number_lemma (K := (univ : Set α))
    (U := fun x => interior (N x)) isCompact_univ (fun x => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hNmem x)⟩)
  refine ⟨V, hV, fun x y hxy => ?_⟩
  obtain ⟨z, hz⟩ := hVcover x (mem_univ x)
  have hxV : x ∈ UniformSpace.ball x V := UniformSpace.mem_ball_self x hV
  have hxN : x ∈ N z := interior_subset (hz hxV)
  have hyN : y ∈ N z := interior_subset (hz hxy)
  obtain ⟨γ, hγ⟩ := (hNpath z).joinedIn x hxN y hyN
  refine ⟨γ, fun t => ?_⟩
  have hxW : (x, z) ∈ W := SetRel.symm W (hNW z hxN)
  have htW : (z, γ t) ∈ W := hNW z (hγ t)
  exact hWU ⟨z, hxW, htW⟩

theorem not_pathConnectedSpace_of_totallyDisconnectedSpace_of_nontrivial {X : Type*}
    [TopologicalSpace X] [TotallyDisconnectedSpace X] [Nontrivial X] :
    ¬ PathConnectedSpace X := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hsub : Subsingleton X := subsingleton_of_preconnected_totallyDisconnected
  exact hxy (hsub.elim x y)

open DifferentialGeometry.RicciFlow.Surgery.Topology in
theorem pathConnectedSpace_componentCarrier_of_locallyPathConnected {Y : Type u}
    [TopologicalSpace Y] [LocallyPathConnectedSpace Y] (c : ConnectedComponents Y) :
    PathConnectedSpace (ComponentCarrier c) := by
  obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe c
  have hset : ({y : Y | ConnectedComponents.mk y = ConnectedComponents.mk x₀} : Set Y) =
      connectedComponent x₀ := by
    ext y
    exact ConnectedComponents.coe_eq_coe'
  change PathConnectedSpace ↥({y : Y | ConnectedComponents.mk y = ConnectedComponents.mk x₀})
  rw [hset, ← pathComponent_eq_connectedComponent x₀]
  exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_pathComponent (x := x₀))
