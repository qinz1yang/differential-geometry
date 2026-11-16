module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Topology.FiberBundle.Proper
public import DifferentialGeometry.Topology.ProperMap.Shrinking
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

namespace CircleBundle

variable (R : CircleBundle W)

theorem tube_mono_GSAFE {V V' : Set R.Base} (h : V ⊆ V') : R.tube V ⊆ R.tube V' :=
  image_mono (preimage_mono h)

theorem tube_disjoint_GSAFE {V V' : Set R.Base} (h : Disjoint V V') :
    Disjoint (R.tube V) (R.tube V') := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hxy : y = x := Subtype.ext hyx
  subst hxy
  exact Set.disjoint_left.1 h hx hy

def trivInv (c : R.Base) : R.neighborhood c × Circle → W.Carrier :=
  fun p => ((R.trivialization c).symm p).1.1

theorem continuous_trivInv (c : R.Base) : Continuous (R.trivInv c) :=
  continuous_subtype_val.comp (continuous_subtype_val.comp (R.trivialization c).symm.continuous)

theorem trivInv_mem_fibre (c : R.Base) (p : R.neighborhood c × Circle) :
    R.trivInv c p ∈ R.fibre (p.1 : R.Base) := by
  refine ⟨((R.trivialization c).symm p).1, ?_, rfl⟩
  have h := R.projection_trivialization c ((R.trivialization c).symm p)
  rw [Diffeomorph.apply_symm_apply] at h
  exact h.symm

theorem exists_trivInv_eq (c : R.Base) (y : R.domain) (hy : R.proj y ∈ R.neighborhood c) :
    ∃ p : R.neighborhood c × Circle, (p.1 : R.Base) = R.proj y ∧ R.trivInv c p = y := by
  let z : TopologicalSpace.Opens.comap R.proj (R.neighborhood c) := ⟨y, hy⟩
  refine ⟨R.trivialization c z, R.projection_trivialization c z, ?_⟩
  change ((R.trivialization c).symm (R.trivialization c z)).1.1 = y
  rw [Diffeomorph.symm_apply_apply]

theorem tube_eq_image (c : R.Base) {K : Set R.Base} (hK : K ⊆ R.neighborhood c) :
    R.tube K = R.trivInv c '' ((Subtype.val ⁻¹' K) ×ˢ univ) := by
  apply subset_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p, hp, hpy⟩ := R.exists_trivInv_eq c y (hK hy)
    refine ⟨p, ⟨?_, mem_univ _⟩, hpy⟩
    change (p.1 : R.Base) ∈ K
    rw [hp]
    exact hy
  · rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := R.trivInv_mem_fibre c p
    refine ⟨y, ?_, hyx⟩
    change R.proj y ∈ K
    rw [mem_preimage, mem_singleton_iff] at hy
    rw [hy]
    exact hp

theorem fibre_nonempty (c : R.Base) : (R.fibre c).Nonempty :=
  ⟨_, R.trivInv_mem_fibre c (⟨c, R.mem_neighborhood c⟩, 1)⟩

theorem isOpen_tube {B : Set R.Base} (hB : IsOpen B) : IsOpen (R.tube B) :=
  R.domain.isOpen.isOpenMap_subtype_val _ (hB.preimage R.proj.continuous)

theorem isOpenMap_proj : IsOpenMap R.proj := by
  intro V hV
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hxV, rfl⟩
  let τ := (R.trivialization (R.proj x)).toHomeomorph
  let V' : Set (TopologicalSpace.Opens.comap R.proj (R.neighborhood (R.proj x))) :=
    Subtype.val ⁻¹' V
  have hV' : IsOpen V' := hV.preimage continuous_subtype_val
  have hfst : IsOpen (Prod.fst '' (τ '' V')) := isOpenMap_fst _ (τ.isOpenMap V' hV')
  have hxS : x ∈ TopologicalSpace.Opens.comap R.proj (R.neighborhood (R.proj x)) :=
    R.mem_neighborhood (R.proj x)
  refine ⟨Subtype.val '' (Prod.fst '' (τ '' V')), ?_,
    (R.neighborhood (R.proj x)).isOpen.isOpenMap_subtype_val _ hfst, ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨y.val, hy, (R.projection_trivialization (R.proj x) y).symm⟩
  · exact ⟨(τ ⟨x, hxS⟩).1, ⟨τ ⟨x, hxS⟩, ⟨⟨x, hxS⟩, hxV, rfl⟩, rfl⟩,
      R.projection_trivialization (R.proj x) ⟨x, hxS⟩⟩

private theorem isCompact_preimage_proj {K : Set R.Base} (hK : IsCompact K) :
    IsCompact (R.proj ⁻¹' K) := by
  have : LocallyCompactSpace R.Base :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) R.Base
  exact DifferentialGeometry.Topology.FiberBundle.isCompact_preimage_of_locallyTrivial
    R.proj.continuous (fun b => by
      refine ⟨R.neighborhood b, (R.neighborhood b).isOpen.mem_nhds (R.mem_neighborhood b), ?_⟩
      exact ⟨(R.trivialization b).toHomeomorph, fun x => R.projection_trivialization b x⟩) hK

private theorem isProperMap_proj : IsProperMap R.proj := by
  have : LocallyCompactSpace R.Base :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) R.Base
  have : CompactlyCoherentSpace R.Base := inferInstance
  rw [isProperMap_iff_isCompact_preimage]
  exact ⟨R.proj.continuous, fun K hK => R.isCompact_preimage_proj hK⟩

theorem isCompact_tube {K : Set R.Base} (hK : IsCompact K) : IsCompact (R.tube K) :=
  (R.isCompact_preimage_proj hK).image continuous_subtype_val

theorem isCompact_tube_of_subset (c : R.Base) {K : Set R.Base} (hKc : IsCompact K)
    (hK : K ⊆ R.neighborhood c) : IsCompact (R.tube K) := by
  let _ := hK
  exact R.isCompact_tube hKc

theorem exists_tube_closure_subset (c : R.Base) {O : Set W.Carrier} (hO : IsOpen O)
    (hcO : R.fibre c ⊆ O) {V₀ : Set R.Base} (hV₀ : IsOpen V₀) (hc : c ∈ V₀) :
    ∃ V : Set R.Base, IsOpen V ∧ c ∈ V ∧ V ⊆ V₀ ∧ closure (R.tube V) ⊆ O ∩ R.tube V₀ := by
  have : LocallyCompactSpace R.Base :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) R.Base
  let O' : Set R.domain := Subtype.val ⁻¹' O
  have hO' : IsOpen O' := hO.preimage continuous_subtype_val
  have hfib : R.proj ⁻¹' {c} ⊆ O' := by
    intro x hx
    exact hcO ⟨x, hx, rfl⟩
  obtain ⟨V₁, hV₁, hcV₁, hV₁V₀, hcl⟩ :=
    DifferentialGeometry.Topology.exists_isOpen_closure_preimage_subset
      R.isProperMap_proj hO' hfib hV₀ hc
  have hpreO : R.proj ⁻¹' V₁ ⊆ O' := fun x hx => (hcl (subset_closure hx)).1
  have hIntOpen : IsOpen (V₁ ∩ V₀ ∩ (R.neighborhood c : Set R.Base)) :=
    (hV₁.inter hV₀).inter (R.neighborhood c).isOpen
  have hcInt : c ∈ V₁ ∩ V₀ ∩ (R.neighborhood c : Set R.Base) :=
    ⟨⟨hcV₁, hc⟩, R.mem_neighborhood c⟩
  obtain ⟨K, hK, hcK, hKsub⟩ := exists_compact_subset hIntOpen hcInt
  refine ⟨interior K, isOpen_interior, hcK, ?_, ?_⟩
  · exact interior_subset.trans (hKsub.trans fun x hx => hx.1.2)
  · have hKtube : IsCompact (R.tube K) := R.isCompact_tube hK
    have hclK : closure (R.tube (interior K)) ⊆ R.tube K :=
      closure_minimal (R.tube_mono_GSAFE interior_subset) hKtube.isClosed
    refine hclK.trans ?_
    rintro x ⟨y, hy, rfl⟩
    have hyV₁ : R.proj y ∈ V₁ := (hKsub hy).1.1
    have hyV₀ : R.proj y ∈ V₀ := (hKsub hy).1.2
    exact ⟨hpreO hyV₁, ⟨y, hyV₀, rfl⟩⟩

end CircleBundle

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
