import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u v w

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}}

namespace StageProj74

variable {k : ℕ}

def restrictStage_OCL (Q : StageProj74 W k) (V : TopologicalSpace.Opens Q.Base) :
    StageProj74 W k where
  Base := V
  parent := Q.restrictParent V
  parent_interior := fun _ hx => Q.parent_interior (Q.restrictParent_le V hx)
  proj := Q.restrictProj V
  proj_smooth := Q.restrictProj_smooth V
  proj_submersion := Q.restrictProj_submersion V

@[simp] theorem restrictStage_parent_OCL (Q : StageProj74 W k) (V : TopologicalSpace.Opens Q.Base) :
    (Q.restrictStage_OCL V).parent = Q.restrictParent V :=
  rfl

end StageProj74

section Ident

variable {X : Type v} {Bs : Type w} [TopologicalSpace Bs] {k : ℕ}

theorem stageIdent_restrict_OCL {ψ : X ≃ W.Carrier} {Q : StageProj74 W k} {q : X → Bs}
    {ι : Q.Base → Bs} {U : Set X} (h : StageIdentU_LND74 ψ Q q ι U)
    (V : TopologicalSpace.Opens Q.Base) (hU : ∀ p, q p ∈ ι '' (V : Set Q.Base) → p ∈ U) :
    StageIdent_LND74 ψ (Q.restrictStage_OCL V) q (fun b : V => ι b) where
  emb := h.emb.comp Topology.IsEmbedding.subtypeVal
  proj_eq := fun x => h.proj_eq (Q.restrictIncl V x)
  parent_pre := fun p hp => by
    obtain ⟨b, hb⟩ := hp
    let b' : V := b
    have hb' : ι b'.1 = q p := hb
    have hpU : p ∈ U := hU p ⟨b'.1, b'.2, hb'⟩
    have hpar : ψ p ∈ (Q.parent : Set W.Carrier) := by
      rw [h.parent_eq]
      exact mem_image_of_mem _ hpU
    refine Q.mem_restrictParent_of hpar ?_
    have h1 := h.proj_eq ⟨ψ p, hpar⟩
    rw [ψ.symm_apply_apply] at h1
    have h2 : Q.proj ⟨ψ p, hpar⟩ = b'.1 := h.emb.injective (h1.trans hb'.symm)
    rw [h2]
    exact b'.2

end Ident

section Components

variable {Y : Type v} {Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z]

theorem image_connectedComponentIn_OCL {ι : Y → Z} (hι : Topology.IsEmbedding ι) {S : Set Y}
    {x : Y} (hx : x ∈ S) :
    ι '' connectedComponentIn S x = connectedComponentIn (ι '' S) (ι x) := by
  refine (hι.continuous.continuousOn.image_connectedComponentIn_subset hx).antisymm ?_
  set C' := connectedComponentIn (ι '' S) (ι x)
  have hC'S : C' ⊆ ι '' S := connectedComponentIn_subset _ _
  have hC'r : C' ⊆ range ι := hC'S.trans (image_subset_range _ _)
  have hpre : IsPreconnected (ι ⁻¹' C') := by
    rw [← hι.isInducing.isPreconnected_image, image_preimage_eq_of_subset hC'r]
    exact isPreconnected_connectedComponentIn
  have hsub : ι ⁻¹' C' ⊆ S := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hC'S hy
    rw [← hι.injective hzy]
    exact hz
  have hxC : x ∈ ι ⁻¹' C' :=
    mem_connectedComponentIn (mem_image_of_mem ι hx)
  have h := hpre.subset_connectedComponentIn hxC hsub
  intro z hz
  obtain ⟨y, -, rfl⟩ := hC'r hz
  exact mem_image_of_mem ι (h hz)

def actualComponentEquiv_OCL (ι : Y → Z) (hι : Topology.IsEmbedding ι) (S : Set Y) :
    ActualComponent S ≃ ActualComponent (ι '' S) where
  toFun c := ⟨ι '' c.1, by
    obtain ⟨x, hx, hc⟩ := c.2
    exact ⟨ι x, mem_image_of_mem ι hx, by rw [hc]; exact image_connectedComponentIn_OCL hι hx⟩⟩
  invFun c := ⟨ι ⁻¹' c.1, by
    obtain ⟨z, ⟨x, hx, rfl⟩, hc⟩ := c.2
    refine ⟨x, hx, ?_⟩
    rw [hc, ← image_connectedComponentIn_OCL hι hx, preimage_image_eq _ hι.injective]⟩
  left_inv c := Subtype.ext (preimage_image_eq _ hι.injective)
  right_inv c := by
    apply Subtype.ext
    change ι '' (ι ⁻¹' c.1) = c.1
    obtain ⟨z, ⟨x, hx, rfl⟩, hc⟩ := c.2
    refine image_preimage_eq_of_subset ?_
    rw [hc]
    exact (connectedComponentIn_subset _ _).trans (image_subset_range _ _)

@[simp] theorem actualComponentEquiv_OCL_apply (ι : Y → Z) (hι : Topology.IsEmbedding ι)
    (S : Set Y) (c : ActualComponent S) : (actualComponentEquiv_OCL ι hι S c).1 = ι '' c.1 :=
  rfl

def actualComponentEquivOfEq_OCL {S S' : Set Y} (h : S = S') :
    ActualComponent S ≃ ActualComponent S' :=
  h ▸ Equiv.refl _

@[simp] theorem actualComponentEquivOfEq_OCL_val {S S' : Set Y} (h : S = S')
    (c : ActualComponent S) : (actualComponentEquivOfEq_OCL h c).1 = c.1 := by
  subst h
  rfl

end Components

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
