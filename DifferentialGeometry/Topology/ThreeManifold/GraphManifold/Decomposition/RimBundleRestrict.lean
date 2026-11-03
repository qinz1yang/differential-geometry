module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Geometry.Bundle.Restrict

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

def toSmoothFiberBundle :
    SmoothFiberBundle W.model (𝓡 2) (𝓡 1) Circle W.Carrier R.Base where
  domain := R.domain
  proj := R.proj
  proj_smooth := R.proj_smooth
  proj_submersion := R.proj_submersion
  neighborhood := R.neighborhood
  mem_neighborhood := R.mem_neighborhood
  trivialization := R.trivialization
  projection_trivialization := R.projection_trivialization

def restrictDomain (O : TopologicalSpace.Opens R.Base) : TopologicalSpace.Opens W.Carrier :=
  ⟨{x | ∃ h : x ∈ R.domain, R.proj ⟨x, h⟩ ∈ O}, by
    have hset : {x | ∃ h : x ∈ R.domain, R.proj ⟨x, h⟩ ∈ O} =
        Subtype.val '' (R.proj ⁻¹' (O : Set R.Base)) := by
      ext x
      constructor
      · rintro ⟨h, hx⟩
        exact ⟨⟨x, h⟩, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
    rw [hset]
    exact R.domain.isOpen.isOpenMap_subtype_val _ (O.isOpen.preimage R.proj.continuous)⟩

variable {R} in
theorem mem_restrictDomain {O : TopologicalSpace.Opens R.Base} {x : W.Carrier} :
    x ∈ R.restrictDomain O ↔ ∃ h : x ∈ R.domain, R.proj ⟨x, h⟩ ∈ O :=
  Iff.rfl

theorem restrictDomain_le (O : TopologicalSpace.Opens R.Base) :
    R.restrictDomain O ≤ R.domain :=
  fun _ hx => hx.fst

def restrictProj (O : TopologicalSpace.Opens R.Base) : C(R.restrictDomain O, O) where
  toFun x :=
    ⟨R.proj (TopologicalSpace.Opens.inclusion (R.restrictDomain_le O) x), x.2.snd⟩
  continuous_toFun :=
    (R.proj.continuous.comp (continuous_inclusion (R.restrictDomain_le O))).subtype_mk _

theorem restrictProj_val (O : TopologicalSpace.Opens R.Base)
    (x : R.restrictDomain O) :
    (R.restrictProj O x : R.Base) =
      R.proj (TopologicalSpace.Opens.inclusion (R.restrictDomain_le O) x) :=
  rfl

theorem contMDiff_restrictProj (O : TopologicalSpace.Opens R.Base) :
    ContMDiff W.model (𝓡 2) ∞ (R.restrictProj O) :=
  (R.toSmoothFiberBundle).contMDiff_restrictProj O

theorem mfderiv_restrictProj (O : TopologicalSpace.Opens R.Base)
    (x : R.restrictDomain O) :
    mfderiv W.model (𝓡 2) (R.restrictProj O) x =
      mfderiv W.model (𝓡 2) R.proj
        (TopologicalSpace.Opens.inclusion (R.restrictDomain_le O) x) := by
  exact (R.toSmoothFiberBundle).mfderiv_restrictProj O x

theorem restrictProj_submersion (O : TopologicalSpace.Opens R.Base)
    (x : R.restrictDomain O) :
    Surjective (mfderiv W.model (𝓡 2) (R.restrictProj O) x) := by
  exact (R.toSmoothFiberBundle).restrictProj_submersion O x

def restrictNeighborhood (O : TopologicalSpace.Opens R.Base) (b : O) :
    TopologicalSpace.Opens O :=
  TopologicalSpace.Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ (R.neighborhood b.val)

theorem mem_restrictNeighborhood (O : TopologicalSpace.Opens R.Base) (b : O) :
    b ∈ R.restrictNeighborhood O b :=
  R.mem_neighborhood b.val

section Triv

variable (O : TopologicalSpace.Opens R.Base) (b : O)

def restrictTrivIn
    (x : TopologicalSpace.Opens.comap (R.restrictProj O) (R.restrictNeighborhood O b)) :
    TopologicalSpace.Opens.comap R.proj (R.neighborhood b.val) :=
  ⟨TopologicalSpace.Opens.inclusion (R.restrictDomain_le O) x.val, x.2⟩

theorem trivialization_fst_val
    (a : TopologicalSpace.Opens.comap R.proj (R.neighborhood b.val)) :
    ((R.trivialization b.val a).1).val = R.proj a.val :=
  R.projection_trivialization b.val a

def restrictTrivFun
    (x : TopologicalSpace.Opens.comap (R.restrictProj O) (R.restrictNeighborhood O b)) :
    R.restrictNeighborhood O b × Circle :=
  (⟨⟨((R.trivialization b.val (R.restrictTrivIn O b x)).1).val, by
      rw [R.trivialization_fst_val]
      exact x.val.2.snd⟩, ((R.trivialization b.val (R.restrictTrivIn O b x)).1).2⟩,
    (R.trivialization b.val (R.restrictTrivIn O b x)).2)

def restrictTrivInv (y : R.restrictNeighborhood O b × Circle) :
    TopologicalSpace.Opens.comap (R.restrictProj O) (R.restrictNeighborhood O b) :=
  let a := (R.trivialization b.val).symm (⟨y.1.val.val, y.1.2⟩, y.2)
  have ha : R.proj a.val = y.1.val.val := by
    rw [← R.trivialization_fst_val, Diffeomorph.apply_symm_apply]
  ⟨⟨a.val.val, a.val.2, by
      change R.proj a.val ∈ O
      rw [ha]
      exact y.1.val.2⟩, by
    change R.proj a.val ∈ R.neighborhood b.val
    rw [ha]
    exact y.1.2⟩

theorem restrictTrivInv_in (y : R.restrictNeighborhood O b × Circle) :
    R.restrictTrivIn O b (R.restrictTrivInv O b y) =
      (R.trivialization b.val).symm (⟨y.1.val.val, y.1.2⟩, y.2) :=
  rfl

theorem restrictTrivFun_in
    (x : TopologicalSpace.Opens.comap (R.restrictProj O) (R.restrictNeighborhood O b)) :
    (R.trivialization b.val).symm
        (⟨(R.restrictTrivFun O b x).1.val.val, (R.restrictTrivFun O b x).1.2⟩,
          (R.restrictTrivFun O b x).2) = R.restrictTrivIn O b x := by
  rw [show (⟨(R.restrictTrivFun O b x).1.val.val, (R.restrictTrivFun O b x).1.2⟩,
      (R.restrictTrivFun O b x).2) = R.trivialization b.val (R.restrictTrivIn O b x)
      from rfl,
    Diffeomorph.symm_apply_apply]

theorem contMDiff_restrictTrivIn :
    ContMDiff W.model W.model ∞ (R.restrictTrivIn O b) := by
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  have h : ContMDiff W.model W.model ∞
      (fun x : TopologicalSpace.Opens.comap (R.restrictProj O)
          (R.restrictNeighborhood O b) => (x.val.val : W.Carrier)) :=
    contMDiff_subtype_val.comp contMDiff_subtype_val
  exact h

theorem contMDiff_restrictTrivFun :
    ContMDiff W.model ((𝓡 2).prod (𝓡 1)) ∞ (R.restrictTrivFun O b) := by
  have hT : ContMDiff W.model ((𝓡 2).prod (𝓡 1)) ∞
      (fun x => R.trivialization b.val (R.restrictTrivIn O b x)) :=
    (R.trivialization b.val).contMDiff.comp (R.contMDiff_restrictTrivIn O b)
  refine ContMDiff.prodMk ?_ (contMDiff_snd.comp hT)
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  have h : ContMDiff W.model (𝓡 2) ∞
      (fun x => ((R.trivialization b.val (R.restrictTrivIn O b x)).1 : R.Base)) :=
    contMDiff_subtype_val.comp (contMDiff_fst.comp hT)
  exact h

theorem contMDiff_restrictTrivInv :
    ContMDiff ((𝓡 2).prod (𝓡 1)) W.model ∞ (R.restrictTrivInv O b) := by
  have hin : ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞
      (fun y : R.restrictNeighborhood O b × Circle =>
        ((⟨y.1.val.val, y.1.2⟩ : R.neighborhood b.val), y.2)) := by
    refine ContMDiff.prodMk ?_ contMDiff_snd
    refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
    exact (contMDiff_subtype_val.comp contMDiff_subtype_val).comp contMDiff_fst
  have hT : ContMDiff ((𝓡 2).prod (𝓡 1)) W.model ∞
      (fun y : R.restrictNeighborhood O b × Circle =>
        (R.trivialization b.val).symm (⟨y.1.val.val, y.1.2⟩, y.2)) :=
    (R.trivialization b.val).symm.contMDiff.comp hin
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  have h : ContMDiff ((𝓡 2).prod (𝓡 1)) W.model ∞
      (fun y : R.restrictNeighborhood O b × Circle =>
        (((R.trivialization b.val).symm (⟨y.1.val.val, y.1.2⟩, y.2)).val.val : W.Carrier)) :=
    (contMDiff_subtype_val.comp contMDiff_subtype_val).comp hT
  exact h

def restrictTrivialization :
    TopologicalSpace.Opens.comap (R.restrictProj O) (R.restrictNeighborhood O b)
      ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (R.restrictNeighborhood O b × Circle) where
  toFun := R.restrictTrivFun O b
  invFun := R.restrictTrivInv O b
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    have h := congrArg (fun a : TopologicalSpace.Opens.comap R.proj (R.neighborhood b.val) =>
      a.val.val) (R.restrictTrivFun_in O b x)
    exact h
  right_inv y := by
    have h := Diffeomorph.apply_symm_apply (R.trivialization b.val) (⟨y.1.val.val, y.1.2⟩, y.2)
    rw [← R.restrictTrivInv_in O b y] at h
    rcases y with ⟨⟨⟨c, hcO⟩, hc⟩, θ⟩
    simp only [Prod.ext_iff] at h
    refine Prod.ext ?_ h.2
    apply Subtype.ext
    apply Subtype.ext
    have h3 := congrArg Subtype.val h.1
    exact h3
  contMDiff_toFun := R.contMDiff_restrictTrivFun O b
  contMDiff_invFun := R.contMDiff_restrictTrivInv O b

theorem restrictProjection_trivialization
    (x : TopologicalSpace.Opens.comap (R.restrictProj O) (R.restrictNeighborhood O b)) :
    ((R.restrictTrivialization O b x).1).val = R.restrictProj O x.val := by
  exact (R.toSmoothFiberBundle).restrictProjection_trivialization O b x

end Triv

theorem restrictDomain_eq (O : TopologicalSpace.Opens R.Base) :
    (R.restrictDomain O : Set W.Carrier) =
      Subtype.val '' {x : R.domain | R.proj x ∈ range (Subtype.val : O → R.Base)} := by
  exact (R.toSmoothFiberBundle).restrictDomain_eq O

theorem restrictProj_eq (O : TopologicalSpace.Opens R.Base) (x : R.restrictDomain O) :
    ∃ hx : (x : W.Carrier) ∈ R.domain,
      R.proj ⟨x, hx⟩ = ((R.restrictProj O x : O) : R.Base) :=
  (R.toSmoothFiberBundle).restrictProj_eq O x

theorem isOpenEmbedding_val (O : TopologicalSpace.Opens R.Base) :
    Topology.IsOpenEmbedding (Subtype.val : O → R.Base) :=
  O.isOpen.isOpenEmbedding_subtypeVal

theorem contMDiff_val (O : TopologicalSpace.Opens R.Base) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : O → R.Base) :=
  contMDiff_subtype_val

theorem mfderiv_val_bijective (O : TopologicalSpace.Opens R.Base) (c : O) :
    Bijective (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : O → R.Base) c) := by
  rw [DifferentialGeometry.mfderiv_subtype_val O c]
  exact bijective_id

theorem tube_restrict (O : TopologicalSpace.Opens R.Base) {A : Set R.Base}
    (hA : A ⊆ O) :
    Subtype.val '' ((R.restrictProj O) ⁻¹' (Subtype.val ⁻¹' A : Set O)) = R.tube A := by
  exact (R.toSmoothFiberBundle).val_image_restrictProj_preimage O hA

theorem region_restrict (O : TopologicalSpace.Opens R.Base) (hC : R.cbase ⊆ O) :
    Subtype.val '' ((R.restrictProj O) ⁻¹' (Subtype.val ⁻¹' R.cbase : Set O)) =
      R.region :=
  (R.toSmoothFiberBundle).val_image_restrictProj_preimage O hC

end CircleBundle

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
