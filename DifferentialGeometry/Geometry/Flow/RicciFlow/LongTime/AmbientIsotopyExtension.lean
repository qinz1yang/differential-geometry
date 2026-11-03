module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryStaticIdentification
public import DifferentialGeometry.Topology.Manifold.IsotopyExtension
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

section Extend

variable {X D : Type*}

def isotopyExtend (ι : D → X) (Φ : ℝ → ℝ → D → D) (s t : ℝ) : X → X :=
  DifferentialGeometry.Topology.Manifold.isotopyExtend ι Φ s t

variable {ι : D → X} {Φ : ℝ → ℝ → D → D}

theorem isotopyExtend_apply (hι : Injective ι) (s t : ℝ) (w : D) :
    isotopyExtend ι Φ s t (ι w) = ι (Φ s t w) :=
  DifferentialGeometry.Topology.Manifold.isotopyExtend_apply hι s t w

theorem isotopyExtend_of_not_range (s t : ℝ) {x : X} (hx : x ∉ range ι) :
    isotopyExtend ι Φ s t x = x :=
  DifferentialGeometry.Topology.Manifold.isotopyExtend_of_not_range s t hx

theorem isotopyExtend_of_not_mem_image (hι : Injective ι) {C : Set D}
    (hsupp : ∀ s t y, y ∉ C → Φ s t y = y) (s t : ℝ) {x : X} (hx : x ∉ ι '' C) :
    isotopyExtend ι Φ s t x = x := by
  by_cases hr : x ∈ range ι
  · obtain ⟨w, rfl⟩ := hr
    rw [isotopyExtend_apply hι, hsupp s t w (fun hw => hx ⟨w, hw, rfl⟩)]
  · exact isotopyExtend_of_not_range s t hr

theorem isotopyExtend_self (hι : Injective ι) (hself : ∀ s y, Φ s s y = y) (s : ℝ)
    (x : X) : isotopyExtend ι Φ s s x = x := by
  by_cases hr : x ∈ range ι
  · obtain ⟨w, rfl⟩ := hr
    rw [isotopyExtend_apply hι, hself]
  · exact isotopyExtend_of_not_range s s hr

theorem isotopyExtend_comp (hι : Injective ι)
    (hcoc : ∀ s t u y, Φ t u (Φ s t y) = Φ s u y) (s t u : ℝ) (x : X) :
    isotopyExtend ι Φ t u (isotopyExtend ι Φ s t x) = isotopyExtend ι Φ s u x := by
  by_cases hr : x ∈ range ι
  · obtain ⟨w, rfl⟩ := hr
    rw [isotopyExtend_apply hι, isotopyExtend_apply hι, isotopyExtend_apply hι, hcoc]
  · rw [isotopyExtend_of_not_range s t hr, isotopyExtend_of_not_range t u hr,
      isotopyExtend_of_not_range s u hr]

end Extend

section ExtendSmooth

variable {X D : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [T2Space X] [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) D]
  {ι : D → X} {Φ : ℝ → ℝ → D → D}

theorem contMDiff_isotopyExtend [Nonempty D] (hι : Topology.IsOpenEmbedding ι)
    (hιld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι)
    (hsm : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : (ℝ × ℝ) × D => Φ q.1.1 q.1.2 q.2))
    {C : Set D} (hC : IsCompact C) (hsupp : ∀ s t y, y ∉ C → Φ s t y = y) :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : (ℝ × ℝ) × X => isotopyExtend ι Φ q.1.1 q.1.2 q.2) := by
  obtain ⟨ψ, hψs, -, hψ⟩ := DifferentialGeometry.RicciFlow.LongTime.exists_partialDiffeomorph_of_open_embeddings
    ι (id : D → D) hιld (Diffeomorph.refl (𝓡 3) D ∞).isLocalDiffeomorph hι.injective
    Function.injective_id
  refine contMDiff_of_locally_contMDiffOn fun q => ?_
  by_cases hq : q.2 ∈ range ι
  · refine ⟨univ ×ˢ range ι, isOpen_univ.prod hι.isOpen_range, ⟨mem_univ _, hq⟩, ?_⟩
    have hg : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : (ℝ × ℝ) × X => ι (Φ q.1.1 q.1.2 (ψ q.2))) (univ ×ˢ range ι) := by
      refine hιld.contMDiff.comp_contMDiffOn ?_
      refine hsm.comp_contMDiffOn (f := fun q : (ℝ × ℝ) × X => (q.1, ψ q.2)) ?_
      have h1 : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (fun q : (ℝ × ℝ) × X => q.1) (univ ×ˢ range ι) := contMDiff_fst.contMDiffOn
      have h2 : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : (ℝ × ℝ) × X => ψ q.2) (univ ×ˢ range ι) := by
        refine ψ.contMDiffOn_toFun.comp contMDiff_snd.contMDiffOn ?_
        rintro q ⟨-, hq2⟩
        rw [hψs]
        exact hq2
      exact h1.prodMk h2
    refine hg.congr ?_
    rintro q ⟨-, w, hw⟩
    rw [← hw, hψ w, isotopyExtend_apply hι.injective]
    rfl
  · have hcl : IsClosed (ι '' C) := (hC.image hιld.contMDiff.continuous).isClosed
    refine ⟨univ ×ˢ (ι '' C)ᶜ, isOpen_univ.prod hcl.isOpen_compl,
      ⟨mem_univ _, fun h => hq (image_subset_range _ _ h)⟩, ?_⟩
    refine contMDiff_snd.contMDiffOn.congr ?_
    rintro q ⟨-, hx⟩
    exact isotopyExtend_of_not_mem_image hι.injective hsupp _ _ hx

def isotopyDiffeo (hι : Function.Injective ι) (hself : ∀ s y, Φ s s y = y)
    (hcoc : ∀ s t u y, Φ t u (Φ s t y) = Φ s u y)
    (hsm : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : (ℝ × ℝ) × X => isotopyExtend ι Φ q.1.1 q.1.2 q.2)) (s t : ℝ) :
    X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X where
  toFun := isotopyExtend ι Φ s t
  invFun := isotopyExtend ι Φ t s
  left_inv x := by rw [isotopyExtend_comp hι hcoc, isotopyExtend_self hι hself]
  right_inv x := by rw [isotopyExtend_comp hι hcoc, isotopyExtend_self hι hself]
  contMDiff_toFun :=
    hsm.comp (f := fun y => ((s, t), y)) (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun :=
    hsm.comp (f := fun y => ((t, s), y)) (contMDiff_const.prodMk contMDiff_id)

end ExtendSmooth

end DifferentialGeometry.RicciFlow.LongTime
