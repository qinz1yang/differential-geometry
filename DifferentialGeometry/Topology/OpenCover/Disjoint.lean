module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Sets.Opens

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace DifferentialGeometry.Topology
universe u v
variable {X : Type u} [TopologicalSpace X] {ι : Type v} (U : ι → Set X)
  (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U))

def disjointOpenUnionHomeomorph : (Σ i, U i) ≃ₜ ⋃ i, U i := by
  let f : (Σ i, U i) → X := fun x => x.2.val
  have hc : Continuous f := continuous_sigma_iff.mpr (fun _ => continuous_subtype_val)
  have hi : Injective f := fun x y h => sigmaToiUnion_injective U hd (Subtype.ext h)
  have ho : IsOpenMap f := isOpenMap_sigma.mpr (fun i => (hU i).isOpenMap_subtype_val)
  have he : IsEmbedding (sigmaToiUnion U) := (IsEmbedding.subtypeVal.of_comp_iff).mp
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi ho).isEmbedding
  exact (Equiv.ofBijective (sigmaToiUnion U) (sigmaToiUnion_bijective U hd)).toHomeomorphOfIsInducing he.isInducing

@[simp]
theorem disjointOpenUnionHomeomorph_apply (x : Σ i, U i) :
    (disjointOpenUnionHomeomorph U hU hd x).val = x.2.val := rfl

theorem exists_finset_opens_of_fin {X : Type*} [TopologicalSpace X] {V₁ V₂ : Set X} {m : ℕ}
    (O : Fin m → Set X) (hOo : ∀ i, IsOpen (O i)) (hOeq : V₁ ∩ V₂ = ⋃ i, O i)
    (hOd : Pairwise (Function.onFun Disjoint O))
    (hOs : ∀ i, (O i).Nonempty → IsSimplyConnected (O i)) :
    ∃ O' : Finset (TopologicalSpace.Opens X), V₁ ∩ V₂ = ⋃ W ∈ O', (W : Set X) ∧
      (O' : Set (TopologicalSpace.Opens X)).PairwiseDisjoint id ∧
      ∀ W ∈ O', IsSimplyConnected (W : Set X) := by
  classical
  let f : Fin m → TopologicalSpace.Opens X := fun i => ⟨O i, hOo i⟩
  refine ⟨(Finset.univ.filter fun i => (O i).Nonempty).image f, ?_, ?_, ?_⟩
  · rw [hOeq]
    ext x
    simp only [mem_iUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨f i, ⟨i, ⟨x, hi⟩, rfl⟩, hi⟩
    · rintro ⟨W, ⟨i, -, rfl⟩, hx⟩
      exact ⟨i, hx⟩
  · intro W hW W' hW' hne
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, mem_image,
      mem_ofPred_eq] at hW hW'
    obtain ⟨i, -, rfl⟩ := hW
    obtain ⟨j, -, rfl⟩ := hW'
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    have h := hOd hij
    rw [Function.onFun] at h
    change Disjoint (f i) (f j)
    rw [← TopologicalSpace.Opens.coe_disjoint]
    exact h
  · intro W hW
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hW
    obtain ⟨i, hi, rfl⟩ := hW
    exact hOs i hi

end DifferentialGeometry.Topology
