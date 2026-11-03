module

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Data.Finset.Basic

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_finite_retraction
    {ι M : Type*} [TopologicalSpace M] (s : Finset ι)
    (V : Set M) (U K : ι → Set M) (f : ι → M → M)
    (hUK : ∀ i ∈ s, U i ⊆ K i)
    (hdis : (s : Set ι).Pairwise fun i j => Disjoint (V ∩ K i) (V ∩ K j))
    (hc : ∀ i ∈ s, ContinuousOn (f i) V)
    (hm : ∀ i ∈ s, MapsTo (f i) V (V \ U i))
    (hfix : ∀ i ∈ s, EqOn (f i) id (U i)ᶜ)
    (hK : ∀ i ∈ s, MapsTo (f i) (K i) (K i)) :
    ∃ F : M → M, ContinuousOn F V ∧
      MapsTo F V (V \ ⋃ i ∈ s, U i) ∧
      EqOn F id (⋃ i ∈ s, U i)ᶜ ∧ F '' V = V \ ⋃ i ∈ s, U i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨id, continuousOn_id, ?_, ?_, ?_⟩
      · simpa using (mapsTo_id V)
      · simp
      · simp
  | @insert i s his ih =>
      have hsub : (s : Set ι) ⊆ (↑(insert i s) : Set ι) := by
        intro j hj
        exact Finset.mem_insert_of_mem hj
      obtain ⟨F, hFc, hFm, hFfix, hFimage⟩ := ih
        (fun j hj => hUK j (hsub hj))
        (hdis.mono hsub)
        (fun j hj => hc j (hsub hj))
        (fun j hj => hm j (hsub hj))
        (fun j hj => hfix j (hsub hj))
        (fun j hj => hK j (hsub hj))
      have hi : i ∈ insert i s := Finset.mem_insert_self i s
      have hFmV : MapsTo F V V := fun x hx => (hFm hx).1
      have hcomp : ContinuousOn (f i ∘ F) V := (hc i hi).comp hFc hFmV
      have hmcomp : MapsTo (f i ∘ F) V (V \ ⋃ j ∈ insert i s, U j) := by
        intro x hx
        obtain ⟨hxV, hxU⟩ := hFm hx
        obtain ⟨hyV, hyUi⟩ := hm i hi hxV
        refine ⟨hyV, ?_⟩
        simp only [mem_iUnion, Finset.mem_insert, exists_prop, not_exists, not_and]
        intro j hj hyj
        rcases hj with rfl | hj
        · exact hyUi hyj
        · by_cases hxKi : F x ∈ K i
          · exact Set.disjoint_left.1 (hdis hi (hsub hj) (by
              intro he
              exact his (he ▸ hj))) ⟨hyV, hK i hi hxKi⟩ ⟨hyV, hUK j (hsub hj) hyj⟩
          · have hfeq : f i (F x) = F x := hfix i hi (fun h => hxKi (hUK i hi h))
            exact hxU (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, hfeq ▸ hyj⟩⟩)
      have hfixcomp : EqOn (f i ∘ F) id (⋃ j ∈ insert i s, U j)ᶜ := by
        intro x hx
        have hxs : x ∉ ⋃ j ∈ s, U j := by
          intro h
          obtain ⟨j, hxj⟩ := mem_iUnion.1 h
          obtain ⟨hj, hxj⟩ := mem_iUnion.1 hxj
          exact hx (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hsub hj, hxj⟩⟩)
        have hxi : x ∉ U i := by
          intro h
          exact hx (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, h⟩⟩)
        change f i (F x) = x
        rw [hFfix hxs]
        exact hfix i hi hxi
      refine ⟨f i ∘ F, hcomp, hmcomp, hfixcomp, ?_⟩
      apply subset_antisymm hmcomp.image_subset
      intro x hx
      exact ⟨x, hx.1, hfixcomp hx.2⟩

end DifferentialGeometry.Topology
