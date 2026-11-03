module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Maps.Basic

@[expose] public section

set_option autoImplicit false

open Set _root_.Topology

namespace DifferentialGeometry.Topology

theorem isOpenEmbedding_quotientMk_of_disjoint_blocks {X : Type*} [TopologicalSpace X]
    {r : Setoid X} {S : Set X}
    (hsupp : ∀ x y, r x y → x ≠ y → x ∈ S ∧ y ∈ S)
    {U : Set X} (hU : IsOpen U) (hUdisj : Disjoint U S) :
    IsOpenEmbedding (fun x : U => Quotient.mk'' (s₁ := r) (x : X)) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_quotient_mk'.comp continuous_subtype_val
  · intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hr : r x.val y.val := (Quotient.eq'' (s₁ := r)).mp hxy
    exact (Set.disjoint_left.mp hUdisj x.property) (hsupp x.val y.val hr hne).1
  · intro A hA
    have hAo : IsOpen (Subtype.val '' A) := hU.isOpenMap_subtype_val A hA
    have hsat : ∀ x y, r x y →
        (x ∈ Subtype.val '' A ↔ y ∈ Subtype.val '' A) := by
      intro x y hr
      constructor
      · rintro ⟨z, hz, rfl⟩
        by_cases hzy : z = y
        · subst y
          exact ⟨z, hz, rfl⟩
        · exact ((Set.disjoint_left.mp hUdisj) z.property
            (hsupp z y hr hzy).1).elim
      · rintro ⟨z, hz, hzy⟩
        by_cases hyx : y = x
        · subst x
          exact ⟨z, hz, hzy⟩
        · exact ((Set.disjoint_left.mp hUdisj) (hzy ▸ z.property)
            (hsupp y x (r.symm hr) hyx).1).elim
    have hpre : (fun x : X => Quotient.mk'' (s₁ := r) x) ⁻¹'
        ((fun x : X => Quotient.mk'' (s₁ := r) x) '' (Subtype.val '' A)) =
        Subtype.val '' A := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact (hsat y x ((Quotient.eq'' (s₁ := r)).mp hxy)).mp hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hqopen : IsOpen ((fun x : X => Quotient.mk'' (s₁ := r) x) ''
        (Subtype.val '' A)) := by
      rw [← (isQuotientMap_quotient_mk' (s := r)).isCoinducing.isOpen_preimage]
      have hfun : (Quotient.mk' : X → Quotient r) =
          (fun x : X => Quotient.mk'' (s₁ := r) x) := rfl
      rw [hfun, hpre]
      exact hAo
    have himg : (fun x : U => Quotient.mk'' (s₁ := r) x) '' A =
        (fun x : X => Quotient.mk'' (s₁ := r) x) '' (Subtype.val '' A) := by
      simpa only [Function.comp_apply] using
        (Set.image_comp (fun x : X => Quotient.mk'' (s₁ := r) x) (Subtype.val : U → X) A)
    rw [himg]
    exact hqopen

theorem isOpenEmbedding_quotientMap_restrict_of_notMem_blocks {X Q : Type*}
    [TopologicalSpace X] [TopologicalSpace Q] {r : Setoid X} (q : X → Q)
    (hq : IsQuotientMap q) (hqrel : ∀ x y, q x = q y ↔ r x y)
    {ι : Type*} {B : ι → Set X}
    (hblock : ∀ x y, r x y → x = y ∨ ∃ i, x ∈ B i ∧ y ∈ B i)
    {U : Set X} (hU : IsOpen U) (hdisj : ∀ x ∈ U, ∀ i, x ∉ B i) :
    IsOpenEmbedding (fun x : U => q x) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact hq.continuous.comp continuous_subtype_val
  · intro x y hxy
    apply Subtype.ext
    have hr : r x.val y.val := (hqrel x.val y.val).mp hxy
    rcases hblock x.val y.val hr with heq | ⟨i, hx, -⟩
    · exact heq
    · exact (hdisj x.val x.property i hx).elim
  · intro A hA
    have hAo : IsOpen (Subtype.val '' A) := hU.isOpenMap_subtype_val A hA
    have hsat : ∀ x y, r x y →
        (x ∈ Subtype.val '' A ↔ y ∈ Subtype.val '' A) := by
      intro x y hr
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases hblock z y hr with hzy | ⟨i, hzB, -⟩
        · subst y
          exact ⟨z, hz, rfl⟩
        · exact (hdisj z z.property i hzB).elim
      · rintro ⟨z, hz, hzy⟩
        by_cases hyx : y = x
        · subst x
          exact ⟨z, hz, hzy⟩
        · rcases hblock y x (r.symm hr) with hyx' | ⟨i, hyB, -⟩
          · exact (hyx hyx').elim
          · exact (hdisj y (hzy ▸ z.property) i hyB).elim
    have hpre : q ⁻¹' (q '' (Subtype.val '' A)) = Subtype.val '' A := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact (hsat y x ((hqrel y x).mp hxy)).mp hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hqopen : IsOpen (q '' (Subtype.val '' A)) := by
      rw [← hq.isCoinducing.isOpen_preimage, hpre]
      exact hAo
    have himg : (fun x : U => q x) '' A = q '' (Subtype.val '' A) := by
      simpa only [Function.comp_apply] using
        (Set.image_comp q (Subtype.val : U → X) A)
    rw [himg]
    exact hqopen

end DifferentialGeometry.Topology
