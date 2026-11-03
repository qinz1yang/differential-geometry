module

public import DifferentialGeometry.Topology.PiecewiseLinear.Barycentric

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem convexHull_inter_of_opposite_sides
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [DecidableEq ι] {w : ι → E} (hw : Function.Injective w)
    (φ : E →ₗ[ℝ] ℝ) {I J : Finset ι} {p q : ι}
    (hqI : q ∉ I) (hpJ : p ∉ J)
    (hpos : 0 < φ (w p)) (hneg : φ (w q) < 0)
    (hzero : ∀ i ∈ I ∪ J, i ≠ p → i ≠ q → φ (w i) = 0)
    (hind : AffineIndependent ℝ
      (fun x : {x // x ∈ w '' (((I ∪ J).erase p).erase q)} => (x : E))) :
    convexHull ℝ (w '' (I : Set ι)) ∩ convexHull ℝ (w '' (J : Set ι)) =
      convexHull ℝ (w '' ((I ∩ J : Finset ι) : Set ι)) := by
  classical
  have hφlin : IsLinearMap ℝ (φ : E → ℝ) :=
    { map_add := φ.map_add
      map_smul := φ.map_smul }
  have hsubsetI : w '' (I : Set ι) ⊆ {x : E | 0 ≤ φ x} := by
    rintro y ⟨i, hi, rfl⟩
    by_cases hip : i = p
    · subst i
      exact hpos.le
    · change 0 ≤ φ (w i)
      rw [hzero i (Finset.mem_union_left J hi) hip (fun h => hqI (h ▸ hi))]
  have hnonneg : ∀ {x : E}, x ∈ convexHull ℝ (w '' (I : Set ι)) → 0 ≤ φ x := by
    intro x hx
    exact convexHull_min hsubsetI (convex_halfSpace_ge hφlin 0) hx
  have hsubsetJ : w '' (J : Set ι) ⊆ {x : E | φ x ≤ 0} := by
    rintro y ⟨i, hi, rfl⟩
    by_cases hiq : i = q
    · subst i
      exact hneg.le
    · change φ (w i) ≤ 0
      rw [hzero i (Finset.mem_union_right I hi) (fun h => hpJ (h ▸ hi)) hiq]
  have hnonpos : ∀ {x : E}, x ∈ convexHull ℝ (w '' (J : Set ι)) → φ x ≤ 0 := by
    intro x hx
    exact convexHull_min hsubsetJ (convex_halfSpace_le hφlin 0) hx
  have erase_of_apply_eq_zero : ∀ {K : Finset ι} {r : ι},
      φ (w r) ≠ 0 → (∀ i ∈ K, i ≠ r → φ (w i) = 0) →
      ∀ {x : E}, x ∈ convexHull ℝ (w '' (K : Set ι)) → φ x = 0 →
        x ∈ convexHull ℝ (w '' ((K.erase r : Finset ι) : Set ι)) := by
    intro K r hrφ hzeroK x hxK hx0
    by_cases hrK : r ∈ K
    · have hxT : x ∈ convexHull ℝ (((K.image w : Finset E) : Set E)) := by
        simpa using hxK
      obtain ⟨c, hc0, hc1, hcx⟩ := mem_convexHull_iff_exists_weights.mp hxT
      have hmem : w r ∈ K.image w := Finset.mem_image_of_mem w hrK
      have hcr : c (w r) = 0 := by
        have hsingle : (∑ v ∈ K.image w, φ (c v • v)) = φ (c (w r) • w r) :=
          Finset.sum_eq_single_of_mem (w r) hmem fun v hv hvr => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
            have hir : i ≠ r := fun h => hvr (by rw [h])
            rw [map_smul, smul_eq_mul, hzeroK i hi hir, mul_zero]
        have hphi : φ x = c (w r) * φ (w r) := by
          rw [← hcx, map_sum, hsingle, map_smul, smul_eq_mul]
        rw [hx0] at hphi
        rcases mul_eq_zero.mp hphi.symm with h | h
        · exact h
        · exact absurd h hrφ
      have hsum : (∑ v ∈ (K.image w).erase (w r), c v) = 1 := by
        rw [← Finset.add_sum_erase (K.image w) c hmem, hcr, zero_add] at hc1
        exact hc1
      have hcomb : (∑ v ∈ (K.image w).erase (w r), c v • v) = x := by
        rw [← Finset.add_sum_erase (K.image w) (fun v => c v • v) hmem, hcr,
          zero_smul, zero_add] at hcx
        exact hcx
      have hmem' : x ∈ convexHull ℝ
          ((((K.image w).erase (w r) : Finset E) : Set E)) :=
        mem_convexHull_iff_exists_weights.mpr
          ⟨c, fun v hv => hc0 v (Finset.mem_of_mem_erase hv), hsum, hcomb⟩
      rwa [← Finset.image_erase hw, Finset.coe_image] at hmem'
    · rwa [Finset.erase_eq_of_notMem hrK]
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hxI, hxJ⟩
    have hx0 : φ x = 0 := le_antisymm (hnonpos hxJ) (hnonneg hxI)
    have hzeroI : ∀ i ∈ I, i ≠ p → φ (w i) = 0 := by
      intro i hiI hip
      exact hzero i (Finset.mem_union_left J hiI) hip
        (fun h => hqI (h ▸ hiI))
    have hzeroJ : ∀ i ∈ J, i ≠ q → φ (w i) = 0 := by
      intro i hiJ hiq
      exact hzero i (Finset.mem_union_right I hiJ)
        (fun h => hpJ (h ▸ hiJ)) hiq
    have hxIerase : x ∈ convexHull ℝ (w '' ((I.erase p : Finset ι) : Set ι)) :=
      erase_of_apply_eq_zero hpos.ne' hzeroI hxI hx0
    have hxJerase : x ∈ convexHull ℝ (w '' ((J.erase q : Finset ι) : Set ι)) :=
      erase_of_apply_eq_zero hneg.ne hzeroJ hxJ hx0
    have hEraseInter : (I.erase p) ∩ (J.erase q) = I ∩ J := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨-, hiI⟩, -, hiJ⟩
        exact ⟨hiI, hiJ⟩
      · rintro ⟨hiI, hiJ⟩
        exact ⟨⟨fun h => hpJ (h ▸ hiJ), hiI⟩,
          ⟨fun h => hqI (h ▸ hiI), hiJ⟩⟩
    have hInterImage : ((I.erase p).image w) ∩ ((J.erase q).image w) =
        (I ∩ J).image w := by
      rw [← Finset.image_inter (I.erase p) (J.erase q) hw, hEraseInter]
    have hS : AffineIndependent ℝ
        (fun x : {x // x ∈ (((((I ∪ J).erase p).erase q).image w : Finset E) : Set E)} =>
          (x : E)) := by
      rw [Finset.coe_image]
      exact hind
    have hsubI : (I.erase p).image w ⊆ (((I ∪ J).erase p).erase q).image w := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨i, by
        simp only [Finset.mem_erase, Finset.mem_union]
        exact ⟨fun h => hqI (h ▸ (Finset.mem_of_mem_erase hi)),
          (Finset.mem_erase.mp hi).1, Or.inl (Finset.mem_of_mem_erase hi)⟩, rfl⟩
    have hsubJ : (J.erase q).image w ⊆ (((I ∪ J).erase p).erase q).image w := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨i, by
        simp only [Finset.mem_erase, Finset.mem_union]
        exact ⟨(Finset.mem_erase.mp hi).1,
          fun h => hpJ (h ▸ (Finset.mem_of_mem_erase hi)),
          Or.inr (Finset.mem_of_mem_erase hi)⟩, rfl⟩
    have hxIerase' : x ∈ convexHull ℝ
        (((I.erase p).image w : Finset E) : Set E) := by
      simpa only [Finset.coe_image] using hxIerase
    have hxJerase' : x ∈ convexHull ℝ
        (((J.erase q).image w : Finset E) : Set E) := by
      simpa only [Finset.coe_image] using hxJerase
    have hInter := hS.convexHull_inter (t₁ := (I.erase p).image w)
      (t₂ := (J.erase q).image w) hsubI hsubJ
    have hxInter : x ∈ convexHull ℝ
        ((((I.erase p).image w ∩ (J.erase q).image w : Finset E) : Set E)) := by
      rw [Finset.coe_inter, hInter]
      exact ⟨hxIerase', hxJerase'⟩
    rw [hInterImage, Finset.coe_image] at hxInter
    exact hxInter
  · exact subset_inter
      (convexHull_mono (image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
      (convexHull_mono (image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))

end DifferentialGeometry.Topology.PiecewiseLinear
