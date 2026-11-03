module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Centroid
public import Mathlib.Algebra.Notation

@[expose] public section

noncomputable section

namespace Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem sum_inv_card_smul_eq_centroid {s : Finset E} (hs : s.Nonempty) :
    ∑ v ∈ s, ((s.card : ℝ))⁻¹ • v = s.centroid ℝ id := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hs)]
  exact Finset.sum_congr rfl fun v _ => by rw [Finset.centroidWeights_apply]; rfl

theorem card_smul_centroid {s : Finset E} (hs : s.Nonempty) :
    (s.card : ℝ) • s.centroid ℝ id = ∑ v ∈ s, v := by
  have hcard : ((s.card : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hs)).ne'
  rw [← sum_inv_card_smul_eq_centroid hs, Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_smul, mul_inv_cancel₀ hcard, one_smul]

theorem card_add_card_smul_centroid_union [DecidableEq E] {e t : Finset E} (he : e.Nonempty)
    (ht : t.Nonempty) (hdj : Disjoint e t) :
    ((e.card : ℝ) + (t.card : ℝ)) • (e ∪ t).centroid ℝ id
      = (e.card : ℝ) • e.centroid ℝ id + (t.card : ℝ) • t.centroid ℝ id := by
  have hcard : (((e ∪ t).card : ℝ)) = (e.card : ℝ) + (t.card : ℝ) := by
    rw [Finset.card_union_of_disjoint hdj, Nat.cast_add]
  rw [← hcard, card_smul_centroid (he.mono Finset.subset_union_left), card_smul_centroid he,
    card_smul_centroid ht, Finset.sum_union hdj]

theorem smul_centroid_union [DecidableEq E] {e t : Finset E} (he : e.Nonempty) (ht : t.Nonempty)
    (hdj : Disjoint e t) (k : ℝ) :
    (k * (e.card : ℝ) + k * (t.card : ℝ)) • (e ∪ t).centroid ℝ id
      = (k * (e.card : ℝ)) • e.centroid ℝ id + (k * (t.card : ℝ)) • t.centroid ℝ id := by
  rw [← mul_add, mul_smul, card_add_card_smul_centroid_union he ht hdj, smul_add, smul_smul,
    smul_smul]

theorem centroid_add_smul_sub_centroid [DecidableEq E] {e s : Finset E} (he : e.Nonempty)
    (hes : e ⊂ s) :
    e.centroid ℝ id
        + ((((s \ e).card : ℝ))⁻¹ * (s.card : ℝ)) • (s.centroid ℝ id - e.centroid ℝ id)
      = (s \ e).centroid ℝ id := by
  obtain ⟨v, hvs, hve⟩ := Finset.exists_of_ssubset hes
  have hne : (s \ e).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hvs, hve⟩⟩
  have hb : (((s \ e).card : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hne)).ne'
  have hdj : Disjoint e (s \ e) := Finset.disjoint_sdiff
  have hunion : e ∪ (s \ e) = s := Finset.union_sdiff_of_subset hes.subset
  have hC := card_add_card_smul_centroid_union he hne hdj
  rw [hunion] at hC
  have hcard : (s.card : ℝ) = (e.card : ℝ) + ((s \ e).card : ℝ) := by
    have hcu : (e ∪ (s \ e)).card = e.card + (s \ e).card := Finset.card_union_of_disjoint hdj
    rw [hunion] at hcu
    exact_mod_cast hcu
  have hstep : ((e.card : ℝ) + ((s \ e).card : ℝ)) • (s.centroid ℝ id - e.centroid ℝ id)
      = ((s \ e).card : ℝ) • ((s \ e).centroid ℝ id - e.centroid ℝ id) := by
    simp only [smul_sub]
    rw [hC, add_smul]
    abel
  rw [hcard, mul_smul, hstep, inv_smul_smul₀ hb]
  abel

end Finset
