module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.AffineSpace.Centroid

@[expose] public section

open Set Metric
open scoped BigOperators

namespace DifferentialGeometry.Analysis.Convex

private theorem centroid_eq_card_inv_smul_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (hs : s.Nonempty) (v : ι → E) :
    s.centroid ℝ v = (s.card : ℝ)⁻¹ • ∑ i ∈ s, v i := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp only [Finset.centroidWeights_apply, Finset.smul_sum]

theorem centroid_sub_eq_inv_smul_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (hs : s.Nonempty) (v : ι → E) (y : E) :
    s.centroid ℝ v - y = (s.card : ℝ)⁻¹ • ∑ i ∈ s, (v i - y) := by
  simpa only [vsub_eq_sub] using
    (s.centroid_vsub_const ℝ hs).trans
      (centroid_eq_card_inv_smul_sum s hs (fun i => v i -ᵥ y))

theorem dist_centroid_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (hs : s.Nonempty) (v : ι → E) (y : E) {D : ℝ}
    (hD : ∀ i ∈ s, dist (v i) y ≤ D) : dist (s.centroid ℝ v) y ≤ D := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs)
  rw [dist_eq_norm, centroid_sub_eq_inv_smul_sum s hs v y, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc
    (s.card : ℝ)⁻¹ * ‖∑ i ∈ s, (v i - y)‖ ≤
        (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖v i - y‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _i ∈ s, D := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i hi => by simpa only [dist_eq_norm] using hD i hi))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = D := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

theorem dist_centroids_le_of_subset {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s t : Finset ι} (hs : s.Nonempty) (hst : s ⊆ t)
    (v : ι → E) {D : ℝ} (hD : ∀ i ∈ t, ∀ j ∈ t, dist (v i) (v j) ≤ D) :
    dist (s.centroid ℝ v) (t.centroid ℝ v) ≤
      (((t.card : ℝ) - (s.card : ℝ)) / (t.card : ℝ)) * D := by
  classical
  have ht : t.Nonempty := hs.mono hst
  have hs0 : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs)
  let c := s.centroid ℝ v
  have hzero : ∑ i ∈ s, (v i - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [c]
    rw [centroid_eq_card_inv_smul_sum s hs v, smul_inv_smul₀ hs0, sub_self]
  have hsum : ∑ i ∈ t, (v i - c) = ∑ i ∈ t \ s, (v i - c) := by
    have h := Finset.sum_sdiff (f := fun i => v i - c) hst
    simpa only [hzero, add_zero] using h.symm
  have hc (i : ι) (hi : i ∈ t) : ‖v i - c‖ ≤ D := by
    rw [← dist_eq_norm, dist_comm]
    exact dist_centroid_le s hs v (v i) (fun j hj => hD j (hst hj) i hi)
  rw [dist_comm, dist_eq_norm, centroid_sub_eq_inv_smul_sum t ht v c, hsum,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc
    (t.card : ℝ)⁻¹ * ‖∑ i ∈ t \ s, (v i - c)‖ ≤
        (t.card : ℝ)⁻¹ * ∑ i ∈ t \ s, ‖v i - c‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (t.card : ℝ)⁻¹ * ∑ _i ∈ t \ s, D := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i hi => hc i (Finset.mem_sdiff.mp hi).1))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (((t.card : ℝ) - (s.card : ℝ)) / (t.card : ℝ)) * D := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hst, Nat.cast_sub (Finset.card_le_card hst)]
      ring

theorem dist_centroids_le_mesh_factor {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s t : Finset ι} (hs : s.Nonempty) (hst : s ⊆ t)
    (v : ι → E) {D : ℝ} (hD : ∀ i ∈ t, ∀ j ∈ t, dist (v i) (v j) ≤ D)
    {d : ℕ} (hd : t.card ≤ d + 1) :
    dist (s.centroid ℝ v) (t.centroid ℝ v) ≤ (d : ℝ) / (d + 1) * D := by
  classical
  have ht : t.Nonempty := hs.mono hst
  have hs1 : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have htpos : (0 : ℝ) < t.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ht)
  have htd : (t.card : ℝ) ≤ d + 1 := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d + 1 := by positivity
  have hfactor : ((t.card : ℝ) - (s.card : ℝ)) / (t.card : ℝ) ≤ (d : ℝ) / (d + 1) := by
    apply (div_le_div_iff₀ htpos hdpos).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hdpos.le]
  obtain ⟨i, hi⟩ := ht
  have hD0 : 0 ≤ D := by simpa only [dist_self] using hD i hi i hi
  exact (dist_centroids_le_of_subset hs hst v hD).trans
    (mul_le_mul_of_nonneg_right hfactor hD0)

theorem dist_centroids_le_of_chain {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Finset (Finset ι)}
    (hC : ∀ s ∈ C, s.Nonempty)
    (hchain : ∀ s ∈ C, ∀ t ∈ C, s ⊆ t ∨ t ⊆ s) (v : ι → E) {T : Finset ι} {d : ℕ}
    (hd : T.card ≤ d + 1) (hT : ∀ s ∈ C, s ⊆ T) {D : ℝ}
    (hD : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D)
    {s t : Finset ι} (hs : s ∈ C) (ht : t ∈ C) :
    dist (s.centroid ℝ v) (t.centroid ℝ v) ≤ (d : ℝ) / (d + 1) * D := by
  classical
  rcases hchain s hs t ht with hst | hts
  · exact dist_centroids_le_mesh_factor (hC s hs) hst v
      (fun i hi j hj => hD i (hT t ht hi) j (hT t ht hj))
      ((Finset.card_le_card (hT t ht)).trans hd)
  · rw [dist_comm]
    exact dist_centroids_le_mesh_factor (hC t ht) hts v
      (fun i hi j hj => hD i (hT s hs hi) j (hT s hs hj))
      ((Finset.card_le_card (hT s hs)).trans hd)

end DifferentialGeometry.Analysis.Convex

namespace ConvexHull

theorem diam_centroids_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Finset (Finset ι)) (hC : ∀ s ∈ C, s.Nonempty)
    (hchain : ∀ s ∈ C, ∀ t ∈ C, s ⊆ t ∨ t ⊆ s) (v : ι → E) {T : Finset ι} {d : ℕ}
    (hd : T.card ≤ d + 1) (hT : ∀ s ∈ C, s ⊆ T) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    diam (convexHull ℝ ((fun s : Finset ι => s.centroid ℝ v) '' (C : Set (Finset ι)))) ≤
      (d : ℝ) / (d + 1) * D := by
  classical
  rw [convexHull_diam]
  apply diam_le_of_forall_dist_le (mul_nonneg (by positivity) hD0)
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  exact DifferentialGeometry.Analysis.Convex.dist_centroids_le_of_chain hC hchain v hd hT hD hs ht

end ConvexHull
