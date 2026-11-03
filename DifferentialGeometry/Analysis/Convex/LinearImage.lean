module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Normed.Module.Convex
public import DifferentialGeometry.Analysis.Convex.SupportFunction

@[expose] public section

open Set Metric
open scoped BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem inner_eq_mul_inner_of_norm_eq_mul_norm (L : E →ₗ[ℝ] F) {c : ℝ}
    (hL : ∀ x, ‖x‖ = c * ‖L x‖) (x y : E) :
    inner ℝ x y = c ^ 2 * inner ℝ (L x) (L y) := by
  calc
    inner ℝ x y = (‖x + y‖ * ‖x + y‖ - ‖x‖ * ‖x‖ - ‖y‖ * ‖y‖) / 2 :=
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y
    _ = c ^ 2 * ((‖L x + L y‖ * ‖L x + L y‖ - ‖L x‖ * ‖L x‖ -
          ‖L y‖ * ‖L y‖) / 2) := by
      rw [hL (x + y), hL x, hL y, map_add]
      ring
    _ = c ^ 2 * inner ℝ (L x) (L y) := by
      rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]

private theorem sSup_mul_image {S : Set ℝ} {k : ℝ} (hk : 0 ≤ k) (hS : BddAbove S)
    (hne : S.Nonempty) :
    sSup {x : ℝ | ∃ y ∈ S, x = k * y} = k * sSup S := by
  rcases eq_or_lt_of_le hk with rfl | hkpos
  · have hset : {x : ℝ | ∃ y ∈ S, x = 0 * y} = {0} := by
      ext x
      constructor
      · rintro ⟨y, -, rfl⟩
        simp
      · intro hx
        rw [mem_singleton_iff] at hx
        subst x
        exact ⟨Classical.choose hne, Classical.choose_spec hne, by simp⟩
    rw [hset, csSup_singleton, zero_mul]
  · have hLUB : IsLUB S (sSup S) := isLUB_csSup hne hS
    have hLUB' : IsLUB {x : ℝ | ∃ y ∈ S, x = k * y} (k * sSup S) := by
      constructor
      · rintro x ⟨y, hy, rfl⟩
        exact mul_le_mul_of_nonneg_left (hLUB.1 hy) hk
      · intro u hu
        have hdiv : ∀ y ∈ S, y ≤ u / k := by
          intro y hy
          have hy' : y * k ≤ u := by
            simpa [mul_comm] using hu ⟨y, hy, rfl⟩
          exact (le_div_iff₀ hkpos).mpr hy'
        have hsup_le : sSup S ≤ u / k := hLUB.2 hdiv
        simpa [mul_comm] using (le_div_iff₀ hkpos).mp hsup_le
    exact hLUB'.csSup_eq ⟨k * Classical.choose hne,
      ⟨Classical.choose hne, Classical.choose_spec hne, rfl⟩⟩

namespace Metric

theorem infDist_preimage_eq_mul_infDist_of_norm_smul (L : E →ₗ[ℝ] F) {c : ℝ} (hc : 0 < c)
    (hL : ∀ x, ‖x‖ = c * ‖L x‖) (C : Set F) (hsurj : ∀ z ∈ C, ∃ y : E, L y = z) (x : E) :
    Metric.infDist x (L ⁻¹' C) = c * Metric.infDist (L x) C := by
  have hdist : ∀ y : E, dist x y = c * dist (L x) (L y) := by
    intro y
    rw [dist_eq_norm, dist_eq_norm, hL (x - y), map_sub]
  by_cases hC : C.Nonempty
  · have hpre : (L ⁻¹' C).Nonempty := by
      obtain ⟨z, hz⟩ := hC
      obtain ⟨y, hyz⟩ := hsurj z hz
      exact ⟨y, by rwa [mem_preimage, hyz]⟩
    apply le_antisymm
    · refine le_of_forall_pos_le_add ?_
      intro ε hε
      have hδ : 0 < ε / c := div_pos hε hc
      have hlt : Metric.infDist (L x) C < Metric.infDist (L x) C + ε / c :=
        lt_add_of_pos_right _ hδ
      obtain ⟨z, hzC, hz⟩ := (Metric.infDist_lt_iff hC).mp hlt
      obtain ⟨y, hyz⟩ := hsurj z hzC
      have hy : y ∈ L ⁻¹' C := by
        rw [mem_preimage, hyz]
        exact hzC
      calc
        Metric.infDist x (L ⁻¹' C) ≤ dist x y := Metric.infDist_le_dist_of_mem hy
        _ = c * dist (L x) z := by rw [hdist y, hyz]
        _ ≤ c * (Metric.infDist (L x) C + ε / c) :=
          mul_le_mul_of_nonneg_left hz.le hc.le
        _ = c * Metric.infDist (L x) C + ε := by
          field_simp [hc.ne']
    · apply (Metric.le_infDist hpre).mpr
      intro y hy
      have h1 : Metric.infDist (L x) C ≤ dist (L x) (L y) :=
        Metric.infDist_le_dist_of_mem hy
      calc
        c * Metric.infDist (L x) C ≤ c * dist (L x) (L y) :=
          mul_le_mul_of_nonneg_left h1 hc.le
        _ = dist x y := (hdist y).symm
  · rw [not_nonempty_iff_eq_empty] at hC
    subst C
    rw [Set.preimage_empty, Metric.infDist_empty, Metric.infDist_empty, mul_zero]

end Metric

namespace DifferentialGeometry.Analysis.Convex

theorem supportFunction_preimage_eq_mul_sq_supportFunction (L : E →ₗ[ℝ] F) {c : ℝ}
    (_hc : 0 ≤ c) (hL : ∀ x, ‖x‖ = c * ‖L x‖) (C : Set F)
    (hsurj : ∀ z ∈ C, ∃ y : E, L y = z) (ν : E) (hCne : C.Nonempty)
    (hCbdd : BddAbove {r : ℝ | ∃ z ∈ C, r = inner ℝ (L ν) z}) :
    supportFunction (L ⁻¹' C) ν = c ^ 2 * supportFunction C (L ν) := by
  let S : Set ℝ := {r | ∃ z ∈ C, r = inner ℝ (L ν) z}
  let T : Set ℝ := {r | ∃ y, y ∈ L ⁻¹' C ∧ r = inner ℝ ν y}
  have hset : T = {r | ∃ s ∈ S, r = c ^ 2 * s} := by
    ext r
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨inner ℝ (L ν) (L y), ⟨L y, hy, rfl⟩, inner_eq_mul_inner_of_norm_eq_mul_norm L hL ν y⟩
    · rintro ⟨s, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨y, hyz⟩ := hsurj z hz
      refine ⟨y, ?_, ?_⟩
      · rwa [mem_preimage, hyz]
      · rw [← hyz]
        exact (inner_eq_mul_inner_of_norm_eq_mul_norm L hL ν y).symm
  have hc2 : 0 ≤ c ^ 2 := by nlinarith
  have hscale : sSup {r : ℝ | ∃ s ∈ S, r = c ^ 2 * s} = c ^ 2 * sSup S :=
    sSup_mul_image hc2 hCbdd (by
      obtain ⟨z, hz⟩ := hCne
      exact ⟨inner ℝ (L ν) z, z, hz, rfl⟩)
  change sSup T = c ^ 2 * sSup S
  rw [hset, hscale]


theorem supportFunction_submodule_eq_of_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Submodule ℝ E) {T : Set E} (hT : T ⊆ W)
    {ν : E} (hν : ν ∈ W) :
    supportFunction (F := W) (Subtype.val ⁻¹' T) ⟨ν, hν⟩ =
      supportFunction (F := E) T ν := by
  unfold supportFunction
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(y : E), hy, by rw [Submodule.coe_inner]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hT hy⟩, hy, by rw [Submodule.coe_inner]⟩

end DifferentialGeometry.Analysis.Convex
