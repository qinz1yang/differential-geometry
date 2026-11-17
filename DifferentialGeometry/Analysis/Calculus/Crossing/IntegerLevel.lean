module

public import DifferentialGeometry.Analysis.Calculus.Crossing.CurveCrossing

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {h : ℝ → ℝ}

theorem exists_unique_cross_of_add_one (hh : ContDiff ℝ 1 h)
    (hreg : ∀ t (k : ℤ), h t = k → deriv h t ≠ 0) (hper : ∀ t, h (t + 1) = h t + 1)
    (hno : ∀ t t', t < t' → (∃ k : ℤ, h t = k) → (∃ k : ℤ, h t' = k) →
      (∀ u ∈ Ioo t t', ∀ j : ℤ, h u ≠ j) → h t ≠ h t') :
    ∃ t₀ : ℝ, ∃ k : ℤ, h t₀ = k ∧ 0 < deriv h t₀ ∧
      ∀ u ∈ Ioo t₀ (t₀ + 1), (k : ℝ) < h u ∧ h u < k + 1 := by
  have hno' : ∀ t ∈ (univ : Set ℝ), ∀ t' ∈ (univ : Set ℝ), t < t' → (∃ k : ℤ, h t = k) →
      (∃ k : ℤ, h t' = k) → (∀ u ∈ Ioo t t', ∀ j : ℤ, h u ≠ j) → h t ≠ h t' :=
    fun t _ t' _ => hno t t'
  obtain ⟨t₀, k, hk⟩ := exists_cross_of_add_one hh.continuous hper
  have hc₁ : ∃ j : ℤ, h (t₀ + 1) = j := ⟨k + 1, by rw [hper, hk]; push_cast; ring⟩
  have hpos : 0 < deriv h t₀ := by
    by_contra hn
    have hneg : deriv h t₀ < 0 := lt_of_le_of_ne (not_lt.mp hn) (hreg t₀ k hk)
    obtain ⟨hreg', hno''⟩ := neg_hypotheses hreg hno'
    have := (cross_propagate (show ContDiff ℝ 1 (-h) from hh.neg) hreg' ordConnected_univ hno''
      (mem_univ t₀) ⟨-k, by simp [hk]⟩ (by rw [deriv.neg]; linarith) (t₀ + 1) (mem_univ _)
      (by linarith) (by obtain ⟨j, hj⟩ := hc₁; exact ⟨-j, by simp [hj]⟩)).2
    simp only [Pi.neg_apply, hper] at this
    linarith
  refine ⟨t₀, k, hk, hpos, ?_⟩
  have hnoc : ∀ u ∈ Ioo t₀ (t₀ + 1), ∀ j : ℤ, h u ≠ j := by
    intro u hu j hj
    obtain ⟨hd, hlt⟩ := cross_propagate hh hreg ordConnected_univ hno' (mem_univ t₀) ⟨k, hk⟩
      hpos u (mem_univ u) hu.1 ⟨j, hj⟩
    have hlt' := (cross_propagate hh hreg ordConnected_univ hno' (mem_univ u) ⟨j, hj⟩ hd
      (t₀ + 1) (mem_univ _) hu.2 hc₁).2
    rw [hper, hk, hj] at hlt'
    rw [hk, hj] at hlt
    have h3 : k < j := by exact_mod_cast hlt
    have h4 : j < k + 1 := by exact_mod_cast hlt'
    omega
  exact forall_mem_Ioo_of_cross_pos hh (by linarith) hk hpos hnoc

theorem forall_ne_int_of_eq_endpoint (hh : ContDiff ℝ 1 h)
    (hreg : ∀ t (k : ℤ), h t = k → deriv h t ≠ 0) {a b : ℝ} (hend : h a = h b)
    (hna : ∀ k : ℤ, h a ≠ k)
    (hno : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t < t' → (∃ k : ℤ, h t = k) →
      (∃ k : ℤ, h t' = k) → (∀ u ∈ Ioo t t', ∀ j : ℤ, h u ≠ j) → h t ≠ h t') :
    ∀ t ∈ Icc a b, ∀ k : ℤ, h t ≠ k := by
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ 1 g → (∀ t (k : ℤ), g t = k → deriv g t ≠ 0) →
      g a = g b → (∀ k : ℤ, g a ≠ k) →
      (∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t < t' → (∃ k : ℤ, g t = k) →
        (∃ k : ℤ, g t' = k) → (∀ u ∈ Ioo t t', ∀ j : ℤ, g u ≠ j) → g t ≠ g t') →
      ∀ y₁ ∈ Icc a b, (∃ k : ℤ, g y₁ = k) → 0 < deriv g y₁ →
      (∀ t ∈ Icc a b, (∃ k : ℤ, g t = k) → y₁ ≤ t) → False := by
    intro g hg hgreg hgend hgna hgno y₁ hy₁ hc₁ hpos hmin
    set F := {t | t ∈ Icc a b ∧ ∃ k : ℤ, g t = k}
    obtain ⟨y₂, hy₂F, hy₂max⟩ := Set.exists_max_image F id (finite_cross hg hgreg a b)
      ⟨y₁, hy₁, hc₁⟩
    have h12 : y₁ ≤ y₂ := hy₂max y₁ ⟨hy₁, hc₁⟩
    have hgood : 0 < deriv g y₂ ∧ g y₁ ≤ g y₂ := by
      rcases eq_or_lt_of_le h12 with he | hlt
      · rw [← he]
        exact ⟨hpos, le_rfl⟩
      · have := cross_propagate hg hgreg ordConnected_Icc hgno hy₁ hc₁ hpos y₂ hy₂F.1 hlt
          hy₂F.2
        exact ⟨this.1, this.2.le⟩
    obtain ⟨k₁, hk₁⟩ := hc₁
    obtain ⟨k₂, hk₂⟩ := hy₂F.2
    have ha1 : a < y₁ := by
      rcases eq_or_lt_of_le hy₁.1 with he | hlt
      · exact absurd (he ▸ hk₁) (hgna k₁)
      · exact hlt
    have hb2 : y₂ < b := by
      rcases eq_or_lt_of_le hy₂F.1.2 with he | hlt
      · exact absurd (by rw [hgend, ← he]; exact hk₂) (hgna k₂)
      · exact hlt
    have hnoa : ∀ u ∈ Ioo a y₁, ∀ j : ℤ, g u ≠ j := by
      intro u hu j hj
      have := hmin u ⟨hu.1.le, by linarith [hu.2, hy₁.2]⟩ ⟨j, hj⟩
      linarith [hu.2]
    have hnob : ∀ u ∈ Ioo y₂ b, ∀ j : ℤ, g u ≠ j := by
      intro u hu j hj
      have := hy₂max u ⟨⟨by linarith [hu.1, hy₂F.1.1], hu.2.le⟩, ⟨j, hj⟩⟩
      simp only [id] at this
      linarith [hu.1]
    have hA := (mem_Icc_of_forall_Ioo hg.continuous ha1
      (forall_mem_Ioo_of_cross_pos' hg ha1 hk₁ hpos hnoa)).1
    have hB := (mem_Icc_of_forall_Ioo hg.continuous hb2
      (forall_mem_Ioo_of_cross_pos hg hb2 hk₂ hgood.1 hnob)).2
    have hA' : g a < k₁ := lt_of_le_of_ne hA.2 (hgna k₁)
    have hB' : (k₂ : ℝ) < g b := lt_of_le_of_ne hB.1 (fun he => hgna k₂ (by rw [hgend, he]))
    rw [hk₁, hk₂] at hgood
    linarith [hgood.2]
  intro t ht k hk
  set F := {t | t ∈ Icc a b ∧ ∃ k : ℤ, h t = k}
  obtain ⟨y₁, hy₁F, hy₁min⟩ := Set.exists_min_image F id (finite_cross hh hreg a b)
    ⟨t, ht, k, hk⟩
  obtain ⟨k₁, hk₁⟩ := hy₁F.2
  have hmin : ∀ t ∈ Icc a b, (∃ k : ℤ, h t = k) → y₁ ≤ t := fun t ht hc => hy₁min t ⟨ht, hc⟩
  rcases lt_or_gt_of_ne (hreg y₁ k₁ hk₁) with hneg | hpos
  · obtain ⟨hreg', hno'⟩ := neg_hypotheses hreg hno
    have hcross (t : ℝ) : (∃ k : ℤ, (-h) t = k) → ∃ k : ℤ, h t = k := by
      rintro ⟨k, hk⟩
      exact ⟨-k, by simp only [Pi.neg_apply] at hk; push_cast; linarith⟩
    refine key (-h) (show ContDiff ℝ 1 (-h) from hh.neg) hreg' (by simp [hend])
      (fun k hk => hna (-k) (by simp only [Pi.neg_apply] at hk; push_cast; linarith)) hno' y₁
      hy₁F.1 ⟨-k₁, by simp [hk₁]⟩ (by rw [deriv.neg]; linarith)
      (fun t ht hc => hmin t ht (hcross t hc))
  · exact key h hh hreg hend hna hno y₁ hy₁F.1 ⟨k₁, hk₁⟩ hpos hmin
end DifferentialGeometry.Analysis
