/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.External.Schoenflies.Subarc
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PlanarJordan

theorem exists_isArcBetween_sdiff_pair_subset_compl
    {A F : Set Schoenflies.Plane} {p q : Schoenflies.Plane}
    (hA : Schoenflies.IsArcBetween A p q) (hF : IsClosed F)
    (hp : p ∈ F) (hq : q ∈ F) (hne : ¬A ⊆ F) :
    ∃ (B : Set Schoenflies.Plane) (a b : Schoenflies.Plane),
      Schoenflies.IsArcBetween B a b ∧ B ⊆ A ∧ a ∈ F ∧ b ∈ F ∧ B \ {a, b} ⊆ Fᶜ := by
  obtain ⟨f, hc, hi, hfA, hf0, hf1⟩ := hA
  let g : ℝ → Schoenflies.Plane := fun t => f (max 0 (min t 1))
  have hclamp : Continuous (fun t : ℝ => max 0 (min t 1)) := by
    fun_prop
  have hclamp_mem : ∀ t : ℝ, max 0 (min t 1) ∈ Icc (0 : ℝ) 1 := by
    intro t
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hgcont : Continuous g :=
    hc.comp_continuous hclamp hclamp_mem
  have hgI : ∀ t ∈ Icc (0 : ℝ) 1, g t = f t := by
    intro t ht
    dsimp [g]
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have hg0 : g 0 = f 0 := by
    exact hgI 0 (left_mem_Icc.2 zero_le_one)
  have hg1 : g 1 = f 1 := by
    exact hgI 1 (right_mem_Icc.2 zero_le_one)
  have hgnonpos : ∀ t : ℝ, t ≤ 0 → g t = f 0 := by
    intro t ht
    dsimp [g]
    rw [min_eq_left (ht.trans zero_le_one), max_eq_left ht]
  have hggeone : ∀ t : ℝ, 1 ≤ t → g t = f 1 := by
    intro t ht
    dsimp [g]
    rw [min_eq_right ht, max_eq_right zero_le_one]
  have hFclosed : IsClosed (g ⁻¹' F) := hF.preimage hgcont
  have hne' : ¬ Icc (0 : ℝ) 1 ⊆ g ⁻¹' F := by
    intro hsub
    apply hne
    rintro y hy
    obtain ⟨t, ht, rfl⟩ := hfA.symm ▸ hy
    exact (hgI t ht) ▸ hsub ht
  obtain ⟨a, b, haF, hbF, hab, hgap⟩ :=
    DifferentialGeometry.Topology.exists_Ioo_subset_compl_of_isClosed
      hFclosed (by change g 0 ∈ F; rw [hg0, hf0]; exact hp) (by change g 1 ∈ F; rw [hg1, hf1]; exact hq) hne'
  have ha0 : 0 ≤ a := by
    by_contra h
    push Not at h
    rcases le_or_gt b 0 with hb0 | hb0
    · obtain ⟨t, hat, htb⟩ := exists_between hab
      have ht0 : t ≤ 0 := htb.le.trans hb0
      exact (hgap ⟨hat, htb⟩) (by change g t ∈ F; rw [hgnonpos t ht0, hf0]; exact hp)
    · exact (hgap ⟨h, hb0⟩) (by change g 0 ∈ F; rw [hg0, hf0]; exact hp)
  have hb1 : b ≤ 1 := by
    by_contra h
    push Not at h
    rcases le_or_gt 1 a with ha1 | ha1
    · obtain ⟨t, hat, htb⟩ := exists_between hab
      have ht1 : 1 ≤ t := ha1.trans hat.le
      exact (hgap ⟨hat, htb⟩) (by change g t ∈ F; rw [hggeone t ht1, hf1]; exact hq)
    · exact (hgap ⟨ha1, h⟩) (by change g 1 ∈ F; rw [hg1, hf1]; exact hq)
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, hab.le.trans hb1⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hab.le, hb1⟩
  have hBI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha0 hb1
  have haF' : f a ∈ F := by
    rw [← hgI a haI]
    exact haF
  have hbF' : f b ∈ F := by
    rw [← hgI b hbI]
    exact hbF
  have hB : Schoenflies.IsArcBetween (f '' Icc a b) (f a) (f b) := by
    simpa only [uIcc_of_le hab.le] using Schoenflies.isArcBetween_subarc_of_injOn_I
      hc hi haI hbI hab.ne
  refine ⟨f '' Icc a b, f a, f b, hB, (image_mono hBI).trans hfA.subset, haF', hbF', ?_⟩
  rintro y ⟨⟨u, hu, rfl⟩, hends⟩ huF
  have hau : a < u := lt_of_le_of_ne hu.1 (fun heq => hends (Or.inl (congrArg f heq.symm)))
  have hub : u < b := lt_of_le_of_ne hu.2 (fun heq => hends (Or.inr (congrArg f heq)))
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hu.1, hu.2.trans hb1⟩
  exact (hgap ⟨hau, hub⟩) (by change g u ∈ F; rw [hgI u huI]; exact huF)

end DifferentialGeometry.Topology.PlanarJordan
