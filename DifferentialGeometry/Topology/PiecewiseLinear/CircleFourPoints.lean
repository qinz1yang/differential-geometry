/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LateralAnnulusLevels
public import DifferentialGeometry.Topology.PiecewiseLinear.MobiusEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.LateralBandReversal
public import DifferentialGeometry.Topology.PiecewiseLinear.ChartImagePLCell
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcs
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleIntersection
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscutExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereDisk

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem isPLHomeomorphOn_comp_mul_add_Icc {A : Set E} {α : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc 0 1) A) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsPLHomeomorphOn (fun x => α ((b - a) * x + a)) (Icc 0 1) (α '' Icc a b) := by
  have h := isPLHomeomorphOn_mul_add_Icc (sub_pos.mpr hab)
    (show (b - a) * 0 + a = a by ring) (show (b - a) * 1 + a = b by ring)
  exact h.trans (hα.restrict isHPolytope_Icc.isPolyhedron (Icc_subset_Icc ha hb))

theorem isPLHomeomorphOn_comp_one_sub {A : Set E} {α : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc 0 1) A) :
    IsPLHomeomorphOn (fun x => α (1 - x)) (Icc 0 1) A :=
  isPLHomeomorphOn_one_sub.trans hα

theorem exists_isPLHomeomorphOn_Icc_concat {A B : Set E} {α β : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc 0 1) A) (hβ : IsPLHomeomorphOn β (Icc 0 1) B)
    (hβ0 : β 0 = α 1) (hAB : A ∩ B = {α 1}) :
    ∃ l : ℝ → E, IsPLHomeomorphOn l (Icc 0 1) (A ∪ B) ∧ l 0 = α 0 ∧ l (1 / 2) = α 1 ∧
      l 1 = β 1 := by
  have h₁ := isPLHomeomorphOn_mul_add_Icc (two_pos : (0 : ℝ) < 2)
    (show (2 : ℝ) * 0 + 0 = 0 by ring) (show (2 : ℝ) * (1 / 2) + 0 = 1 by ring)
  have h₂ := isPLHomeomorphOn_mul_add_Icc (two_pos : (0 : ℝ) < 2)
    (show (2 : ℝ) * (1 / 2) + -1 = 0 by ring) (show (2 : ℝ) * 1 + -1 = 1 by ring)
  have hf₁ := h₁.trans hα
  have hf₂ := h₂.trans hβ
  have hinter : Icc (0 : ℝ) (1 / 2) ∩ Icc (1 / 2) 1 = {1 / 2} := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2, -⟩
      exact le_antisymm h1 h2
    · rintro rfl
      norm_num
  obtain ⟨l, hl, hl₁, hl₂⟩ := exists_isPLHomeomorphOn_union isHPolytope_Icc.isPolyhedron
    isHPolytope_Icc.isPolyhedron hf₁ hf₂ (by
      rw [hinter]
      rintro x rfl
      simp only [Function.comp_apply]
      rw [show (2 : ℝ) * (1 / 2) + 0 = 1 by ring, show (2 : ℝ) * (1 / 2) + -1 = 0 by ring, hβ0])
    (by
      rw [hinter, hAB]
      rintro y rfl
      exact ⟨1 / 2, rfl, by simp only [Function.comp_apply]; norm_num⟩)
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hl
  refine ⟨l, hl, ?_, ?_, ?_⟩
  · rw [hl₁ ⟨le_rfl, by norm_num⟩]
    simp
  · rw [hl₁ ⟨by norm_num, le_rfl⟩]
    simp only [Function.comp_apply]
    norm_num
  · rw [hl₂ ⟨by norm_num, le_rfl⟩]
    simp only [Function.comp_apply]
    norm_num

theorem exists_isPLHomeomorphOn_arc_map_mid {A : Set E} {A' : Set F} {α : ℝ → E}
    {α' : ℝ → F} (hα : IsPLHomeomorphOn α (Icc 0 1) A) (hα' : IsPLHomeomorphOn α' (Icc 0 1) A')
    {s s' : ℝ} (hs : s ∈ Ioo 0 1) (hs' : s' ∈ Ioo 0 1) :
    ∃ f : E → F, IsPLHomeomorphOn f A A' ∧ f (α 0) = α' 0 ∧ f (α 1) = α' 1 ∧
      f (α s) = α' s' := by
  obtain ⟨φ, hφ, hφ0, hφ1, hφs⟩ := exists_isPLHomeomorphOn_Icc_fixing_endpoints hs hs'
  have hinv : ∀ x ∈ Icc (0 : ℝ) 1, Function.invFunOn α (Icc 0 1) (α x) = x :=
    fun x hx => hα.bijOn.invOn_invFunOn.1 hx
  refine ⟨α' ∘ φ ∘ Function.invFunOn α (Icc 0 1), hα.symm.trans (hφ.trans hα'), ?_, ?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [hinv 0 ⟨le_rfl, zero_le_one⟩, hφ0]
  · simp only [Function.comp_apply]
    rw [hinv 1 ⟨zero_le_one, le_rfl⟩, hφ1]
  · simp only [Function.comp_apply]
    rw [hinv s ⟨hs.1.le, hs.2.le⟩, hφs]

theorem exists_isPLHomeomorphOn_of_arc_pairs {A B : Set E} {A' B' : Set F} {α β : ℝ → E}
    {α' β' : ℝ → F} (hα : IsPLHomeomorphOn α (Icc 0 1) A) (hβ : IsPLHomeomorphOn β (Icc 0 1) B)
    (hα' : IsPLHomeomorphOn α' (Icc 0 1) A') (hβ' : IsPLHomeomorphOn β' (Icc 0 1) B')
    (hβ0 : β 0 = α 0) (hβ1 : β 1 = α 1) (hβ'0 : β' 0 = α' 0) (hβ'1 : β' 1 = α' 1)
    (hAB : A ∩ B = {α 0, α 1}) (hAB' : A' ∩ B' = {α' 0, α' 1}) {s r s' r' : ℝ}
    (hs : s ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) (hs' : s' ∈ Ioo 0 1) (hr' : r' ∈ Ioo 0 1) :
    ∃ γ : E → F, IsPLHomeomorphOn γ (A ∪ B) (A' ∪ B') ∧ γ (α 0) = α' 0 ∧ γ (α s) = α' s' ∧
      γ (α 1) = α' 1 ∧ γ (β r) = β' r' := by
  obtain ⟨f, hf, hf0, hf1, hfs⟩ := exists_isPLHomeomorphOn_arc_map_mid hα hα' hs hs'
  obtain ⟨g, hg, hg0, hg1, hgr⟩ := exists_isPLHomeomorphOn_arc_map_mid hβ hβ' hr hr'
  have hI : IsPLBall 1 (Icc (0 : ℝ) 1) := isPLBall_Icc zero_lt_one
  obtain ⟨γ, hγ, hγf, hγg⟩ := exists_isPLHomeomorphOn_union
    (hI.of_isPLHomeomorphOn hα).isPolyhedron (hI.of_isPLHomeomorphOn hβ).isPolyhedron hf hg
    (by
      rw [hAB]
      rintro x (rfl | rfl)
      · rw [hf0, ← hβ0, hg0, hβ'0]
      · rw [hf1, ← hβ1, hg1, hβ'1])
    (by
      rw [hAB, hAB']
      rintro y (rfl | rfl)
      · exact ⟨α 0, Or.inl rfl, hf0⟩
      · exact ⟨α 1, Or.inr rfl, hf1⟩)
  have hmemA : ∀ x ∈ Icc (0 : ℝ) 1, α x ∈ A := fun x hx => hα.bijOn.mapsTo hx
  have hmemB : ∀ x ∈ Icc (0 : ℝ) 1, β x ∈ B := fun x hx => hβ.bijOn.mapsTo hx
  refine ⟨γ, hγ, (hγf (hmemA 0 ⟨le_rfl, zero_le_one⟩)).trans hf0,
    (hγf (hmemA s ⟨hs.1.le, hs.2.le⟩)).trans hfs,
    (hγf (hmemA 1 ⟨zero_le_one, le_rfl⟩)).trans hf1,
    (hγg (hmemB r ⟨hr.1.le, hr.2.le⟩)).trans hgr⟩

theorem exists_arc_pair_of_two_interior {A B : Set E} {α β : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc 0 1) A) (hβ : IsPLHomeomorphOn β (Icc 0 1) B)
    (hβ0 : β 0 = α 0) (hβ1 : β 1 = α 1) (hAB : A ∩ B = {α 0, α 1}) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (h₁₂ : s₁ < s₂) (hs₂ : s₂ < 1) :
    ∃ (A₂ B₂ : Set E) (α₂ β₂ : ℝ → E), IsPLHomeomorphOn α₂ (Icc 0 1) A₂ ∧
      IsPLHomeomorphOn β₂ (Icc 0 1) B₂ ∧ α₂ 0 = α 0 ∧ α₂ 1 = α s₂ ∧ β₂ 0 = α 0 ∧
        β₂ 1 = α s₂ ∧ α₂ (s₁ / s₂) = α s₁ ∧ β₂ (1 / 2) = α 1 ∧ A₂ ∪ B₂ = A ∪ B ∧
          A₂ ∩ B₂ = {α 0, α s₂} ∧ s₁ / s₂ ∈ Ioo 0 1 := by
  have hs₂pos : 0 < s₂ := hs₁.trans h₁₂
  have hsub := isPLHomeomorphOn_comp_mul_add_Icc hα le_rfl hs₂pos hs₂.le
  simp only [sub_zero, add_zero] at hsub
  have hrev := isPLHomeomorphOn_comp_mul_add_Icc (isPLHomeomorphOn_comp_one_sub hα)
    le_rfl (sub_pos.mpr hs₂) (sub_le_self 1 hs₂pos.le)
  simp only [sub_zero, add_zero] at hrev
  have hrevimg : (fun x => α (1 - x)) '' Icc 0 (1 - s₂) = α '' Icc s₂ 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simp⟩
  rw [hrevimg] at hrev
  have hinj := hα.bijOn.injOn
  have hB1 : α 1 ∈ B := hβ1 ▸ hβ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hmeet : B ∩ α '' Icc s₂ 1 = {α 1} := by
    ext z
    constructor
    · rintro ⟨hzB, x, hx, rfl⟩
      have hzA : α x ∈ A ∩ B := ⟨hα.bijOn.mapsTo ⟨hs₂pos.le.trans hx.1, hx.2⟩, hzB⟩
      rw [hAB] at hzA
      rcases hzA with h | h
      · exfalso
        have := hinj ⟨hs₂pos.le.trans hx.1, hx.2⟩ ⟨le_rfl, zero_le_one⟩ h
        linarith [hx.1]
      · exact h
    · rintro rfl
      exact ⟨hB1, 1, ⟨hs₂.le, le_rfl⟩, rfl⟩
  obtain ⟨l, hl, hl0, hlhalf, hl1⟩ := exists_isPLHomeomorphOn_Icc_concat hβ hrev
    (by simp [hβ1]) (by rw [hβ1]; exact hmeet)
  refine ⟨α '' Icc 0 s₂, B ∪ α '' Icc s₂ 1, fun x => α (s₂ * x), l, hsub, hl, by simp,
    by simp, hl0.trans hβ0, ?_, ?_, hlhalf.trans hβ1, ?_, ?_,
    ⟨div_pos hs₁ hs₂pos, (div_lt_one hs₂pos).mpr h₁₂⟩⟩
  · rw [hl1]
    simp
  · simp only
    rw [mul_div_cancel₀ s₁ hs₂pos.ne']
  · rw [← union_assoc, union_comm (α '' Icc 0 s₂) B, union_assoc, ← image_union,
      Icc_union_Icc_eq_Icc hs₂pos.le hs₂.le, hα.image_eq, union_comm]
  · have hA0 : α 0 ∈ B := hβ0 ▸ hβ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hzB | ⟨y, hy, hyx⟩⟩
      · have hzA : α x ∈ A ∩ B := ⟨hα.bijOn.mapsTo ⟨hx.1, hx.2.trans hs₂.le⟩, hzB⟩
        rw [hAB] at hzA
        rcases hzA with h | h
        · exact Or.inl h
        · exfalso
          have := hinj ⟨hx.1, hx.2.trans hs₂.le⟩ ⟨zero_le_one, le_rfl⟩ h
          linarith [hx.2]
      · have hxy := hinj ⟨hs₂pos.le.trans hy.1, hy.2⟩ ⟨hx.1, hx.2.trans hs₂.le⟩ hyx
        right
        rw [← hyx, show y = s₂ by linarith [hy.1, hx.2, hxy]]
        exact mem_singleton _
    · rintro (rfl | rfl)
      · exact ⟨⟨0, ⟨le_rfl, hs₂pos.le⟩, rfl⟩, Or.inl hA0⟩
      · exact ⟨⟨s₂, ⟨hs₂pos.le, le_rfl⟩, rfl⟩, Or.inr ⟨s₂, ⟨le_rfl, hs₂.le⟩, rfl⟩⟩

theorem exists_isPLHomeomorphOn_circle_four_points {A B : Set E} {α β : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc 0 1) A) (hβ : IsPLHomeomorphOn β (Icc 0 1) B)
    (hβ0 : β 0 = α 0) (hβ1 : β 1 = α 1) (hAB : A ∩ B = {α 0, α 1}) {s r : ℝ}
    (hs : s ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) {S' : Set F} (hS' : IsPLSphere 1 S')
    {w : Fin 4 → F} (hw : ∀ i, w i ∈ S') (hwinj : Function.Injective w) :
    ∃ (π : Equiv.Perm (Fin 4)) (γ : E → F), IsPLHomeomorphOn γ (A ∪ B) S' ∧
      γ (α 0) = w (π 0) ∧ γ (α s) = w (π 1) ∧ γ (α 1) = w (π 2) ∧ γ (β r) = w (π 3) := by
  obtain ⟨A', B', α', β', hα', hβ', hα'0, hα'1, hβ'0, hβ'1, hU, hI⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hS' (hw 0) (hw 2) (hwinj.ne (by decide))
  have finish : ∀ (π : Equiv.Perm (Fin 4)) (A₂ B₂ : Set F) (α₂ β₂ : ℝ → F) (s₂ r₂ : ℝ),
      IsPLHomeomorphOn α₂ (Icc 0 1) A₂ → IsPLHomeomorphOn β₂ (Icc 0 1) B₂ → β₂ 0 = α₂ 0 →
        β₂ 1 = α₂ 1 → A₂ ∩ B₂ = {α₂ 0, α₂ 1} → A₂ ∪ B₂ = S' → s₂ ∈ Ioo 0 1 →
          r₂ ∈ Ioo 0 1 → α₂ 0 = w (π 0) → α₂ s₂ = w (π 1) → α₂ 1 = w (π 2) →
            β₂ r₂ = w (π 3) →
              ∃ (π : Equiv.Perm (Fin 4)) (γ : E → F), IsPLHomeomorphOn γ (A ∪ B) S' ∧
                γ (α 0) = w (π 0) ∧ γ (α s) = w (π 1) ∧ γ (α 1) = w (π 2) ∧
                  γ (β r) = w (π 3) := by
    intro π A₂ B₂ α₂ β₂ s₂ r₂ hα₂ hβ₂ hβ₂0 hβ₂1 hI₂ hU₂ hs₂ hr₂ e0 e1 e2 e3
    obtain ⟨γ, hγ, h0, h1, h2, h3⟩ := exists_isPLHomeomorphOn_of_arc_pairs hα hβ hα₂ hβ₂ hβ0
      hβ1 hβ₂0 hβ₂1 hAB hI₂ hs hr hs₂ hr₂
    exact ⟨π, γ, hU₂ ▸ hγ, h0.trans e0, h1.trans e1, h2.trans e2, h3.trans e3⟩
  have hloc : ∀ i : Fin 4, i ≠ 0 → i ≠ 2 →
      (∃ x ∈ Ioo (0 : ℝ) 1, α' x = w i) ∨ (∃ x ∈ Ioo (0 : ℝ) 1, β' x = w i) := by
    intro i hi0 hi2
    have hmem : w i ∈ A' ∪ B' := hU.symm ▸ hw i
    have hne : w i ∉ ({w 0, w 2} : Set F) := by
      rintro (h | h)
      · exact hi0 (hwinj h)
      · exact hi2 (hwinj h)
    rcases hmem with h | h
    · left
      have hmem' : w i ∈ A' \ {α' 0, α' 1} := ⟨h, by rwa [hα'0, hα'1]⟩
      rw [← hα'.image_Ioo_eq_sdiff_endpoints zero_lt_one] at hmem'
      obtain ⟨x, hx, hxw⟩ := hmem'
      exact ⟨x, hx, hxw⟩
    · right
      have hmem' : w i ∈ B' \ {β' 0, β' 1} := ⟨h, by rwa [hβ'0, hβ'1]⟩
      rw [← hβ'.image_Ioo_eq_sdiff_endpoints zero_lt_one] at hmem'
      obtain ⟨x, hx, hxw⟩ := hmem'
      exact ⟨x, hx, hxw⟩
  have h13 : w 1 ≠ w 3 := hwinj.ne (by decide)
  have hβ'0' : β' 0 = α' 0 := hβ'0.trans hα'0.symm
  have hβ'1' : β' 1 = α' 1 := hβ'1.trans hα'1.symm
  have hI' : A' ∩ B' = {α' 0, α' 1} := by rw [hI, hα'0, hα'1]
  have hIsymm : B' ∩ A' = {β' 0, β' 1} := by rw [inter_comm, hI, hβ'0, hβ'1]
  have p23 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 ∧ (Equiv.swap (2 : Fin 4) 3) 1 = 1 ∧
      (Equiv.swap (2 : Fin 4) 3) 2 = 3 ∧ (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
  have p13 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 ∧ (Equiv.swap (1 : Fin 4) 3) 1 = 3 ∧
      (Equiv.swap (1 : Fin 4) 3) 2 = 2 ∧ (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have pc : ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 3)) 0 = 0 ∧
      ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 3)) 1 = 3 ∧
      ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 3)) 2 = 1 ∧
      ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 3)) 3 = 2 := by decide
  rcases hloc 1 (by decide) (by decide) with ⟨s₁, hs₁, h1⟩ | ⟨r₁, hr₁, h1⟩ <;>
    rcases hloc 3 (by decide) (by decide) with ⟨s₃, hs₃, h3⟩ | ⟨r₃, hr₃, h3⟩
  · rcases lt_trichotomy s₁ s₃ with hlt | heq | hgt
    · obtain ⟨A₂, B₂, α₂, β₂, hα₂, hβ₂, e0, e1, f0, f1, em, fm, hU₂, hI₂, hm⟩ :=
        exists_arc_pair_of_two_interior hα' hβ' hβ'0' hβ'1' hI' hs₁.1 hlt hs₃.2
      refine finish (Equiv.swap (2 : Fin 4) 3) A₂ B₂ α₂ β₂ _ (1 / 2) hα₂ hβ₂ (f0.trans e0.symm)
          (f1.trans e1.symm)
        (by rw [hI₂, e0, e1]) (hU₂.trans (hU)) hm ⟨by norm_num, by norm_num⟩ ?_ ?_ ?_ ?_
      · rw [p23.1, e0, hα'0]
      · rw [p23.2.1, em, h1]
      · rw [p23.2.2.1, e1, h3]
      · rw [p23.2.2.2, fm, hα'1]
    · exact absurd (h1.symm.trans (heq ▸ h3)) h13
    · obtain ⟨A₂, B₂, α₂, β₂, hα₂, hβ₂, e0, e1, f0, f1, em, fm, hU₂, hI₂, hm⟩ :=
        exists_arc_pair_of_two_interior hα' hβ' hβ'0' hβ'1' hI' hs₃.1 hgt hs₁.2
      refine finish ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 3)) A₂ B₂ α₂ β₂ _ (1 / 2) hα₂
          hβ₂ (f0.trans e0.symm) (f1.trans e1.symm)
        (by rw [hI₂, e0, e1]) (hU₂.trans (hU)) hm ⟨by norm_num, by norm_num⟩ ?_ ?_ ?_ ?_
      · rw [pc.1, e0, hα'0]
      · rw [pc.2.1, em, h3]
      · rw [pc.2.2.1, e1, h1]
      · rw [pc.2.2.2, fm, hα'1]
  · refine finish (Equiv.refl _) A' B' α' β' s₁ r₃ hα' hβ' hβ'0' hβ'1' hI' hU hs₁ hr₃ ?_ ?_ ?_ ?_
    · exact hα'0
    · exact h1
    · exact hα'1
    · exact h3
  · refine finish (Equiv.swap (1 : Fin 4) 3) A' B' α' β' s₃ r₁ hα' hβ' hβ'0' hβ'1' hI' hU hs₃ hr₁
        ?_ ?_ ?_ ?_
    · rw [p13.1]
      exact hα'0
    · rw [p13.2.1]
      exact h3
    · rw [p13.2.2.1]
      exact hα'1
    · rw [p13.2.2.2]
      exact h1
  · rcases lt_trichotomy r₁ r₃ with hlt | heq | hgt
    · obtain ⟨A₂, B₂, α₂, β₂, hα₂, hβ₂, e0, e1, f0, f1, em, fm, hU₂, hI₂, hm⟩ :=
        exists_arc_pair_of_two_interior hβ' hα' hβ'0'.symm hβ'1'.symm hIsymm hr₁.1 hlt hr₃.2
      refine finish (Equiv.swap (2 : Fin 4) 3) A₂ B₂ α₂ β₂ _ (1 / 2) hα₂ hβ₂ (f0.trans e0.symm)
          (f1.trans e1.symm)
        (by rw [hI₂, e0, e1]) (hU₂.trans (by rw [union_comm, hU])) hm ⟨by norm_num, by norm_num⟩
        ?_ ?_ ?_ ?_
      · rw [p23.1, e0, hβ'0]
      · rw [p23.2.1, em, h1]
      · rw [p23.2.2.1, e1, h3]
      · rw [p23.2.2.2, fm, hβ'1]
    · exact absurd (h1.symm.trans (heq ▸ h3)) h13
    · obtain ⟨A₂, B₂, α₂, β₂, hα₂, hβ₂, e0, e1, f0, f1, em, fm, hU₂, hI₂, hm⟩ :=
        exists_arc_pair_of_two_interior hβ' hα' hβ'0'.symm hβ'1'.symm hIsymm hr₃.1 hgt hr₁.2
      refine finish ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 3)) A₂ B₂ α₂ β₂ _ (1 / 2) hα₂
          hβ₂ (f0.trans e0.symm) (f1.trans e1.symm)
        (by rw [hI₂, e0, e1]) (hU₂.trans (by rw [union_comm, hU])) hm ⟨by norm_num, by norm_num⟩
        ?_ ?_ ?_ ?_
      · rw [pc.1, e0, hβ'0]
      · rw [pc.2.1, em, h3]
      · rw [pc.2.2.1, e1, h1]
      · rw [pc.2.2.2, fm, hβ'1]

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_Icc_biUnion_of_chain {A : ℕ → Set E} {γ : ℕ → ℝ → E} (n : ℕ)
    (hγ : ∀ i ≤ n, IsPLHomeomorphOn (γ i) (Icc 0 1) (A i))
    (hnext : ∀ i < n, γ (i + 1) 0 = γ i 1)
    (hadj : ∀ i < n, A i ∩ A (i + 1) = {γ i 1})
    (hfar : ∀ i j, j ≤ n → i + 1 < j → Disjoint (A i) (A j)) :
    ∃ l : ℝ → E, IsPLHomeomorphOn l (Icc 0 1) (⋃ i ∈ Finset.range (n + 1), A i) ∧
      l 0 = γ 0 0 ∧ l 1 = γ n 1 := by
  induction n with
  | zero =>
    refine ⟨γ 0, ?_, rfl, rfl⟩
    simpa using hγ 0 le_rfl
  | succ n ih =>
    obtain ⟨l, hl, hl0, hl1⟩ := ih (fun i hi => hγ i (by omega)) (fun i hi => hnext i (by omega))
      (fun i hi => hadj i (by omega)) (fun i j hj hij => hfar i j (by omega) hij)
    have hmeet : (⋃ i ∈ Finset.range (n + 1), A i) ∩ A (n + 1) = {l 1} := by
      rw [hl1, iUnion₂_inter]
      apply Subset.antisymm
      · refine iUnion₂_subset fun i hi => ?_
        have hi' : i < n + 1 := Finset.mem_range.mp hi
        by_cases hin : i = n
        · rw [hin, hadj n (by omega)]
        · rw [(hfar i (n + 1) le_rfl (by omega)).inter_eq]
          exact empty_subset _
      · rw [singleton_subset_iff]
        exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (by omega),
          (hadj n (by omega)).symm.subset (mem_singleton _)⟩
    obtain ⟨l', hl', hl'0, -, hl'1⟩ := exists_isPLHomeomorphOn_Icc_concat hl (hγ (n + 1) le_rfl)
      (by rw [hnext n (by omega), hl1]) hmeet
    refine ⟨l', ?_, hl'0.trans hl0, hl'1⟩
    rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
    exact hl'

theorem isPLSphere_one_biUnion_of_cycle {A : ℕ → Set E} {γ : ℕ → ℝ → E} (n : ℕ)
    (hγ : ∀ i ≤ n + 2, IsPLHomeomorphOn (γ i) (Icc 0 1) (A i))
    (hnext : ∀ i < n + 2, γ (i + 1) 0 = γ i 1)
    (hclose : γ (n + 2) 1 = γ 0 0)
    (hadj : ∀ i < n + 2, A i ∩ A (i + 1) = {γ i 1})
    (hlast : A 0 ∩ A (n + 2) = {γ 0 0})
    (hfar : ∀ i j, j ≤ n + 2 → i + 1 < j → (i, j) ≠ (0, n + 2) → Disjoint (A i) (A j)) :
    IsPLSphere 1 (⋃ i ∈ Finset.range (n + 3), A i) := by
  obtain ⟨l, hl, hl0, hl1⟩ := exists_isPLHomeomorphOn_Icc_biUnion_of_chain (A := A) (γ := γ)
    (n + 1) (fun i hi => hγ i (by omega)) (fun i hi => hnext i (by omega))
    (fun i hi => hadj i (by omega))
    (fun i j hj hij => hfar i j (by omega) hij
      (fun h => by simp only [Prod.mk.injEq] at h; omega))
  have hδ := isPLHomeomorphOn_comp_one_sub (hγ (n + 2) le_rfl)
  have hδ0 : (fun x => γ (n + 2) (1 - x)) 0 = l 0 := by
    simp only [sub_zero]
    rw [hclose, hl0]
  have hδ1 : (fun x => γ (n + 2) (1 - x)) 1 = l 1 := by
    simp only [sub_self]
    rw [hnext (n + 1) (by omega), hl1]
  have hmeet : (⋃ i ∈ Finset.range (n + 2), A i) ∩ A (n + 2) = {l 0, l 1} := by
    rw [hl0, hl1, iUnion₂_inter]
    apply Subset.antisymm
    · refine iUnion₂_subset fun i hi => ?_
      have hi' : i < n + 2 := Finset.mem_range.mp hi
      by_cases hi0 : i = 0
      · rw [hi0, hlast]
        exact singleton_subset_iff.mpr (mem_insert _ _)
      by_cases hin : i = n + 1
      · rw [hin, hadj (n + 1) (by omega)]
        exact singleton_subset_iff.mpr (mem_insert_of_mem _ (mem_singleton _))
      · rw [(hfar i (n + 2) le_rfl (by omega)
          (fun h => by simp only [Prod.mk.injEq] at h; omega)).inter_eq]
        exact empty_subset _
    · rintro x (rfl | rfl)
      · exact mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega),
          hlast.symm.subset (mem_singleton _)⟩
      · exact mem_iUnion₂.mpr ⟨n + 1, Finset.mem_range.mpr (by omega),
          (hadj (n + 1) (by omega)).symm.subset (mem_singleton _)⟩
  have hS := isPLSphere_one_union_of_isPLHomeomorphOn_Icc hl hδ hδ0 hδ1 hmeet
  rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
  exact hS

end Chain

section Cell

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPLHomeomorphOn_lineMap_Icc_stdSimplex_two :
    IsPLHomeomorphOn (AffineMap.lineMap (k := ℝ) (![1, 0] : Fin 2 → ℝ) ![0, 1]) (Icc 0 1)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) := by
  let L : ℝ →ᵃ[ℝ] (Fin 2 → ℝ) := AffineMap.lineMap ![1, 0] ![0, 1]
  have hL0 : ∀ t : ℝ, L t 0 = 1 - t := by
    intro t
    simp only [L, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    simp
    ring
  have hL1 : ∀ t : ℝ, L t 1 = t := by
    intro t
    simp only [L, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    simp
  have hLbij : BijOn L (Icc 0 1) (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) := by
    refine ⟨fun t ht => ⟨fun i => ?_, ?_⟩, fun s _ t _ hst => ?_, fun x hx => ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, hL0]
        linarith [ht.2]
      · simp only [Fin.mk_one, Fin.isValue, hL1]
        exact ht.1
    · rw [Fin.sum_univ_two, hL0, hL1]
      ring
    · have := congrFun hst 1
      rwa [hL1, hL1] at this
    · refine ⟨x 1, ⟨hx.1 1, ?_⟩, ?_⟩
      · have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
        linarith [hx.1 0]
      · funext j
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue, hL0]
          have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
          linarith
        · simp only [Fin.mk_one, Fin.isValue, hL1]
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    ((isPiecewiseAffineOn_of_affine L isOpen_univ).mono_of_isPolyhedron
      isHPolytope_Icc.isPolyhedron (subset_univ _)) hLbij

theorem IsPLCellOn.exists_isPLHomeomorphOn_Icc {S B : Set E3} (h : IsPLCellOn 1 S B) :
    ∃ γ : ℝ → E3, IsPLHomeomorphOn γ (Icc 0 1) S ∧ B = {γ 0, γ 1} := by
  obtain ⟨q, hq, hB⟩ := h.exists_isPLHomeomorphOn_image_chart
    (StructureGroupoid.chart_mem_maximalAtlas (plGroupoid 3) (0 : E3))
    (by rw [chartAt_self_eq]; exact subset_univ S)
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, image_id] at hq hB
  subst hB
  refine ⟨q ∘ AffineMap.lineMap (k := ℝ) (![1, 0] : Fin 2 → ℝ) ![0, 1],
    isPLHomeomorphOn_lineMap_Icc_stdSimplex_two.trans hq, ?_⟩
  rw [stdSimplexBoundary_one_eq_pair, image_pair, Function.comp_apply, Function.comp_apply,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]

end Cell

end DifferentialGeometry.Topology.PiecewiseLinear

end
