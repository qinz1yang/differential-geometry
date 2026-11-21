/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.HeightPerturbation
public import DifferentialGeometry.Topology.PiecewiseLinear.Product
public import DifferentialGeometry.Topology.PiecewiseLinear.TriangleFiber

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem snd_eq_endpoint_of_mem_triangle_fiber_boundary
    {b : ℝ × ℝ → ℝ} {r t : ℝ}
    (hh : ∀ y ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun x => b (x, y)) (Icc 0 (1 - y)))
    (hl : StrictMonoOn (fun y => b (0, y)) (Icc (0 : ℝ) 1))
    (hr : StrictAntiOn (fun y => b (1 - y, y)) (Icc (0 : ℝ) 1))
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hbij : BijOn Prod.snd
      {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ b z = r} (Icc 0 t))
    {z : ℝ × ℝ} (hz : (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ b z = r)
    (hbd : z.1 = 0 ∨ z.2 = 0 ∨ z.1 + z.2 = 1) : z.2 = 0 ∨ z.2 = t := by
  obtain ⟨w, hw, hwt⟩ := hbij.surjOn (show t ∈ Icc 0 t from ⟨ht.1, le_rfl⟩)
  have hy : z.2 ∈ Icc (0 : ℝ) 1 := ⟨hz.1.2.1, by linarith [hz.1.1, hz.1.2.2]⟩
  have hyt : z.2 ≤ t := (hbij.mapsTo hz).2
  have hw₁ : w.1 ∈ Icc 0 (1 - t) := by
    change w.2 = t at hwt
    exact ⟨hw.1.1, by linarith [hw.1.2.2]⟩
  have hbw : b (w.1, t) = r := by
    change w.2 = t at hwt
    simpa only [← hwt] using hw.2
  have hlo : b (0, t) ≤ r :=
    ((hh t ht).monotoneOn ⟨le_rfl, by linarith [ht.2]⟩ hw₁ hw₁.1).trans_eq hbw
  have hhi : r ≤ b (1 - t, t) :=
    hbw.symm.trans_le ((hh t ht).monotoneOn hw₁ ⟨by linarith [ht.2], le_rfl⟩ hw₁.2)
  rcases hbd with hx | hy0 | hxy
  · right
    apply le_antisymm hyt
    apply le_of_not_gt
    intro hlt
    have h := hl hy ht hlt
    have heq : b (0, z.2) = r := by simpa only [← hx] using hz.2
    linarith
  · exact Or.inl hy0
  · right
    apply le_antisymm hyt
    apply le_of_not_gt
    intro hlt
    have h := hr hy ht hlt
    have hx : 1 - z.2 = z.1 := by linarith
    have heq : b (1 - z.2, z.2) = r := by simpa only [hx] using hz.2
    linarith

theorem exists_isPLHomeomorphOn_snd_triangle_fiber_with_boundary
    {b : ℝ × ℝ → ℝ} {r : ℝ}
    (hb : IsPiecewiseAffineOn b {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1})
    (hh : ∀ y ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun x => b (x, y)) (Icc 0 (1 - y)))
    (hl : StrictMonoOn (fun y => b (0, y)) (Icc (0 : ℝ) 1))
    (hr : StrictAntiOn (fun y => b (1 - y, y)) (Icc (0 : ℝ) 1))
    (h₀ : b (0, 0) < r) (h₁ : r < b (1, 0)) :
    ∃ t ∈ Ioc (0 : ℝ) 1, IsPLHomeomorphOn Prod.snd
      {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ b z = r} (Icc 0 t) ∧
      ∀ z, (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) → b z = r →
        (z.1 = 0 ∨ z.2 = 0 ∨ z.1 + z.2 = 1 ↔ z.2 = 0 ∨ z.2 = t) := by
  obtain ⟨t, ht, hPL⟩ := exists_isPLHomeomorphOn_snd_triangle_fiber hb hh hl hr h₀ h₁
  have hforward : ∀ {z : ℝ × ℝ},
      ((0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ b z = r) →
      (z.1 = 0 ∨ z.2 = 0 ∨ z.1 + z.2 = 1) → z.2 = 0 ∨ z.2 = t :=
    snd_eq_endpoint_of_mem_triangle_fiber_boundary hh hl hr
    ⟨ht.1.le, ht.2⟩ hPL.bijOn
  have hend : ∃ z : ℝ × ℝ, (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ b z = r ∧
      z.2 = t ∧ (z.1 = 0 ∨ z.1 + z.2 = 1) := by
    by_cases hmid : r ≤ b (0, 1)
    · obtain ⟨u, hu, hbu, -⟩ := exists_bijOn_snd_triangle_fiber_of_monotone
        hb.continuousOn hh hl hr.antitoneOn h₀ hmid
      have hz : 0 ≤ (0 : ℝ) ∧ 0 ≤ u ∧ 0 + u ≤ 1 := ⟨le_rfl, hu.1.le, by simpa using hu.2⟩
      have hut : u = t := (hforward ⟨hz, hbu⟩ (Or.inl rfl)).resolve_left hu.1.ne'
      exact ⟨(0, u), hz, hbu, hut, Or.inl rfl⟩
    · have hcont : ContinuousOn (fun y => b (1 - y, y)) (Icc (0 : ℝ) 1) := by
        apply hb.continuousOn.comp (by fun_prop : Continuous (fun y : ℝ => (1 - y, y))).continuousOn
        intro y hy
        change 0 ≤ 1 - y ∧ 0 ≤ y ∧ 1 - y + y ≤ 1
        exact ⟨by linarith [hy.2], hy.1, by linarith⟩
      obtain ⟨u, hu, hbu⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont
        (show r ∈ Icc (b (1 - 1, 1)) (b (1 - 0, 0)) from by
          simpa using And.intro (le_of_not_ge hmid) h₁.le)
      have hupos : 0 < u := lt_of_le_of_ne hu.1 fun hu0 => by
        subst u
        simp only [sub_zero] at hbu
        exact h₁.ne hbu.symm
      have hz : 0 ≤ 1 - u ∧ 0 ≤ u ∧ 1 - u + u ≤ 1 :=
        ⟨by linarith [hu.2], hu.1, by linarith⟩
      have hut : u = t := (hforward ⟨hz, hbu⟩ (Or.inr (Or.inr (by ring)))).resolve_left hupos.ne'
      exact ⟨(1 - u, u), hz, hbu, hut, Or.inr (by ring)⟩
  obtain ⟨w, hw, hbw, hwt, hwbd⟩ := hend
  refine ⟨t, ht, hPL, fun z hz hbz => ⟨hforward ⟨hz, hbz⟩, ?_⟩⟩
  rintro (hz0 | hzt)
  · exact Or.inr (Or.inl hz0)
  · have hzw : z = w := hPL.bijOn.injOn ⟨hz, hbz⟩ ⟨hw, hbw⟩ (hzt.trans hwt.symm)
    rw [hzw]
    exact hwbd.imp_right Or.inr

theorem triangle_fiber_bounds_of_monotone {b : ℝ × ℝ → ℝ}
    (hh : ∀ y ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun x => b (x, y)) (Icc 0 (1 - y)))
    (hl : StrictMonoOn (fun y => b (0, y)) (Icc (0 : ℝ) 1))
    (hr : StrictAntiOn (fun y => b (1 - y, y)) (Icc (0 : ℝ) 1))
    {z : ℝ × ℝ} (hz : 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) :
    b (0, 0) ≤ b z ∧ b z ≤ b (1, 0) ∧
      (b z = b (0, 0) ↔ z = (0, 0)) ∧ (b z = b (1, 0) ↔ z = (1, 0)) := by
  have hy : z.2 ∈ Icc (0 : ℝ) 1 := ⟨hz.2.1, by linarith [hz.1, hz.2.2]⟩
  have hx : z.1 ∈ Icc 0 (1 - z.2) := ⟨hz.1, by linarith [hz.2.2]⟩
  have hz₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hleft := hl.monotoneOn hz₀ hy hy.1
  have hleft' := (hh z.2 hy).monotoneOn ⟨le_rfl, by linarith [hy.2]⟩ hx hx.1
  have hright := hr.antitoneOn hz₀ hy hy.1
  have hright' := (hh z.2 hy).monotoneOn hx ⟨by linarith [hy.2], le_rfl⟩ hx.2
  simp only [sub_zero] at hright
  refine ⟨hleft.trans hleft', hright'.trans hright, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hbz
    change b (z.1, z.2) = _ at hbz
    have hy0 : z.2 = 0 := hl.injOn hy hz₀ (le_antisymm (hleft'.trans_eq hbz) hleft)
    have hx0 : z.1 = 0 := (hh z.2 hy).injOn hx ⟨le_rfl, by linarith [hy.2]⟩ (by
      simpa only [hy0] using hbz)
    exact Prod.ext hx0 hy0
  · rintro rfl
    rfl
  · intro hbz
    change b (z.1, z.2) = _ at hbz
    have hy0 : z.2 = 0 := hr.injOn hy hz₀ (by
      simpa only [sub_zero] using le_antisymm hright (hbz.symm.trans_le hright'))
    have hx1 : z.1 = 1 := by
      apply (hh 0 hz₀).injOn
        (show z.1 ∈ Icc 0 (1 - 0) from by simpa only [hy0] using hx)
        (show (1 : ℝ) ∈ Icc 0 (1 - 0) from by norm_num)
      simpa only [hy0] using hbz
    exact Prod.ext hx1 hy0
  · rintro rfl
    rfl

theorem exists_isPLHomeomorphOn_snd_triangle_fiber_preserving_edges
    {b : ℝ × ℝ → ℝ} {r : ℝ}
    (hb : IsPiecewiseAffineOn b {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1})
    (hh : ∀ y ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun x => b (x, y)) (Icc 0 (1 - y)))
    (hl : StrictMonoOn (fun y => b (0, y)) (Icc (0 : ℝ) 1))
    (hr : StrictAntiOn (fun y => b (1 - y, y)) (Icc (0 : ℝ) 1))
    (h₀ : b (0, 0) < r) (h₁ : r < b (1, 0)) :
    ∃ t ∈ Ioc (0 : ℝ) 1, IsPLHomeomorphOn Prod.snd
      {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ b z = r} (Icc 0 t) ∧
      ∀ z, (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) → b z = r →
        (z.1 = 0 ↔ z.2 = t ∧ r ≤ b (0, 1)) ∧
        (z.1 + z.2 = 1 ↔ z.2 = t ∧ b (0, 1) ≤ r) := by
  obtain ⟨t, ht, hPL, hbd⟩ := exists_isPLHomeomorphOn_snd_triangle_fiber_with_boundary
    hb hh hl hr h₀ h₁
  refine ⟨t, ht, hPL, fun z hz hbz => ?_⟩
  have hy : z.2 ∈ Icc (0 : ℝ) 1 := ⟨hz.2.1, by linarith [hz.1, hz.2.2]⟩
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hlo : b (0, z.2) ≤ b (0, 1) := hl.monotoneOn hy hone hy.2
  have hhi : b (0, 1) ≤ b (1 - z.2, z.2) := by
    simpa only [sub_self] using hr.antitoneOn hy hone hy.2
  have hleft : z.1 = 0 → z.2 = t ∧ r ≤ b (0, 1) := by
    intro hx
    have hbzy : b (0, z.2) = r := by simpa only [← hx] using hbz
    refine ⟨?_, hbzy.symm.trans_le hlo⟩
    refine ((hbd z hz hbz).mp (Or.inl hx)).resolve_left fun hy0 => ?_
    rw [hy0] at hbzy
    exact h₀.ne hbzy
  have hright : z.1 + z.2 = 1 → z.2 = t ∧ b (0, 1) ≤ r := by
    intro hxy
    have hx : 1 - z.2 = z.1 := by linarith
    have hbzy : b (1 - z.2, z.2) = r := by simpa only [hx] using hbz
    refine ⟨?_, hhi.trans_eq hbzy⟩
    refine ((hbd z hz hbz).mp (Or.inr (Or.inr hxy))).resolve_left fun hy0 => ?_
    rw [hy0, sub_zero] at hbzy
    exact h₁.ne hbzy.symm
  refine ⟨⟨hleft, ?_⟩, ⟨hright, ?_⟩⟩
  · rintro ⟨hyt, hrle⟩
    rcases (hbd z hz hbz).mpr (Or.inr hyt) with hx | hy0 | hxy
    · exact hx
    · exact False.elim (ht.1.ne (hy0.symm.trans hyt))
    · have hx : 1 - z.2 = z.1 := by linarith
      have hbzy : b (1 - z.2, z.2) = r := by simpa only [hx] using hbz
      have hy1 : z.2 = 1 := hr.injOn hy hone (by
        simpa only [sub_self] using le_antisymm (hbzy.trans_le hrle) hhi)
      linarith
  · rintro ⟨hyt, hrle⟩
    rcases (hbd z hz hbz).mpr (Or.inr hyt) with hx | hy0 | hxy
    · have hbzy : b (0, z.2) = r := by simpa only [← hx] using hbz
      have hy1 : z.2 = 1 := hl.injOn hy hone (le_antisymm hlo (hrle.trans_eq hbzy.symm))
      linarith
    · exact False.elim (ht.1.ne (hy0.symm.trans hyt))
    · exact hxy

theorem triangle_fiber_min_eq_singleton_of_monotone {b : ℝ × ℝ → ℝ}
    (hh : ∀ y ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun x => b (x, y)) (Icc 0 (1 - y)))
    (hl : StrictMonoOn (fun y => b (0, y)) (Icc (0 : ℝ) 1))
    (hr : StrictAntiOn (fun y => b (1 - y, y)) (Icc (0 : ℝ) 1)) :
    {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ b z = b (0, 0)} = {(0, 0)} := by
  ext z
  constructor
  · rintro ⟨hz, hbz⟩
    exact (triangle_fiber_bounds_of_monotone hh hl hr hz).2.2.1.mp hbz
  · rintro rfl
    norm_num

theorem triangle_fiber_max_eq_singleton_of_monotone {b : ℝ × ℝ → ℝ}
    (hh : ∀ y ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun x => b (x, y)) (Icc 0 (1 - y)))
    (hl : StrictMonoOn (fun y => b (0, y)) (Icc (0 : ℝ) 1))
    (hr : StrictAntiOn (fun y => b (1 - y, y)) (Icc (0 : ℝ) 1)) :
    {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ b z = b (1, 0)} = {(1, 0)} := by
  ext z
  constructor
  · rintro ⟨hz, hbz⟩
    exact (triangle_fiber_bounds_of_monotone hh hl hr hz).2.2.2.mp hbz
  · rintro rfl
    norm_num

theorem triangle_fiber_eq_empty_of_notMem_Icc {b : ℝ × ℝ → ℝ} {r : ℝ}
    (hh : ∀ y ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun x => b (x, y)) (Icc 0 (1 - y)))
    (hl : StrictMonoOn (fun y => b (0, y)) (Icc (0 : ℝ) 1))
    (hr : StrictAntiOn (fun y => b (1 - y, y)) (Icc (0 : ℝ) 1))
    (hrange : r ∉ Icc (b (0, 0)) (b (1, 0))) :
    {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ b z = r} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hz, hbz⟩
  have hbound := triangle_fiber_bounds_of_monotone hh hl hr hz
  exact hrange ⟨hbound.1.trans_eq hbz, hbz.symm.trans_le hbound.2.1⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem isPLHomeomorphOn_scale_Icc {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    IsPLHomeomorphOn (fun x => (u / t) * x) (Icc 0 t) (Icc 0 u) := by
  have ha : 0 < u / t := div_pos hu ht
  have hat : (u / t) * t = u := div_mul_cancel₀ _ ht.ne'
  have hpoly := (isHPolytope_Icc (a := (0 : ℝ)) (b := t)).isPolyhedron
  refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly
    ((isPiecewiseAffineOn_of_affine ((u / t) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap
      isOpen_univ).mono_of_isPolyhedron hpoly (subset_univ _)) ?_
  refine ⟨?_, fun _ _ _ _ h => mul_left_cancel₀ ha.ne' h, ?_⟩
  · intro x hx
    exact ⟨mul_nonneg ha.le hx.1, (mul_le_mul_of_nonneg_left hx.2 ha.le).trans_eq hat⟩
  · intro y hy
    refine ⟨y / (u / t), ⟨div_nonneg hy.1 ha.le, ?_⟩, ?_⟩
    · apply (div_le_iff₀ ha).mpr
      simpa only [mul_comm t, hat] using hy.2
    · exact mul_div_cancel₀ y ha.ne'

theorem exists_isPLHomeomorphOn_triangle_fibers_preserving_edges
    {b c : ℝ × ℝ → ℝ} {r s : ℝ}
    (hb : IsPiecewiseAffineOn b {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1})
    (hc : IsPiecewiseAffineOn c {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1})
    (hbh : ∀ y ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun x => b (x, y)) (Icc 0 (1 - y)))
    (hbl : StrictMonoOn (fun y => b (0, y)) (Icc (0 : ℝ) 1))
    (hbr : StrictAntiOn (fun y => b (1 - y, y)) (Icc (0 : ℝ) 1))
    (hch : ∀ y ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun x => c (x, y)) (Icc 0 (1 - y)))
    (hcl : StrictMonoOn (fun y => c (0, y)) (Icc (0 : ℝ) 1))
    (hcr : StrictAntiOn (fun y => c (1 - y, y)) (Icc (0 : ℝ) 1))
    (hb₀ : b (0, 0) < r) (hb₁ : r < b (1, 0))
    (hc₀ : c (0, 0) < s) (hc₁ : s < c (1, 0))
    (hleft : r ≤ b (0, 1) ↔ s ≤ c (0, 1))
    (hright : b (0, 1) ≤ r ↔ c (0, 1) ≤ s) :
    ∃ g : ℝ × ℝ → ℝ × ℝ, IsPLHomeomorphOn g
      {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ b z = r}
      {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ c z = s} ∧
      ∀ z, (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) → b z = r →
        ((g z).1 = 0 ↔ z.1 = 0) ∧ ((g z).2 = 0 ↔ z.2 = 0) ∧
        ((g z).1 + (g z).2 = 1 ↔ z.1 + z.2 = 1) := by
  obtain ⟨t, ht, hbPL, hbEdge⟩ :=
    exists_isPLHomeomorphOn_snd_triangle_fiber_preserving_edges hb hbh hbl hbr hb₀ hb₁
  obtain ⟨u, hu, hcPL, hcEdge⟩ :=
    exists_isPLHomeomorphOn_snd_triangle_fiber_preserving_edges hc hch hcl hcr hc₀ hc₁
  have hscale := isPLHomeomorphOn_scale_Icc ht.1 hu.1
  let g : ℝ × ℝ → ℝ × ℝ := Function.invFunOn Prod.snd
    {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ c z = s} ∘
      (fun x => (u / t) * x) ∘ Prod.snd
  have hg : IsPLHomeomorphOn g
      {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ b z = r}
      {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ c z = s} :=
    (hbPL.trans hscale).trans hcPL.symm
  refine ⟨g, hg, fun z hz hbz => ?_⟩
  have hgz := hg.bijOn.mapsTo ⟨hz, hbz⟩
  have hcoord : (g z).2 = (u / t) * z.2 :=
    hcPL.bijOn.invOn_invFunOn.2 (hscale.bijOn.mapsTo (hbPL.bijOn.mapsTo ⟨hz, hbz⟩))
  have ha : u / t ≠ 0 := (div_pos hu.1 ht.1).ne'
  have hzero : (g z).2 = 0 ↔ z.2 = 0 := by
    rw [hcoord, mul_eq_zero]
    exact or_iff_right ha
  have htop : (g z).2 = u ↔ z.2 = t := by
    constructor
    · intro h
      apply mul_left_cancel₀ ha
      exact (hcoord.symm.trans h).trans (div_mul_cancel₀ u ht.1.ne').symm
    · intro h
      rw [hcoord, h, div_mul_cancel₀ u ht.1.ne']
  have he₀ := hbEdge z hz hbz
  have he₁ := hcEdge (g z) hgz.1 hgz.2
  refine ⟨?_, hzero, ?_⟩
  · rw [he₁.1, he₀.1]
    exact and_congr htop hleft.symm
  · rw [he₁.2, he₀.2]
    exact and_congr htop hright.symm

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isHPolytope_coordinate_triangle :
    IsHPolytope {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} := by
  have hbox := (isHPolytope_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isHPolytope_Icc (a := (0 : ℝ)) (b := 1))
  have hcut := hbox.inter_affine_le
    (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap 1
  convert hcut using 1
  ext z
  change (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ↔
    ((0 ≤ z.1 ∧ z.1 ≤ 1) ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) ∧ z.1 + z.2 ≤ 1
  constructor
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨⟨⟨hx, by linarith⟩, hy, by linarith⟩, hxy⟩
  · rintro ⟨⟨⟨hx, -⟩, hy, -⟩, hxy⟩
    exact ⟨hx, hy, hxy⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eventually_strictMonoOn_triangle_height
    {G : ℝ × ℝ → E}
    (hG : IsPiecewiseAffineOn G {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1})
    (ℓ : E →L[ℝ] ℝ) {a c d : ℝ} (hc : 0 < c) (hac : c < a)
    (hheight : ∀ z, 0 ≤ z.1 → 0 ≤ z.2 → z.1 + z.2 ≤ 1 →
      ℓ (G z) = a * z.1 + c * z.2 + d) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      (∀ y ∈ Icc (0 : ℝ) 1,
        StrictMonoOn (fun x => f (G (x, y))) (Icc 0 (1 - y))) ∧
      StrictMonoOn (fun y => f (G (0, y))) (Icc (0 : ℝ) 1) ∧
      StrictAntiOn (fun y => f (G (1 - y, y))) (Icc (0 : ℝ) 1) := by
  let T : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}
  have hT : IsPolyhedron T := isHPolytope_coordinate_triangle.isPolyhedron
  obtain ⟨G', k, -, hLip, hEq, -, -⟩ :=
    hG.exists_lipschitz_extension hT isOpen_univ (subset_univ _)
  obtain ⟨δ, hδ, hkδ⟩ := exists_pos_mul_lt
    (a := min c (a - c)) (lt_min hc (sub_pos.mpr hac)) (k : ℝ)
  filter_upwards [Metric.ball_mem_nhds ℓ hδ] with f hf
  have hfδ : ‖f - ℓ‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hf
  have hsmall : ‖f - ℓ‖ * (k : ℝ) < min c (a - c) := by
    calc
      ‖f - ℓ‖ * (k : ℝ) ≤ δ * (k : ℝ) := mul_le_mul_of_nonneg_right hfδ.le k.coe_nonneg
      _ = (k : ℝ) * δ := mul_comm _ _
      _ < min c (a - c) := hkδ
  let b : ℝ × ℝ → ℝ := fun z => a * z.1 + c * z.2 + d + (f - ℓ) (G' z)
  have hbEq : EqOn b (fun z => f (G z)) T := by
    rintro z ⟨hx, hy, hxy⟩
    dsimp only [b]
    rw [hEq ⟨hx, hy, hxy⟩, sub_apply, hheight z hx hy hxy]
    ring
  have hbLip : LipschitzWith (‖f - ℓ‖₊ * k)
      (fun z => b z - (a * z.1 + c * z.2 + d)) := by
    have heq : (fun z => b z - (a * z.1 + c * z.2 + d)) = (f - ℓ) ∘ G' := by
      funext z
      dsimp only [b, Function.comp_apply]
      ring
    rw [heq]
    exact (f - ℓ).lipschitzWith.comp hLip
  obtain ⟨hh, hl, hr⟩ := strictMonoOn_triangle_slices_of_lipschitz_sub_affine hbLip
    (show ((‖f - ℓ‖₊ * k : NNReal) : ℝ) < c from lt_of_lt_of_le hsmall (min_le_left _ _))
    (show ((‖f - ℓ‖₊ * k : NNReal) : ℝ) < a - c from lt_of_lt_of_le hsmall (min_le_right _ _))
  refine ⟨?_, ?_, ?_⟩
  · intro y hy x hx x' hx' hxx
    have hbx := hbEq (show (x, y) ∈ T from ⟨hx.1, hy.1, by linarith [hx.2]⟩)
    have hbx' := hbEq (show (x', y) ∈ T from ⟨hx'.1, hy.1, by linarith [hx'.2]⟩)
    rw [← hbx, ← hbx']
    exact hh y hy hx hx' hxx
  · intro y hy y' hy' hyy
    have hby := hbEq (show (0, y) ∈ T from ⟨le_rfl, hy.1, by simpa using hy.2⟩)
    have hby' := hbEq (show (0, y') ∈ T from ⟨le_rfl, hy'.1, by simpa using hy'.2⟩)
    rw [← hby, ← hby']
    exact hl hy hy' hyy
  · intro y hy y' hy' hyy
    have hby := hbEq (show (1 - y, y) ∈ T from ⟨by linarith [hy.2], hy.1, by linarith⟩)
    have hby' := hbEq (show (1 - y', y') ∈ T from ⟨by linarith [hy'.2], hy'.1, by linarith⟩)
    rw [← hby, ← hby']
    exact hr hy hy' hyy

theorem eventually_exists_isPLHomeomorphOn_triangle_fiber_of_affine_height
    {G : ℝ × ℝ → E}
    (hG : IsPiecewiseAffineOn G {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1})
    (ℓ : E →L[ℝ] ℝ) {a c d : ℝ} (hc : 0 < c) (hac : c < a)
    (hheight : ∀ z, 0 ≤ z.1 → 0 ≤ z.2 → z.1 + z.2 ≤ 1 →
      ℓ (G z) = a * z.1 + c * z.2 + d) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∀ r, f (G (0, 0)) < r → r < f (G (1, 0)) →
      ∃ t ∈ Ioc (0 : ℝ) 1, IsPLHomeomorphOn Prod.snd
        {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ f (G z) = r} (Icc 0 t) := by
  filter_upwards [eventually_strictMonoOn_triangle_height hG ℓ hc hac hheight] with f hf
  intro r h₀ h₁
  exact exists_isPLHomeomorphOn_snd_triangle_fiber
    (hG.affine_comp f.toLinearMap.toAffineMap) hf.1 hf.2.1 hf.2.2 h₀ h₁

theorem eventually_isPLBall_image_triangle_fiber_of_affine_height [FiniteDimensional ℝ E]
    {G : ℝ × ℝ → E}
    (hG : IsPiecewiseAffineOn G {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1})
    (hinj : InjOn G {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1})
    (ℓ : E →L[ℝ] ℝ) {a c d : ℝ} (hc : 0 < c) (hac : c < a)
    (hheight : ∀ z, 0 ≤ z.1 → 0 ≤ z.2 → z.1 + z.2 ≤ 1 →
      ℓ (G z) = a * z.1 + c * z.2 + d) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∀ r, f (G (0, 0)) < r → r < f (G (1, 0)) →
      IsPLBall 1 ((G '' {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}) ∩ {x | f x = r}) := by
  filter_upwards [eventually_exists_isPLHomeomorphOn_triangle_fiber_of_affine_height
    hG ℓ hc hac hheight] with f hf
  intro r h₀ h₁
  obtain ⟨t, ht, hPL⟩ := hf r h₀ h₁
  have hball := (isPLBall_Icc ht.1).of_isPLHomeomorphOn hPL.symm
  apply hball.of_isPLHomeomorphOn
  refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hball.isPolyhedron
    (hG.mono_of_isPolyhedron hball.isPolyhedron (fun _ hz => hz.1)) ?_
  refine ⟨?_, hinj.mono (fun _ hz => hz.1), ?_⟩
  · intro z hz
    exact ⟨⟨z, hz.1, rfl⟩, hz.2⟩
  · rintro x ⟨⟨z, hz, rfl⟩, hfx⟩
    exact ⟨z, ⟨hz, hfx⟩, rfl⟩

theorem eventually_isPLBall_affine_triangle_image_fiber [FiniteDimensional ℝ E]
    (A : (ℝ × ℝ) →ᵃ[ℝ] E) (hA : Function.Injective A)
    (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ) (ℓ : E →L[ℝ] ℝ)
    (hheight : ∀ x, ℓ (H x) = ℓ x)
    (hmin : ℓ (A (0, 0)) < ℓ (A (0, 1))) (hmax : ℓ (A (0, 1)) < ℓ (A (1, 0))) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      ∀ r, f (H (A (0, 0))) < r → r < f (H (A (1, 0))) →
        IsPLBall 1 ((H '' (A '' {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1})) ∩
          {x | f x = r}) := by
  have hApl := (isPiecewiseAffineOn_of_affine A isOpen_univ).mono_of_isPolyhedron
    isHPolytope_coordinate_triangle.isPolyhedron (subset_univ _)
  have hG : IsPiecewiseAffineOn (H ∘ A)
      {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} := by
    simpa only [preimage_univ, inter_univ] using hH.isPiecewiseAffineOn.comp hApl
  let a : ℝ := ℓ (A.linear (1, 0))
  let c : ℝ := ℓ (A.linear (0, 1))
  let d : ℝ := ℓ (A 0)
  have hℓA : ∀ z : ℝ × ℝ, ℓ (A z) = a * z.1 + c * z.2 + d := by
    intro z
    have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
    have hlin : A.linear z = z.1 • A.linear (1, 0) + z.2 • A.linear (0, 1) := by
      calc
        A.linear z = A.linear (z.1 • (1, 0) + z.2 • (0, 1)) := congrArg A.linear hz
        _ = _ := by rw [map_add, map_smul, map_smul]
    have hAz : A z = A.linear z + A 0 := by simpa using A.map_vadd 0 z
    rw [hAz, hlin, map_add, map_add, map_smul, map_smul]
    dsimp only [a, c, d, smul_eq_mul]
    ring
  have hc : 0 < c := by
    rw [hℓA, hℓA] at hmin
    dsimp at hmin
    linarith
  have hac : c < a := by
    rw [hℓA, hℓA] at hmax
    dsimp at hmax
    linarith
  have hresult := eventually_isPLBall_image_triangle_fiber_of_affine_height hG
    (H.injective.comp hA).injOn ℓ hc hac
    (fun z _ _ _ => (hheight (A z)).trans (hℓA z))
  simpa only [Function.comp_apply, image_image] using hresult

theorem eventually_exists_isPLHomeomorphOn_triangle_fiber_preserving_edges
    {G : ℝ × ℝ → E}
    (hG : IsPiecewiseAffineOn G {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1})
    (ℓ : E →L[ℝ] ℝ) {a c d : ℝ} (hc : 0 < c) (hac : c < a)
    (hheight : ∀ z, 0 ≤ z.1 → 0 ≤ z.2 → z.1 + z.2 ≤ 1 →
      ℓ (G z) = a * z.1 + c * z.2 + d) {p : E}
    (hunique : ∀ z ∈ ({(0, 0), (0, 1), (1, 0)} : Set (ℝ × ℝ)),
      ℓ (G z) = ℓ p → G z = p) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ g : ℝ × ℝ → ℝ × ℝ, IsPLHomeomorphOn g
      {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ f (G z) = f p}
      {z | (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ ℓ (G z) = ℓ p} ∧
      ∀ z, (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) → f (G z) = f p →
        ((g z).1 = 0 ↔ z.1 = 0) ∧ ((g z).2 = 0 ↔ z.2 = 0) ∧
        ((g z).1 + (g z).2 = 1 ↔ z.1 + z.2 = 1) := by
  have hmono := eventually_strictMonoOn_triangle_height hG ℓ hc hac hheight
  obtain ⟨hℓh, hℓl, hℓr⟩ := hmono.self_of_nhds
  let V : Set E := {G (0, 0), G (0, 1), G (1, 0), p}
  have hV : V.Finite := by simp [V]
  filter_upwards [hmono, eventually_preserves_strict_order hV ℓ] with f hf horder
  by_cases hlo : ℓ (G (0, 0)) < ℓ p
  · by_cases hhi : ℓ p < ℓ (G (1, 0))
    · have hflo : f (G (0, 0)) < f p := horder _ (by simp [V]) _ (by simp [V]) hlo
      have hfhi : f p < f (G (1, 0)) := horder _ (by simp [V]) _ (by simp [V]) hhi
      have hcompare : (f p ≤ f (G (0, 1)) ↔ ℓ p ≤ ℓ (G (0, 1))) ∧
          (f (G (0, 1)) ≤ f p ↔ ℓ (G (0, 1)) ≤ ℓ p) := by
        rcases lt_trichotomy (ℓ (G (0, 1))) (ℓ p) with hlt | heq | hgt
        · have hflt := horder _ (show G (0, 1) ∈ V by simp [V]) _ (show p ∈ V by simp [V]) hlt
          exact ⟨iff_of_false (not_le.mpr hflt) (not_le.mpr hlt), iff_of_true hflt.le hlt.le⟩
        · have hpoint := hunique (0, 1) (by simp) heq
          simp [hpoint]
        · have hfgt := horder _ (show p ∈ V by simp [V]) _ (show G (0, 1) ∈ V by simp [V]) hgt
          exact ⟨iff_of_true hfgt.le hgt.le, iff_of_false (not_le.mpr hfgt) (not_le.mpr hgt)⟩
      exact exists_isPLHomeomorphOn_triangle_fibers_preserving_edges
        (hG.affine_comp f.toLinearMap.toAffineMap) (hG.affine_comp ℓ.toLinearMap.toAffineMap)
        hf.1 hf.2.1 hf.2.2 hℓh hℓl hℓr hflo hfhi hlo hhi hcompare.1 hcompare.2
    · rcases lt_or_eq_of_le (le_of_not_gt hhi) with hmax | heq
      · have hfmax := horder _ (show G (1, 0) ∈ V by simp [V]) _ (show p ∈ V by simp [V]) hmax
        have hnew := triangle_fiber_eq_empty_of_notMem_Icc (b := fun z => f (G z)) (r := f p) hf.1
            hf.2.1 hf.2.2
          (fun h => (not_le.mpr hfmax) h.2)
        have hold := triangle_fiber_eq_empty_of_notMem_Icc (b := fun z => ℓ (G z)) (r := ℓ p) hℓh
            hℓl hℓr
          (fun h => (not_le.mpr hmax) h.2)
        refine ⟨id, ?_, fun _ _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩
        rw [hnew, hold]
        exact IsPolyhedron.empty.isPLHomeomorphOn_id
      · have hpoint := hunique (1, 0) (by simp) heq
        have hnew := triangle_fiber_max_eq_singleton_of_monotone (b := fun z => f (G z)) hf.1 hf.2.1
            hf.2.2
        have hold := triangle_fiber_max_eq_singleton_of_monotone (b := fun z => ℓ (G z)) hℓh hℓl hℓr
        rw [hpoint] at hnew hold
        refine ⟨id, ?_, fun _ _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩
        rw [hnew, hold]
        exact (isHPolytope_singleton (1, 0)).isPolyhedron.isPLHomeomorphOn_id
  · rcases lt_or_eq_of_le (le_of_not_gt hlo) with hmin | heq
    · have hfmin := horder _ (show p ∈ V by simp [V]) _ (show G (0, 0) ∈ V by simp [V]) hmin
      have hnew := triangle_fiber_eq_empty_of_notMem_Icc (b := fun z => f (G z)) (r := f p) hf.1
          hf.2.1 hf.2.2
        (fun h => (not_le.mpr hfmin) h.1)
      have hold := triangle_fiber_eq_empty_of_notMem_Icc (b := fun z => ℓ (G z)) (r := ℓ p) hℓh hℓl
          hℓr
        (fun h => (not_le.mpr hmin) h.1)
      refine ⟨id, ?_, fun _ _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩
      rw [hnew, hold]
      exact IsPolyhedron.empty.isPLHomeomorphOn_id
    · have hpoint := hunique (0, 0) (by simp) heq.symm
      have hnew := triangle_fiber_min_eq_singleton_of_monotone (b := fun z => f (G z)) hf.1 hf.2.1
          hf.2.2
      have hold := triangle_fiber_min_eq_singleton_of_monotone (b := fun z => ℓ (G z)) hℓh hℓl hℓr
      rw [hpoint] at hnew hold
      refine ⟨id, ?_, fun _ _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩
      rw [hnew, hold]
      exact (isHPolytope_singleton (0, 0)).isPolyhedron.isPLHomeomorphOn_id

end DifferentialGeometry.Topology.PiecewiseLinear
