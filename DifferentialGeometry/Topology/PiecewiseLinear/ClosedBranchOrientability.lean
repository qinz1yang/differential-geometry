/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuan Liao
-/
module

public import Mathlib.Data.ZMod.Basic
public import DifferentialGeometry.Topology.PiecewiseLinear.ClosedBranchOrientability.Defs
public import DifferentialGeometry.Topology.PiecewiseLinear.CylinderSplice
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalMonodromy

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem zmodFour_quarterTurn {k : ZMod 4} (h0 : k ≠ 0) (h2 : k ≠ 2) : k = 1 ∨ k = 3 := by
  have h : ∀ m : ZMod 4, m ≠ 0 → m ≠ 2 → m = 1 ∨ m = 3 := by decide
  exact h k h0 h2

theorem zmodFour_quarterTurn_sq {k : ZMod 4} (h0 : k ≠ 0) (h2 : k ≠ 2) (i : ZMod 4) :
    i + k + k = i + 2 := by
  have h : ∀ j m : ZMod 4, m ≠ 0 → m ≠ 2 → j + m + m = j + 2 := by decide
  exact h i k h0 h2

theorem zmodFour_add_two_ne_self (i : ZMod 4) : i + 2 ≠ i := by
  have h : ∀ j : ZMod 4, j + 2 ≠ j := by decide
  exact h i

theorem zmodFour_quarterTurn_sq_ne_self {k : ZMod 4} (h0 : k ≠ 0) (h2 : k ≠ 2) (i : ZMod 4) :
    i + k + k ≠ i := by
  rw [zmodFour_quarterTurn_sq h0 h2 i]
  exact zmodFour_add_two_ne_self i

theorem loopCircle_coe_ne_coe_of_lt_of_lt_add_one {x y : ℝ} (hxy : x < y) (hy : y < x + 1) :
    (y : loopCircle) ≠ (x : loopCircle) := by
  intro h
  obtain ⟨n, hn⟩ := (loopCircle_coe_eq_coe_iff y x).mp h
  have hpos : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  have hlt : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

theorem HasIncreasingCircleLift.exists_lift_eq {ψ : loopCircle → loopCircle}
    (hψ : HasIncreasingCircleLift ψ) {a b : ℝ} (hab : ψ (a : loopCircle) = (b : loopCircle)) :
    ∃ F : ℝ → ℝ, StrictMono F ∧ (∀ t : ℝ, F (t + 1) = F t + 1) ∧
      (∀ t : ℝ, ((F t : ℝ) : loopCircle) = ψ ((t : ℝ) : loopCircle)) ∧ F a = b := by
  obtain ⟨F, hFm, hFp, hFl⟩ := hψ
  obtain ⟨m, hm⟩ := (loopCircle_coe_eq_coe_iff (F a) b).mp ((hFl a).trans hab)
  refine ⟨fun t => F t - (m : ℝ), fun x y hxy => sub_lt_sub_right (hFm hxy) (m : ℝ),
    fun t => ?_, fun t => ?_, ?_⟩
  · change F (t + 1) - (m : ℝ) = F t - (m : ℝ) + 1
    rw [hFp]
    ring
  · refine Eq.trans ?_ (hFl t)
    exact (loopCircle_coe_eq_coe_iff (F t - (m : ℝ)) (F t)).mpr ⟨-m, by push_cast; ring⟩
  · change F a - (m : ℝ) = b
    linarith

theorem HasIncreasingCircleLift.apply_ne_of_interleaved {ψ : loopCircle → loopCircle}
    (hψ : HasIncreasingCircleLift ψ) {α β γ δ : ℝ} (hαβ : α < β) (hβγ : β < γ) (hγδ : γ < δ)
    (hδα : δ < α + 1) (hab : ψ (α : loopCircle) = (β : loopCircle))
    (hcd : ψ (γ : loopCircle) = (δ : loopCircle)) :
    ψ (β : loopCircle) ≠ (α : loopCircle) := by
  intro hba
  obtain ⟨F, hFm, hFp, hFl, hFa⟩ := hψ.exists_lift_eq hab
  have hβ1 : β < α + 1 := by linarith
  have hγ1 : γ < α + 1 := by linarith
  have hlow : β < F β := by
    have h := hFm hαβ
    rwa [hFa] at h
  have hhigh : F β < β + 1 := by
    have h := hFm hβ1
    rwa [hFp, hFa] at h
  obtain ⟨n, hn⟩ := (loopCircle_coe_eq_coe_iff (F β) α).mp ((hFl β).trans hba)
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  have hn2 : n < (2 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 2)
  have hn1 : n = 1 := by omega
  subst hn1
  push_cast at hn
  have hβF : F β = α + 1 := by linarith
  have hlow' : α + 1 < F γ := by
    have h := hFm hβγ
    rwa [hβF] at h
  have hhigh' : F γ < β + 1 := by
    have h := hFm hγ1
    rwa [hFp, hFa] at h
  obtain ⟨k, hk⟩ := (loopCircle_coe_eq_coe_iff (F γ) δ).mp ((hFl γ).trans hcd)
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
  have hk1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
  omega

theorem HasIncreasingCircleLift.apply_apply_eq_of_sheetExchange {ψ : loopCircle → loopCircle}
    (hψ : HasIncreasingCircleLift ψ) {α β γ δ : ℝ} (hαβ : α < β) (hβγ : β < γ) (hγδ : γ < δ)
    (hδα : δ < α + 1)
    (ha : ψ (α : loopCircle) = (β : loopCircle) ∨ ψ (α : loopCircle) = (δ : loopCircle))
    (hb : ψ (β : loopCircle) = (α : loopCircle) ∨ ψ (β : loopCircle) = (γ : loopCircle))
    (hc : ψ (γ : loopCircle) = (β : loopCircle) ∨ ψ (γ : loopCircle) = (δ : loopCircle))
    (hd : ψ (δ : loopCircle) = (α : loopCircle) ∨ ψ (δ : loopCircle) = (γ : loopCircle))
    (hac : ψ (α : loopCircle) ≠ ψ (γ : loopCircle))
    (hbd : ψ (β : loopCircle) ≠ ψ (δ : loopCircle)) :
    ψ (ψ (α : loopCircle)) = (γ : loopCircle) := by
  rcases ha with ha | ha
  · have hcδ : ψ (γ : loopCircle) = (δ : loopCircle) :=
      hc.resolve_left fun hc' => hac (ha.trans hc'.symm)
    have hbγ : ψ (β : loopCircle) = (γ : loopCircle) :=
      hb.resolve_left (hψ.apply_ne_of_interleaved hαβ hβγ hγδ hδα ha hcδ)
    rw [ha, hbγ]
  · have hcβ : ψ (γ : loopCircle) = (β : loopCircle) :=
      hc.resolve_right fun hc' => hac (ha.trans hc'.symm)
    rcases hb with hb | hb
    · have hdγ : ψ (δ : loopCircle) = (γ : loopCircle) :=
        hd.resolve_left fun hd' => hbd (hb.trans hd'.symm)
      rw [ha, hdγ]
    · exfalso
      have hdα : ψ (δ : loopCircle) = (α : loopCircle) :=
        hd.resolve_right fun hd' => hbd (hb.trans hd'.symm)
      have hdα' : ψ (δ : loopCircle) = ((α + 1 : ℝ) : loopCircle) := by
        rw [hdα, AddCircle.coe_add_period]
      exact hψ.apply_ne_of_interleaved hβγ hγδ hδα (by linarith) hb hdα' hcβ

namespace PiecewiseLinear

def IsSheetExchange {E : Type*} (u : E → E) (g : loopCircle → E) (α β γ δ : ℝ) : Prop :=
  α < β ∧ β < γ ∧ γ < δ ∧ δ < α + 1 ∧
    (u (g (α : loopCircle)) = g (β : loopCircle) ∨
      u (g (α : loopCircle)) = g (δ : loopCircle)) ∧
      (u (g (β : loopCircle)) = g (α : loopCircle) ∨
        u (g (β : loopCircle)) = g (γ : loopCircle)) ∧
        (u (g (γ : loopCircle)) = g (β : loopCircle) ∨
          u (g (γ : loopCircle)) = g (δ : loopCircle)) ∧
          (u (g (δ : loopCircle)) = g (α : loopCircle) ∨
            u (g (δ : loopCircle)) = g (γ : loopCircle)) ∧
            u (g (α : loopCircle)) ≠ u (g (γ : loopCircle)) ∧
              u (g (β : loopCircle)) ≠ u (g (δ : loopCircle))

namespace IsSheetExchange

variable {E : Type*} {u : E → E} {g : loopCircle → E} {α β γ δ : ℝ}

theorem lt_fst (h : IsSheetExchange u g α β γ δ) : α < β := h.1

theorem lt_snd (h : IsSheetExchange u g α β γ δ) : β < γ := h.2.1

theorem lt_thd (h : IsSheetExchange u g α β γ δ) : γ < δ := h.2.2.1

theorem lt_period (h : IsSheetExchange u g α β γ δ) : δ < α + 1 := h.2.2.2.1

theorem map_fst (h : IsSheetExchange u g α β γ δ) :
    u (g (α : loopCircle)) = g (β : loopCircle) ∨
      u (g (α : loopCircle)) = g (δ : loopCircle) := h.2.2.2.2.1

theorem map_snd (h : IsSheetExchange u g α β γ δ) :
    u (g (β : loopCircle)) = g (α : loopCircle) ∨
      u (g (β : loopCircle)) = g (γ : loopCircle) := h.2.2.2.2.2.1

theorem map_thd (h : IsSheetExchange u g α β γ δ) :
    u (g (γ : loopCircle)) = g (β : loopCircle) ∨
      u (g (γ : loopCircle)) = g (δ : loopCircle) := h.2.2.2.2.2.2.1

theorem map_fth (h : IsSheetExchange u g α β γ δ) :
    u (g (δ : loopCircle)) = g (α : loopCircle) ∨
      u (g (δ : loopCircle)) = g (γ : loopCircle) := h.2.2.2.2.2.2.2.1

theorem ne_fst (h : IsSheetExchange u g α β γ δ) :
    u (g (α : loopCircle)) ≠ u (g (γ : loopCircle)) := h.2.2.2.2.2.2.2.2.1

theorem ne_snd (h : IsSheetExchange u g α β γ δ) :
    u (g (β : loopCircle)) ≠ u (g (δ : loopCircle)) := h.2.2.2.2.2.2.2.2.2

end IsSheetExchange

namespace SheetExchangeData

theorem isSheetExchange_iff {E : Type*} (d : SheetExchangeData E) :
    IsSheetExchange d.u d.g d.α d.β d.γ d.δ ↔
      d.FirstLtSecond ∧ d.SecondLtThird ∧ d.ThirdLtFourth ∧ d.FourthLtFirstAddOne ∧
        d.FirstMapsToSecondOrFourth ∧ d.SecondMapsToFirstOrThird ∧
        d.ThirdMapsToSecondOrFourth ∧ d.FourthMapsToFirstOrThird ∧
        d.FirstImageNeThirdImage ∧ d.SecondImageNeFourthImage :=
  ⟨fun h => ⟨h.lt_fst, h.lt_snd, h.lt_thd, h.lt_period, h.map_fst, h.map_snd, h.map_thd,
      h.map_fth, h.ne_fst, h.ne_snd⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩

theorem toIsSheetExchange {E : Type*} (d : SheetExchangeData E) (hlt_fst : d.FirstLtSecond)
    (hlt_snd : d.SecondLtThird) (hlt_thd : d.ThirdLtFourth)
    (hlt_period : d.FourthLtFirstAddOne)
    (hmap_fst : d.FirstMapsToSecondOrFourth) (hmap_snd : d.SecondMapsToFirstOrThird)
    (hmap_thd : d.ThirdMapsToSecondOrFourth) (hmap_fth : d.FourthMapsToFirstOrThird)
    (hne_fst : d.FirstImageNeThirdImage) (hne_snd : d.SecondImageNeFourthImage) :
    IsSheetExchange d.u d.g d.α d.β d.γ d.δ :=
  ⟨hlt_fst, hlt_snd, hlt_thd, hlt_period, hmap_fst, hmap_snd, hmap_thd, hmap_fth, hne_fst,
    hne_snd⟩

end SheetExchangeData

variable {E : Type*} [NormedAddCommGroup E]

theorem IsPLCirclePositive.apply_apply_eq_of_sheetExchange {S : Set E} {u : E → E}
    (hu : IsPLCirclePositive S u) (hmu : MapsTo u S S) {g : loopCircle → E} (hgc : Continuous g)
    (hgb : BijOn g univ S) {α β γ δ : ℝ} (hconf : IsSheetExchange u g α β γ δ) :
    u (u (g (α : loopCircle))) = g (γ : loopCircle) := by
  have hkey : ∀ {s t : ℝ}, u (g (s : loopCircle)) = g (t : loopCircle) →
      circleConj g u (s : loopCircle) = (t : loopCircle) := by
    intro s t h
    exact hgb.injOn (mem_univ _) (mem_univ _) ((circleConj_spec hgb hmu _).trans h)
  have hne : ∀ {s t : ℝ}, u (g (s : loopCircle)) ≠ u (g (t : loopCircle)) →
      circleConj g u (s : loopCircle) ≠ circleConj g u (t : loopCircle) := by
    intro s t h hst
    exact h (((circleConj_spec hgb hmu _).symm.trans (congrArg g hst)).trans
      (circleConj_spec hgb hmu _))
  have hmain := (hu.forall_param hmu hgc hgb).apply_apply_eq_of_sheetExchange hconf.lt_fst
    hconf.lt_snd hconf.lt_thd hconf.lt_period (hconf.map_fst.imp hkey hkey)
    (hconf.map_snd.imp hkey hkey) (hconf.map_thd.imp hkey hkey) (hconf.map_fth.imp hkey hkey)
    (hne hconf.ne_fst) (hne hconf.ne_snd)
  have h := congrArg g hmain
  rw [circleConj_spec hgb hmu, circleConj_spec hgb hmu] at h
  exact h

theorem not_isPLCirclePositive_of_closedBranchCase1 {S : Set E} {u : E → E} (hmu : MapsTo u S S)
    {g : loopCircle → E} (hgc : Continuous g) (hgb : BijOn g univ S) {α β γ δ : ℝ}
    (hconf : IsSheetExchange u g α β γ δ)
    (hsq : u (u (g (α : loopCircle))) = g (α : loopCircle)) : ¬ IsPLCirclePositive S u := by
  intro hu
  have hmain := hu.apply_apply_eq_of_sheetExchange hmu hgc hgb hconf
  have hg : g (γ : loopCircle) = g (α : loopCircle) := by
    rw [← hmain]
    exact hsq
  have hcirc : (γ : loopCircle) = (α : loopCircle) :=
    hgb.injOn (mem_univ _) (mem_univ _) hg
  exact loopCircle_coe_ne_coe_of_lt_of_lt_add_one
    (hconf.lt_fst.trans hconf.lt_snd) (hconf.lt_thd.trans hconf.lt_period) hcirc

open Classical in
theorem IsCylindricalDiagram.not_closedBranchCase1 {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E × ℝ → F} (D : Geometry.SimplicialComplex ℝ E)
    (M : Geometry.SimplicialComplex ℝ F) [Finite D.faces] [Finite M.faces]
    (hD : IsPLBall 2 D.space) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hor : IsOrientable 3 M) (hf : IsCylindricalDiagram f D.space M.space) {u : E → E}
    (hu : IsPLHomeomorphOn u D.space D.space) (hfu : ∀ x ∈ D.space, f (x, 0) = f (u x, 1))
    {g : loopCircle → E} (hgc : Continuous g)
    (hgb : BijOn g univ (boundaryComplex 2 D).space) {α β γ δ : ℝ}
    (hconf : IsSheetExchange u g α β γ δ)
    (hsq : u (u (g (α : loopCircle))) = g (α : loopCircle)) : False := by
  have hBsub := boundaryComplex_space_subset 2 D
  have hmu : MapsTo u (boundaryComplex 2 D).space (boundaryComplex 2 D).space := by
    intro x hx
    exact (mem_boundaryComplex_space_iff_of_isPLHomeomorphOn D D
      hD.isCombinatorialManifoldWithBoundary hu (hBsub hx)).mpr hx
  exact not_isPLCirclePositive_of_closedBranchCase1 hmu hgc hgb hconf hsq
    (hf.boundary_isPLCirclePositive_of_bottom_eq_top D M hD hM hor hu hfu)

def upperSpliceBoundary : Set (ℝ × ℝ) := {p | p ∈ spliceSquareBoundary ∧ 0 ≤ p.2}

def lowerSpliceBoundary : Set (ℝ × ℝ) := {p | p ∈ spliceSquareBoundary ∧ p.2 ≤ 0}

theorem mem_upperSpliceBoundary {p : ℝ × ℝ} :
    p ∈ upperSpliceBoundary ↔ p ∈ spliceSquareBoundary ∧ 0 ≤ p.2 := Iff.rfl

theorem mem_lowerSpliceBoundary {p : ℝ × ℝ} :
    p ∈ lowerSpliceBoundary ↔ p ∈ spliceSquareBoundary ∧ p.2 ≤ 0 := Iff.rfl

theorem upperSpliceBoundary_union_lowerSpliceBoundary :
    upperSpliceBoundary ∪ lowerSpliceBoundary = spliceSquareBoundary := by
  ext p
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    rcases le_total (0 : ℝ) p.2 with h2 | h2
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨h, h2⟩

theorem mk_mem_upperSpliceBoundary {x y : ℝ} (hx : -1 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y)
    (hy' : y ≤ 1) (h : x = -1 ∨ x = 1 ∨ y = 1) : (x, y) ∈ upperSpliceBoundary := by
  refine ⟨⟨mem_spliceSquare.mpr ⟨⟨hx, hx'⟩, ⟨by linarith, hy'⟩⟩, ?_⟩, hy⟩
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

theorem mk_mem_lowerSpliceBoundary {x y : ℝ} (hx : -1 ≤ x) (hx' : x ≤ 1) (hy : -1 ≤ y)
    (hy' : y ≤ 0) (h : x = -1 ∨ x = 1 ∨ y = -1) : (x, y) ∈ lowerSpliceBoundary := by
  refine ⟨⟨mem_spliceSquare.mpr ⟨⟨hx, hx'⟩, ⟨hy, by linarith⟩⟩, ?_⟩, hy'⟩
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem upperSpliceBoundary_inter_lowerSpliceBoundary :
    upperSpliceBoundary ∩ lowerSpliceBoundary =
      {((1 : ℝ), (0 : ℝ)), ((-1 : ℝ), (0 : ℝ))} := by
  ext p
  constructor
  · rintro ⟨⟨hb, h1⟩, -, h2⟩
    have hp2 : p.2 = 0 := le_antisymm h2 h1
    rcases hb.2 with h | h | h | h
    · exact Or.inr (Prod.ext_iff.mpr ⟨h, hp2⟩)
    · exact Or.inl (Prod.ext_iff.mpr ⟨h, hp2⟩)
    · exact absurd (h.symm.trans hp2) (by norm_num)
    · exact absurd (h.symm.trans hp2) (by norm_num)
  · rintro (rfl | rfl)
    · exact ⟨mk_mem_upperSpliceBoundary (by norm_num) le_rfl le_rfl (by norm_num)
        (Or.inr (Or.inl rfl)),
        mk_mem_lowerSpliceBoundary (by norm_num) le_rfl (by norm_num) le_rfl
          (Or.inr (Or.inl rfl))⟩
    · exact ⟨mk_mem_upperSpliceBoundary le_rfl (by norm_num) le_rfl (by norm_num) (Or.inl rfl),
        mk_mem_lowerSpliceBoundary le_rfl (by norm_num) (by norm_num) le_rfl (Or.inl rfl)⟩

noncomputable def upperSpliceArc (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 / 4 then (1, 4 * t) else if t ≤ 3 / 4 then (2 - 4 * t, 1) else (-1, 4 - 4 * t)

noncomputable def lowerSpliceArc (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 / 4 then (1, -(4 * t)) else if t ≤ 3 / 4 then (2 - 4 * t, -1) else (-1, -(4 - 4 * t))

theorem upperSpliceArc_of_le {t : ℝ} (ht : t ≤ 1 / 4) : upperSpliceArc t = (1, 4 * t) := ite_eq_left ht

theorem lowerSpliceArc_of_le {t : ℝ} (ht : t ≤ 1 / 4) :
    lowerSpliceArc t = (1, -(4 * t)) := ite_eq_left ht

theorem upperSpliceArc_of_mem {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 3 / 4) :
    upperSpliceArc t = (2 - 4 * t, 1) := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h, upperSpliceArc_of_le le_rfl]
    norm_num
  · unfold upperSpliceArc
    rw [ite_eq_right (not_le.mpr h), ite_eq_left h2]

theorem lowerSpliceArc_of_mem {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 3 / 4) :
    lowerSpliceArc t = (2 - 4 * t, -1) := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h, lowerSpliceArc_of_le le_rfl]
    norm_num
  · unfold lowerSpliceArc
    rw [ite_eq_right (not_le.mpr h), ite_eq_left h2]

theorem upperSpliceArc_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : upperSpliceArc t = (-1, 4 - 4 * t) := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h, upperSpliceArc_of_mem (by norm_num) le_rfl]
    norm_num
  · unfold upperSpliceArc
    rw [ite_eq_right (not_le.mpr (by linarith : (1 : ℝ) / 4 < t)), ite_eq_right (not_le.mpr h)]

theorem lowerSpliceArc_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) :
    lowerSpliceArc t = (-1, -(4 - 4 * t)) := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h, lowerSpliceArc_of_mem (by norm_num) le_rfl]
    norm_num
  · unfold lowerSpliceArc
    rw [ite_eq_right (not_le.mpr (by linarith : (1 : ℝ) / 4 < t)), ite_eq_right (not_le.mpr h)]

theorem upperSpliceArc_cases (t : ℝ) :
    (t ≤ 1 / 4 ∧ upperSpliceArc t = (1, 4 * t)) ∨
      (1 / 4 ≤ t ∧ t ≤ 3 / 4 ∧ upperSpliceArc t = (2 - 4 * t, 1)) ∨
        (3 / 4 ≤ t ∧ upperSpliceArc t = (-1, 4 - 4 * t)) := by
  rcases le_total t (1 / 4 : ℝ) with h | h
  · exact Or.inl ⟨h, upperSpliceArc_of_le h⟩
  · rcases le_total t (3 / 4 : ℝ) with h' | h'
    · exact Or.inr (Or.inl ⟨h, h', upperSpliceArc_of_mem h h'⟩)
    · exact Or.inr (Or.inr ⟨h', upperSpliceArc_of_ge h'⟩)

theorem lowerSpliceArc_cases (t : ℝ) :
    (t ≤ 1 / 4 ∧ lowerSpliceArc t = (1, -(4 * t))) ∨
      (1 / 4 ≤ t ∧ t ≤ 3 / 4 ∧ lowerSpliceArc t = (2 - 4 * t, -1)) ∨
        (3 / 4 ≤ t ∧ lowerSpliceArc t = (-1, -(4 - 4 * t))) := by
  rcases le_total t (1 / 4 : ℝ) with h | h
  · exact Or.inl ⟨h, lowerSpliceArc_of_le h⟩
  · rcases le_total t (3 / 4 : ℝ) with h' | h'
    · exact Or.inr (Or.inl ⟨h, h', lowerSpliceArc_of_mem h h'⟩)
    · exact Or.inr (Or.inr ⟨h', lowerSpliceArc_of_ge h'⟩)

theorem upperSpliceArc_zero : upperSpliceArc 0 = (1, 0) := by
  rw [upperSpliceArc_of_le (by norm_num)]
  norm_num

theorem lowerSpliceArc_zero : lowerSpliceArc 0 = (1, 0) := by
  rw [lowerSpliceArc_of_le (by norm_num)]
  norm_num

theorem upperSpliceArc_one : upperSpliceArc 1 = (-1, 0) := by
  rw [upperSpliceArc_of_ge (by norm_num)]
  norm_num

theorem lowerSpliceArc_one : lowerSpliceArc 1 = (-1, 0) := by
  rw [lowerSpliceArc_of_ge (by norm_num)]
  norm_num

theorem isPiecewiseAffineOn_Icc_of_eqOn {f : ℝ → ℝ × ℝ} {a b : ℝ} {A : ℝ →ᵃ[ℝ] ℝ × ℝ}
    (h : EqOn f A (Icc a b)) : IsPiecewiseAffineOn f (Icc a b) := by
  have h' := isPiecewiseAffineOn_of_forall_isHPolytope (fun _ : Unit => Icc a b)
    (fun _ => isHPolytope_Icc) (fun _ => ⟨A, h⟩)
  rwa [iUnion_const] at h'

theorem isPiecewiseAffineOn_upperSpliceArc :
    IsPiecewiseAffineOn upperSpliceArc (Icc (0 : ℝ) 1) := by
  have e1 : EqOn upperSpliceArc (AffineMap.lineMap ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (4 : ℝ)))
      (Icc (0 : ℝ) (1 / 4)) := by
    intro t ht
    rw [upperSpliceArc_of_le ht.2, AffineMap.lineMap_apply_module]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  have e2 : EqOn upperSpliceArc (AffineMap.lineMap ((2 : ℝ), (1 : ℝ)) ((-2 : ℝ), (1 : ℝ)))
      (Icc (1 / 4 : ℝ) (3 / 4)) := by
    intro t ht
    rw [upperSpliceArc_of_mem ht.1 ht.2, AffineMap.lineMap_apply_module]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  have e3 : EqOn upperSpliceArc (AffineMap.lineMap ((-1 : ℝ), (4 : ℝ)) ((-1 : ℝ), (0 : ℝ)))
      (Icc (3 / 4 : ℝ) 1) := by
    intro t ht
    rw [upperSpliceArc_of_ge ht.1, AffineMap.lineMap_apply_module]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  have h12 := (isPiecewiseAffineOn_Icc_of_eqOn e1).union_of_isClosed
    (isPiecewiseAffineOn_Icc_of_eqOn e2) isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 : ℝ) / 4 ≤ 3 / 4)] at h12
  have h123 := h12.union_of_isClosed (isPiecewiseAffineOn_Icc_of_eqOn e3)
    isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 : ℝ) / 4 ≤ 1)] at h123

theorem isPiecewiseAffineOn_lowerSpliceArc :
    IsPiecewiseAffineOn lowerSpliceArc (Icc (0 : ℝ) 1) := by
  have e1 : EqOn lowerSpliceArc (AffineMap.lineMap ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (-4 : ℝ)))
      (Icc (0 : ℝ) (1 / 4)) := by
    intro t ht
    rw [lowerSpliceArc_of_le ht.2, AffineMap.lineMap_apply_module]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  have e2 : EqOn lowerSpliceArc (AffineMap.lineMap ((2 : ℝ), (-1 : ℝ)) ((-2 : ℝ), (-1 : ℝ)))
      (Icc (1 / 4 : ℝ) (3 / 4)) := by
    intro t ht
    rw [lowerSpliceArc_of_mem ht.1 ht.2, AffineMap.lineMap_apply_module]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  have e3 : EqOn lowerSpliceArc (AffineMap.lineMap ((-1 : ℝ), (-4 : ℝ)) ((-1 : ℝ), (0 : ℝ)))
      (Icc (3 / 4 : ℝ) 1) := by
    intro t ht
    rw [lowerSpliceArc_of_ge ht.1, AffineMap.lineMap_apply_module]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  have h12 := (isPiecewiseAffineOn_Icc_of_eqOn e1).union_of_isClosed
    (isPiecewiseAffineOn_Icc_of_eqOn e2) isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 : ℝ) / 4 ≤ 3 / 4)] at h12
  have h123 := h12.union_of_isClosed (isPiecewiseAffineOn_Icc_of_eqOn e3)
    isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 : ℝ) / 4 ≤ 1)] at h123

theorem bijOn_upperSpliceArc : BijOn upperSpliceArc (Icc (0 : ℝ) 1) upperSpliceBoundary := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rcases upperSpliceArc_cases t with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩
    · rw [e]
      exact mk_mem_upperSpliceBoundary (by norm_num) le_rfl (by linarith [ht.1]) (by linarith)
        (Or.inr (Or.inl rfl))
    · rw [e]
      exact mk_mem_upperSpliceBoundary (by linarith) (by linarith) (by norm_num) le_rfl
        (Or.inr (Or.inr rfl))
    · rw [e]
      exact mk_mem_upperSpliceBoundary le_rfl (by norm_num) (by linarith [ht.2]) (by linarith)
        (Or.inl rfl)
  · intro t _ s _ hts
    rcases upperSpliceArc_cases t with ⟨-, et⟩ | ⟨-, -, et⟩ | ⟨-, et⟩ <;>
      rcases upperSpliceArc_cases s with ⟨-, es⟩ | ⟨-, -, es⟩ | ⟨-, es⟩ <;>
      rw [et, es, Prod.mk.injEq] at hts <;> obtain ⟨u1, u2⟩ := hts <;> linarith
  · rintro p ⟨hb, h0⟩
    obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := mem_spliceSquare.mp hb.1
    rcases hb.2 with h | h | h | h
    · refine ⟨1 - p.2 / 4, ⟨by linarith, by linarith⟩, ?_⟩
      rw [upperSpliceArc_of_ge (by linarith), Prod.ext_iff]
      refine ⟨h.symm, ?_⟩
      change 4 - 4 * (1 - p.2 / 4) = p.2
      ring
    · refine ⟨p.2 / 4, ⟨by linarith, by linarith⟩, ?_⟩
      rw [upperSpliceArc_of_le (by linarith), Prod.ext_iff]
      refine ⟨h.symm, ?_⟩
      change 4 * (p.2 / 4) = p.2
      ring
    · exact absurd (h ▸ h0) (by norm_num)
    · refine ⟨(2 - p.1) / 4, ⟨by linarith, by linarith⟩, ?_⟩
      rw [upperSpliceArc_of_mem (by linarith) (by linarith), Prod.ext_iff]
      refine ⟨?_, h.symm⟩
      change 2 - 4 * ((2 - p.1) / 4) = p.1
      ring

theorem bijOn_lowerSpliceArc : BijOn lowerSpliceArc (Icc (0 : ℝ) 1) lowerSpliceBoundary := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rcases lowerSpliceArc_cases t with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩
    · rw [e]
      exact mk_mem_lowerSpliceBoundary (by norm_num) le_rfl (by linarith) (by linarith [ht.1])
        (Or.inr (Or.inl rfl))
    · rw [e]
      exact mk_mem_lowerSpliceBoundary (by linarith) (by linarith) le_rfl (by norm_num)
        (Or.inr (Or.inr rfl))
    · rw [e]
      exact mk_mem_lowerSpliceBoundary le_rfl (by norm_num) (by linarith) (by linarith [ht.2])
        (Or.inl rfl)
  · intro t _ s _ hts
    rcases lowerSpliceArc_cases t with ⟨-, et⟩ | ⟨-, -, et⟩ | ⟨-, et⟩ <;>
      rcases lowerSpliceArc_cases s with ⟨-, es⟩ | ⟨-, -, es⟩ | ⟨-, es⟩ <;>
      rw [et, es, Prod.mk.injEq] at hts <;> obtain ⟨u1, u2⟩ := hts <;> linarith
  · rintro p ⟨hb, h0⟩
    obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := mem_spliceSquare.mp hb.1
    rcases hb.2 with h | h | h | h
    · refine ⟨1 + p.2 / 4, ⟨by linarith, by linarith⟩, ?_⟩
      rw [lowerSpliceArc_of_ge (by linarith), Prod.ext_iff]
      refine ⟨h.symm, ?_⟩
      change -(4 - 4 * (1 + p.2 / 4)) = p.2
      ring
    · refine ⟨-(p.2 / 4), ⟨by linarith, by linarith⟩, ?_⟩
      rw [lowerSpliceArc_of_le (by linarith), Prod.ext_iff]
      refine ⟨h.symm, ?_⟩
      change -(4 * -(p.2 / 4)) = p.2
      ring
    · refine ⟨(2 - p.1) / 4, ⟨by linarith, by linarith⟩, ?_⟩
      rw [lowerSpliceArc_of_mem (by linarith) (by linarith), Prod.ext_iff]
      refine ⟨?_, h.symm⟩
      change 2 - 4 * ((2 - p.1) / 4) = p.1
      ring
    · exact absurd (h ▸ h0) (by norm_num)

theorem isPLHomeomorphOn_upperSpliceArc :
    IsPLHomeomorphOn upperSpliceArc (Icc (0 : ℝ) 1) upperSpliceBoundary :=
  isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    isPiecewiseAffineOn_upperSpliceArc bijOn_upperSpliceArc

theorem isPLHomeomorphOn_lowerSpliceArc :
    IsPLHomeomorphOn lowerSpliceArc (Icc (0 : ℝ) 1) lowerSpliceBoundary :=
  isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    isPiecewiseAffineOn_lowerSpliceArc bijOn_lowerSpliceArc

theorem mapsTo_swap_spliceSquareBoundary :
    MapsTo Prod.swap spliceSquareBoundary spliceSquareBoundary := by
  intro p hp
  refine ⟨swap_mem_spliceSquare hp.1, ?_⟩
  rcases hp.2 with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem not_isPLCirclePositive_spliceSquareBoundary_swap :
    ¬ IsPLCirclePositive spliceSquareBoundary Prod.swap := by
  obtain ⟨g, hgc, hgb, hA, h0, hhalf⟩ := exists_loopCircle_param_of_arc_decomposition
    isPLHomeomorphOn_upperSpliceArc isPLHomeomorphOn_lowerSpliceArc
    (lowerSpliceArc_zero.trans upperSpliceArc_zero.symm)
    (lowerSpliceArc_one.trans upperSpliceArc_one.symm)
    upperSpliceBoundary_union_lowerSpliceBoundary
    (by rw [upperSpliceArc_zero, upperSpliceArc_one]
        exact upperSpliceBoundary_inter_lowerSpliceBoundary)
  rw [upperSpliceArc_zero] at h0
  rw [upperSpliceArc_one] at hhalf
  have hup : ((0 : ℝ), (1 : ℝ)) ∈ upperSpliceBoundary :=
    ⟨⟨mem_spliceSquare.mpr (by norm_num), Or.inr (Or.inr (Or.inr rfl))⟩, by norm_num⟩
  have hdown : ((0 : ℝ), (-1 : ℝ)) ∈ spliceSquareBoundary :=
    ⟨mem_spliceSquare.mpr (by norm_num), Or.inr (Or.inr (Or.inl rfl))⟩
  obtain ⟨θ, ⟨b, hb, rfl⟩, hgb1⟩ := hA.symm.subset hup
  obtain ⟨η, -, hgd⟩ := hgb.surjOn hdown
  obtain ⟨d, hd, rfl⟩ := exists_lift_mem_Ico η
  have hbne0 : b ≠ 0 := by
    rintro rfl
    rw [h0, Prod.mk.injEq] at hgb1
    norm_num at hgb1
  have hbnehalf : b ≠ 1 / 2 := by
    rintro rfl
    rw [hhalf, Prod.mk.injEq] at hgb1
    norm_num at hgb1
  have hdhalf : 1 / 2 < d := by
    by_contra hcon
    have hmem : ((0 : ℝ), (-1 : ℝ)) ∈ upperSpliceBoundary := by
      rw [← hA]
      exact ⟨((d : ℝ) : loopCircle), ⟨d, ⟨hd.1, not_lt.mp hcon⟩, rfl⟩, hgd⟩
    exact absurd hmem.2 (by norm_num)
  have hconf : IsSheetExchange Prod.swap g 0 b (1 / 2) d := by
    refine ⟨lt_of_le_of_ne hb.1 (Ne.symm hbne0), lt_of_le_of_ne hb.2 hbnehalf, hdhalf,
      by linarith [hd.2], Or.inl ?_, Or.inl ?_, Or.inr ?_, Or.inr ?_, ?_, ?_⟩
    · rw [h0, hgb1]
      rfl
    · rw [h0, hgb1]
      rfl
    · rw [hhalf, hgd]
      rfl
    · rw [hhalf, hgd]
      rfl
    · rw [h0, hhalf]
      intro hcon
      rw [Prod.mk.injEq] at hcon
      norm_num at hcon
    · rw [hgb1, hgd]
      intro hcon
      rw [Prod.mk.injEq] at hcon
      norm_num at hcon
  exact not_isPLCirclePositive_of_closedBranchCase1 mapsTo_swap_spliceSquareBoundary hgc hgb
    hconf (by rw [Prod.swap_swap])

theorem isPLHomeomorphOn_swap_spliceSquare :
    IsPLHomeomorphOn Prod.swap spliceSquare spliceSquare :=
  isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_spliceSquare.isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      ((LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)).toAffineMap isHPolytope_spliceSquare)
    ⟨fun _ hp => swap_mem_spliceSquare hp, Prod.swap_injective.injOn,
      fun p hp => ⟨p.swap, swap_mem_spliceSquare hp, Prod.swap_swap p⟩⟩

theorem not_isCylindricalDiagram_swap_of_isOrientable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : (ℝ × ℝ) × ℝ → F}
    (D : Geometry.SimplicialComplex ℝ (ℝ × ℝ)) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : D.space = spliceSquare)
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hor : IsOrientable 3 M)
    (hf : IsCylindricalDiagram f D.space M.space)
    (hfu : ∀ x ∈ D.space, f (x, 0) = f (Prod.swap x, 1)) : False := by
  have hDball : IsPLBall 2 D.space := by
    rw [hD]
    exact isPLBall_spliceSquare
  have hswap : IsPLHomeomorphOn Prod.swap D.space D.space := by
    rw [hD]
    exact isPLHomeomorphOn_swap_spliceSquare
  have hpos := hf.boundary_isPLCirclePositive_of_bottom_eq_top D M hDball hM hor hswap hfu
  rw [← frontier_space_eq_boundaryComplex_space_of_finrank (d := _) (n := 1)
      (by simp [Module.finrank_prod]) D hDball.isCombinatorialManifoldWithBoundary, hD,
    ← spliceSquareBoundary_eq_frontier] at hpos
  exact not_isPLCirclePositive_spliceSquareBoundary_swap hpos

end PiecewiseLinear

end DifferentialGeometry.Topology
