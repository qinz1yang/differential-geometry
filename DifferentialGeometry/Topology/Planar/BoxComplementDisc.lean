module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Topology.Homotopy.Contractible
public import DifferentialGeometry.Topology.Homotopy.ContractibleSlices

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set
open Complex (I)
open scoped Topology

namespace DifferentialGeometry.Topology

namespace Planar

def planarBox (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ := {z | x₁ < z.re ∧ z.re < x₂ ∧ y₁ < z.im ∧ z.im < y₂}

def holeOut (a b : ℝ) : Set ℂ := {z | 1 / 4 ≤ (z.re - a) ^ 2 + (z.im - b) ^ 2}

end Planar

open Planar

private def holeHeight (a b x : ℝ) : ℝ := b + Real.sqrt (1 / 4 - (x - a) ^ 2)

private theorem continuous_holeHeight (a b : ℝ) : Continuous (holeHeight a b) := by
  unfold holeHeight
  fun_prop

private theorem le_holeHeight (a b x : ℝ) : b ≤ holeHeight a b x :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

private theorem holeHeight_le (a b x : ℝ) : holeHeight a b x ≤ b + 1 / 2 := by
  unfold holeHeight
  have h : Real.sqrt (1 / 4 - (x - a) ^ 2) ≤ Real.sqrt (1 / 4) :=
    Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (x - a)])
  have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith only [h, h2]

private theorem holeOut_iff_holeHeight_le {a b x y : ℝ} (hy : b ≤ y) :
    1 / 4 ≤ (x - a) ^ 2 + (y - b) ^ 2 ↔ holeHeight a b x ≤ y := by
  unfold holeHeight
  constructor
  · intro h
    have h1 : Real.sqrt (1 / 4 - (x - a) ^ 2) ≤ Real.sqrt ((y - b) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith only [h])
    rw [Real.sqrt_sq (by linarith only [hy])] at h1
    linarith only [h1]
  · intro h
    have h1 : Real.sqrt (1 / 4 - (x - a) ^ 2) ≤ y - b := by linarith only [h]
    by_cases h2 : 0 ≤ 1 / 4 - (x - a) ^ 2
    · have h3 := Real.sq_sqrt h2
      have h4 : Real.sqrt (1 / 4 - (x - a) ^ 2) ^ 2 ≤ (y - b) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      linarith only [h3, h4]
    · nlinarith only [h2, sq_nonneg (y - b)]

private theorem holeHeight_lt_iff {a b x y : ℝ} (hy : b < y) :
    holeHeight a b x < y ↔ 1 / 4 - (y - b) ^ 2 < (x - a) ^ 2 := by
  unfold holeHeight
  rw [← lt_sub_iff_add_lt', Real.sqrt_lt' (by linarith only [hy])]
  constructor <;> intro h <;> linarith only [h]

private theorem sq_between {u u₀ A t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : A < u ^ 2)
    (hu₀ : A < u₀ ^ 2) (hd : (u - u₀) ^ 2 < 4 * A) : A < ((1 - t) * u + t * u₀) ^ 2 := by
  obtain ⟨ht0, ht1⟩ := ht
  have hA : 0 < A := by nlinarith only [hd, sq_nonneg (u - u₀)]
  rcases le_total 0 u with hu0 | hu0 <;> rcases le_total 0 u₀ with hv0 | hv0
  · have hm : min u u₀ ≤ (1 - t) * u + t * u₀ := by
      rcases le_total u u₀ with h | h
      · rw [min_eq_left h]; nlinarith only [ht0, ht1, h]
      · rw [min_eq_right h]; nlinarith only [ht0, ht1, h]
    have hm0 : 0 ≤ min u u₀ := le_min hu0 hv0
    have hmA : A < min u u₀ ^ 2 := by
      rcases le_total u u₀ with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    nlinarith only [hm, hm0, hmA]
  · exfalso
    have h1 : A < u * (-u₀) := by
      have h2 : A ^ 2 < (u * (-u₀)) ^ 2 := by nlinarith
      nlinarith [mul_nonneg hu0 (neg_nonneg.mpr hv0)]
    nlinarith
  · exfalso
    have h1 : A < (-u) * u₀ := by
      have h2 : A ^ 2 < ((-u) * u₀) ^ 2 := by nlinarith
      nlinarith [mul_nonneg (neg_nonneg.mpr hu0) hv0]
    nlinarith
  · have hm : (1 - t) * u + t * u₀ ≤ max u u₀ := by
      rcases le_total u u₀ with h | h
      · rw [max_eq_right h]; nlinarith only [ht0, ht1, h]
      · rw [max_eq_left h]; nlinarith only [ht0, ht1, h]
    have hm0 : max u u₀ ≤ 0 := max_le hu0 hv0
    have hmA : A < max u u₀ ^ 2 := by
      rcases le_total u u₀ with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    nlinarith only [hm, hm0, hmA]

private theorem lt_convex_comb {c u v t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : c < u)
    (hv : c < v) : c < (1 - t) * u + t * v := by
  have h : c = (1 - t) * c + t * c := by ring
  rcases eq_or_lt_of_le ht0 with h0 | h0
  · subst h0; simpa using hu
  · nlinarith

private theorem convex_comb_lt {c u v t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : u < c)
    (hv : v < c) : (1 - t) * u + t * v < c := by
  have h := lt_convex_comb (c := -c) (u := -u) (v := -v) ht0 ht1 (by linarith) (by linarith)
  linarith

theorem contractibleSpace_planarBox_inter_holeOut {a b x₁ x₂ y₁ y₂ : ℝ} (hy₁ : b ≤ y₁)
    (hw : b + 1 / 2 < y₂ ∨ (x₂ - x₁) ^ 2 < 4 * (1 / 4 - (y₂ - b) ^ 2))
    (hne : (planarBox x₁ x₂ y₁ y₂ ∩ holeOut a b).Nonempty) :
    ContractibleSpace ↥(planarBox x₁ x₂ y₁ y₂ ∩ holeOut a b) := by
  obtain ⟨z₀, hz₀⟩ := hne
  let s : ℝ → ℝ := fun x => (max y₁ (holeHeight a b x) + y₂) / 2
  have hs : Continuous s := by
    have := continuous_holeHeight a b
    fun_prop
  have hmem : ∀ z ∈ planarBox x₁ x₂ y₁ y₂ ∩ holeOut a b,
      holeHeight a b z.re ≤ z.im ∧ y₁ < y₂ := by
    rintro z ⟨⟨-, -, h1, h2⟩, h3⟩
    exact ⟨(holeOut_iff_holeHeight_le (by linarith only [hy₁, h1])).mp h3,
      by linarith only [h1, h2]⟩
  have hgood : ∀ x, holeHeight a b x < y₂ → y₁ < y₂ → ∀ y, max y₁ (holeHeight a b x) ≤ y →
      y < y₂ → y₁ < y → (x : ℂ) + (y : ℂ) * I ∈ holeOut a b := by
    intro x hx hy y hy1 hy2 hy3
    change 1 / 4 ≤ (((x : ℂ) + (y : ℂ) * I).re - a) ^ 2 + (((x : ℂ) + (y : ℂ) * I).im - b) ^ 2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    exact (holeOut_iff_holeHeight_le (le_trans (le_holeHeight a b x)
      (le_trans (le_max_right _ _) hy1))).mpr (le_trans (le_max_right _ _) hy1)
  refine contractibleSpace_of_verticalSlices ⟨z₀, hz₀⟩ hs z₀.re (fun z hz t ht => ?_)
    (fun z hz t ht => ?_)
  · obtain ⟨hg, hyy⟩ := hmem z hz
    obtain ⟨⟨hx1, hx2, hz1, hz2⟩, -⟩ := hz
    obtain ⟨ht0, ht1⟩ := ht
    have hmax : max y₁ (holeHeight a b z.re) < y₂ := max_lt hyy (lt_of_le_of_lt hg hz2)
    have hmz : max y₁ (holeHeight a b z.re) ≤ z.im := max_le hz1.le hg
    have hsm : max y₁ (holeHeight a b z.re) ≤ s z.re := by
      change _ ≤ (_ + _) / 2
      linarith only [hmax]
    have hsy : s z.re < y₂ := by
      change (_ + _) / 2 < _
      linarith only [hmax]
    have hlow : max y₁ (holeHeight a b z.re) ≤ (1 - t) * z.im + t * s z.re := by
      nlinarith only [hmz, hsm, ht0, ht1]
    have hup : (1 - t) * z.im + t * s z.re < y₂ := convex_comb_lt ht0 ht1 hz2 hsy
    have hy1' : y₁ < (1 - t) * z.im + t * s z.re := by
      have : y₁ < s z.re := by
        change _ < (_ + _) / 2
        linarith only [le_max_left y₁ (holeHeight a b z.re), hyy]
      exact lt_convex_comb ht0 ht1 hz1 this
    refine ⟨⟨by simpa using hx1, by simpa using hx2, by simpa using hy1', by simpa using hup⟩,
      ?_⟩
    have h := hgood z.re (lt_of_le_of_lt hg hz2) hyy _ hlow hup hy1'
    exact h
  · obtain ⟨hg, hyy⟩ := hmem z hz
    obtain ⟨hg₀, -⟩ := hmem z₀ hz₀
    obtain ⟨⟨hx1, hx2, hz1, hz2⟩, -⟩ := hz
    obtain ⟨⟨hx01, hx02, hz01, hz02⟩, -⟩ := hz₀
    obtain ⟨ht0, ht1⟩ := ht
    set x := (1 - t) * z.re + t * z₀.re with hxdef
    have hx1' : x₁ < x := lt_convex_comb ht0 ht1 hx1 hx01
    have hx2' : x < x₂ := convex_comb_lt ht0 ht1 hx2 hx02
    have hgx : holeHeight a b x < y₂ := by
      rcases hw with hw | hw
      · exact lt_of_le_of_lt (holeHeight_le a b x) hw
      · have hb : b < y₂ := by linarith only [hy₁, hyy]
        rw [holeHeight_lt_iff hb]
        have hu := (holeHeight_lt_iff hb).mp (lt_of_le_of_lt hg hz2)
        have hu₀ := (holeHeight_lt_iff hb).mp (lt_of_le_of_lt hg₀ hz02)
        have hd : (z.re - a - (z₀.re - a)) ^ 2 < 4 * (1 / 4 - (y₂ - b) ^ 2) := by
          have h1 : (z.re - z₀.re) ^ 2 < (x₂ - x₁) ^ 2 := by
            have h2 : |z.re - z₀.re| < x₂ - x₁ :=
              abs_lt.mpr ⟨by linarith only [hx1, hx02], by linarith only [hx2, hx01]⟩
            have h3 : 0 ≤ |z.re - z₀.re| := abs_nonneg _
            calc (z.re - z₀.re) ^ 2 = |z.re - z₀.re| ^ 2 := (sq_abs _).symm
              _ < (x₂ - x₁) ^ 2 := pow_lt_pow_left₀ h2 h3 two_ne_zero
          have h4 : z.re - a - (z₀.re - a) = z.re - z₀.re := by ring
          rw [h4]
          linarith only [h1, hw]
        have h := sq_between ⟨ht0, ht1⟩ hu hu₀ hd
        have h5 : (1 - t) * (z.re - a) + t * (z₀.re - a) = x - a := by rw [hxdef]; ring
        rwa [h5] at h
    have hmax : max y₁ (holeHeight a b x) < y₂ := max_lt hyy hgx
    have hsm : max y₁ (holeHeight a b x) ≤ s x := by
      change _ ≤ (_ + _) / 2
      linarith only [hmax]
    have hsy : s x < y₂ := by
      change (_ + _) / 2 < _
      linarith only [hmax]
    have hs1 : y₁ < s x := by
      change _ < (_ + _) / 2
      linarith only [le_max_left y₁ (holeHeight a b x), hmax]
    have hre : (spinePoint s x).re = x := by simp [spinePoint]
    have him : (spinePoint s x).im = s x := by simp [spinePoint]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hgood x hgx hyy (s x) hsm hsy hs1⟩
    · rw [hre]
      exact hx1'
    · rw [hre]
      exact hx2'
    · rw [him]
      exact hs1
    · rw [him]
      exact hsy

private theorem nonempty_of_mem_iff (φ : ℂ ≃ₜ ℂ) {S S' : Set ℂ} (h : ∀ z, z ∈ S ↔ φ z ∈ S')
    (hne : S.Nonempty) : S'.Nonempty := by
  obtain ⟨z, hz⟩ := hne
  exact ⟨φ z, (h z).mp hz⟩

private def reflectAt (c : ℝ) : ℂ ≃ₜ ℂ :=
  Complex.conjCLE.toHomeomorph.trans (Homeomorph.subLeft ((2 * c : ℝ) : ℂ))

private theorem reflectAt_re (c : ℝ) (z : ℂ) : (reflectAt c z).re = 2 * c - z.re := by
  simp [reflectAt]

private theorem reflectAt_im (c : ℝ) (z : ℂ) : (reflectAt c z).im = z.im := by
  simp [reflectAt]

theorem contractibleSpace_planarBox_inter_holeOut_below {c x₁ x₂ y₁ y₂ : ℝ} (hy₂ : y₂ ≤ 0)
    (hw : y₁ < -(1 / 2) ∨ (x₂ - x₁) ^ 2 < 4 * (1 / 4 - y₁ ^ 2))
    (hne : (planarBox x₁ x₂ y₁ y₂ ∩ holeOut c 0).Nonempty) :
    ContractibleSpace ↥(planarBox x₁ x₂ y₁ y₂ ∩ holeOut c 0) := by
  have h : ∀ z, z ∈ planarBox x₁ x₂ y₁ y₂ ∩ holeOut c 0 ↔
      Complex.conjCLE.toHomeomorph z ∈ planarBox x₁ x₂ (-y₂) (-y₁) ∩ holeOut c 0 := by
    intro z
    change z ∈ planarBox x₁ x₂ y₁ y₂ ∩ holeOut c 0 ↔
      starRingEnd ℂ z ∈ planarBox x₁ x₂ (-y₂) (-y₁) ∩ holeOut c 0
    simp only [planarBox, holeOut, mem_inter_iff, mem_ofPred_eq, Complex.conj_re, Complex.conj_im]
    constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩ <;>
      refine ⟨⟨h1, h2, by linarith only [h4], by linarith only [h3]⟩, by nlinarith only [h5]⟩
  have : ContractibleSpace ↥(planarBox x₁ x₂ (-y₂) (-y₁) ∩ holeOut c 0) :=
    contractibleSpace_planarBox_inter_holeOut (by linarith only [hy₂])
      (by rcases hw with hw | hw
          · exact Or.inl (by linarith only [hw])
          · exact Or.inr (by nlinarith only [hw]))
      (nonempty_of_mem_iff _ h hne)
  exact contractibleSpace_of_mem_iff _ h

theorem contractibleSpace_planarBox_inter_holeOut_right {c x₁ x₂ y₁ y₂ : ℝ} (hx₁ : c ≤ x₁)
    (hw : c + 1 / 2 < x₂ ∨ (y₂ - y₁) ^ 2 < 4 * (1 / 4 - (x₂ - c) ^ 2))
    (hne : (planarBox x₁ x₂ y₁ y₂ ∩ holeOut c 0).Nonempty) :
    ContractibleSpace ↥(planarBox x₁ x₂ y₁ y₂ ∩ holeOut c 0) := by
  have h : ∀ z, z ∈ planarBox x₁ x₂ y₁ y₂ ∩ holeOut c 0 ↔
      swapReImHomeomorph z ∈ planarBox y₁ y₂ x₁ x₂ ∩ holeOut 0 c := by
    intro z
    change _ ↔ swapReIm z ∈ _
    simp only [planarBox, holeOut, mem_inter_iff, mem_ofPred_eq, swapReIm_re, swapReIm_im]
    constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩ <;>
      refine ⟨⟨by assumption, by assumption, by assumption, by assumption⟩,
        by nlinarith only [h5]⟩
  have : ContractibleSpace ↥(planarBox y₁ y₂ x₁ x₂ ∩ holeOut 0 c) :=
    contractibleSpace_planarBox_inter_holeOut hx₁ hw (nonempty_of_mem_iff _ h hne)
  exact contractibleSpace_of_mem_iff _ h

theorem contractibleSpace_planarBox_inter_holeOut_left {c x₁ x₂ y₁ y₂ : ℝ} (hx₂ : x₂ ≤ c)
    (hw : x₁ < c - 1 / 2 ∨ (y₂ - y₁) ^ 2 < 4 * (1 / 4 - (x₁ - c) ^ 2))
    (hne : (planarBox x₁ x₂ y₁ y₂ ∩ holeOut c 0).Nonempty) :
    ContractibleSpace ↥(planarBox x₁ x₂ y₁ y₂ ∩ holeOut c 0) := by
  have h : ∀ z, z ∈ planarBox x₁ x₂ y₁ y₂ ∩ holeOut c 0 ↔
      reflectAt c z ∈ planarBox (2 * c - x₂) (2 * c - x₁) y₁ y₂ ∩ holeOut c 0 := by
    intro z
    simp only [planarBox, holeOut, mem_inter_iff, mem_ofPred_eq, reflectAt_re, reflectAt_im]
    constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩ <;>
      refine ⟨⟨by linarith only [h2], by linarith only [h1], h3, h4⟩, by nlinarith only [h5]⟩
  have : ContractibleSpace ↥(planarBox (2 * c - x₂) (2 * c - x₁) y₁ y₂ ∩ holeOut c 0) :=
    contractibleSpace_planarBox_inter_holeOut_right (by linarith only [hx₂])
      (by rcases hw with hw | hw
          · exact Or.inl (by linarith)
          · exact Or.inr (by nlinarith))
      (nonempty_of_mem_iff _ h hne)
  exact contractibleSpace_of_mem_iff _ h

theorem mem_holeOut_iff (c : ℝ) (z : ℂ) : z ∈ holeOut c 0 ↔ 1 / 2 ≤ ‖z - c‖ := by
  have h : ‖z - c‖ ^ 2 = (z.re - c) ^ 2 + (z.im - 0) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  change 1 / 4 ≤ (z.re - c) ^ 2 + (z.im - 0) ^ 2 ↔ _
  rw [← h]
  have h0 := norm_nonneg (z - c)
  constructor
  · intro h1
    nlinarith only [h1, h0]
  · intro h1
    nlinarith only [h1, h0]

theorem convex_planarBox (x₁ x₂ y₁ y₂ : ℝ) : Convex ℝ (planarBox x₁ x₂ y₁ y₂) := by
  have h1 : Convex ℝ {z : ℂ | x₁ < Complex.reCLM z} :=
    convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear x₁
  have h2 : Convex ℝ {z : ℂ | Complex.reCLM z < x₂} :=
    convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear x₂
  have h3 : Convex ℝ {z : ℂ | y₁ < Complex.imCLM z} :=
    convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear y₁
  have h4 : Convex ℝ {z : ℂ | Complex.imCLM z < y₂} :=
    convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear y₂
  exact h1.inter (h2.inter (h3.inter h4))

theorem isOpen_planarBox (x₁ x₂ y₁ y₂ : ℝ) : IsOpen (planarBox x₁ x₂ y₁ y₂) := by
  unfold planarBox
  refine (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

theorem ofReal_add_mem_holeOut_iff (x y γ b : ℝ) :
    (x : ℂ) + (y : ℂ) * I ∈ holeOut γ b ↔ 1 / 4 ≤ (x - γ) ^ 2 + (y - b) ^ 2 := by
  change 1 / 4 ≤ (((x : ℂ) + (y : ℂ) * I).re - γ) ^ 2 + (((x : ℂ) + (y : ℂ) * I).im - b) ^ 2 ↔ _
  simp

end DifferentialGeometry.Topology
