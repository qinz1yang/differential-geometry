module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Geometry.Hyperbolic

def hDelta (α β γ : ℝ) : ℝ :=
  Real.cos α ^ 2 + Real.cos β ^ 2 + Real.cos γ ^ 2 + 2 * Real.cos α * Real.cos β * Real.cos γ - 1

def hTan (α β γ : ℝ) : ℝ := Real.sqrt (hDelta α β γ) / (Real.cos γ + Real.cos (α - β))

theorem hDelta_swap_left (α β γ : ℝ) : hDelta β α γ = hDelta α β γ := by
  unfold hDelta
  ring

theorem hTan_swap_left (α β γ : ℝ) : hTan β α γ = hTan α β γ := by
  rw [hTan, hTan, hDelta_swap_left, ← Real.cos_neg (β - α), neg_sub]

theorem hDelta_swap_right (α β γ : ℝ) : hDelta α γ β = hDelta α β γ := by
  unfold hDelta
  ring

theorem hDelta_eq (α β γ : ℝ) : hDelta α β γ =
    (Real.cos γ + Real.cos (α + β)) * (Real.cos γ + Real.cos (α - β)) := by
  rw [hDelta, Real.cos_add, Real.cos_sub]
  have ha := Real.sin_sq_add_cos_sq α
  have hb := Real.sin_sq_add_cos_sq β
  linear_combination (Real.sin β ^ 2) * ha + (1 - Real.cos α ^ 2) * hb

variable {α β γ : ℝ}

theorem cos_sub_pos (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 2) :
    0 < Real.cos (α - β) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith

theorem hTan_den_pos (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 2)
    (hγ : 0 < γ) (hγ' : γ ≤ Real.pi / 2) : 0 < Real.cos γ + Real.cos (α - β) := by
  have := cos_sub_pos hα hα' hβ hβ'
  have hc : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hγ'⟩
  linarith

theorem cos_add_cos_add_pos (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hs : α + β + γ < Real.pi) : 0 < Real.cos γ + Real.cos (α + β) := by
  have h1 : Real.cos (Real.pi - (α + β)) < Real.cos γ := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi hγ.le (by linarith) (by linarith)
  rw [Real.cos_pi_sub] at h1
  linarith

theorem hDelta_pos (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 2)
    (hγ : 0 < γ) (hγ' : γ ≤ Real.pi / 2) (hs : α + β + γ < Real.pi) : 0 < hDelta α β γ := by
  rw [hDelta_eq]
  exact mul_pos (cos_add_cos_add_pos hα hβ hγ hs) (hTan_den_pos hα hα' hβ hβ' hγ hγ')

theorem exp_neg_ofReal_mul_I_eq (x : ℝ) :
    exp (-((x : ℂ) * I)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * I := by
  rw [show -((x : ℂ) * I) = ((-x : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem placement_re (α β γ : ℝ) :
    (Real.cos β + Real.cos (α - γ)) * (Real.cos γ + Real.cos (α - β)) * Real.cos γ -
        (Real.cos α + Real.cos (β - γ)) * (Real.cos γ + Real.cos (α - β)) +
        (Real.cos β + Real.cos (α - γ)) * (Real.cos α + Real.cos (β - γ)) * Real.cos α -
        hDelta α β γ * (Real.cos γ * Real.cos α + Real.sin γ * Real.sin α) = 0 := by
  rw [Real.cos_sub, Real.cos_sub, Real.cos_sub, hDelta]
  have ha := Real.sin_sq_add_cos_sq α
  have hb := Real.sin_sq_add_cos_sq β
  have hg := Real.sin_sq_add_cos_sq γ
  linear_combination (Real.cos γ * Real.sin β * Real.sin γ) * ha +
    (-(Real.sin α * Real.sin γ)) * hb + (Real.cos α * Real.sin α * Real.sin β) * hg

theorem placement_im (α β γ : ℝ) :
    (Real.cos β + Real.cos (α - γ)) * (Real.cos γ + Real.cos (α - β)) * Real.sin γ -
        (Real.cos β + Real.cos (α - γ)) * (Real.cos α + Real.cos (β - γ)) * Real.sin α -
        hDelta α β γ * (Real.sin γ * Real.cos α - Real.cos γ * Real.sin α) = 0 := by
  rw [Real.cos_sub, Real.cos_sub, Real.cos_sub, hDelta]
  have ha := Real.sin_sq_add_cos_sq α
  have hb := Real.sin_sq_add_cos_sq β
  have hg := Real.sin_sq_add_cos_sq γ
  linear_combination (-(Real.sin γ * (Real.cos α + Real.cos β * Real.cos γ))) * ha +
    (Real.sin α * (Real.cos α * Real.cos β + Real.cos γ)) * hg

theorem placement_alg {s Da Db Dc ca sa cg sg : ℝ} (hDa : Da ≠ 0) (hDb : Db ≠ 0) (hDc : Dc ≠ 0)
    (hre : Da * Dc * cg - Db * Dc + Da * Db * ca - s * s * (cg * ca + sg * sa) = 0)
    (him : Da * Dc * sg - Da * Db * sa - s * s * (sg * ca - cg * sa) = 0) :
    ((s / Db : ℝ) : ℂ) * ((cg : ℂ) + (sg : ℂ) * I) - ((s / Da : ℝ) : ℂ) =
      -(((s / Dc : ℝ) : ℂ) * ((ca : ℂ) - (sa : ℂ) * I)) *
        (1 - ((s / Da : ℝ) : ℂ) * (((s / Db : ℝ) : ℂ) * ((cg : ℂ) + (sg : ℂ) * I))) := by
  rw [← sub_eq_zero]
  have e : ((s / Db : ℝ) : ℂ) * ((cg : ℂ) + (sg : ℂ) * I) - ((s / Da : ℝ) : ℂ) -
      -(((s / Dc : ℝ) : ℂ) * ((ca : ℂ) - (sa : ℂ) * I)) *
        (1 - ((s / Da : ℝ) : ℂ) * (((s / Db : ℝ) : ℂ) * ((cg : ℂ) + (sg : ℂ) * I))) =
      ((s / (Da * Db * Dc) : ℝ) : ℂ) *
        (((Da * Dc * cg - Db * Dc + Da * Db * ca - s * s * (cg * ca + sg * sa) : ℝ) : ℂ) +
          ((Da * Dc * sg - Da * Db * sa - s * s * (sg * ca - cg * sa) : ℝ) : ℂ) * I) := by
    have hDa' : (Da : ℂ) ≠ 0 := by exact_mod_cast hDa
    have hDb' : (Db : ℂ) ≠ 0 := by exact_mod_cast hDb
    have hDc' : (Dc : ℂ) ≠ 0 := by exact_mod_cast hDc
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [e, hre, him]
  simp

theorem hTan_placement (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β)
    (hβ' : β ≤ Real.pi / 2) (hγ : 0 < γ) (hγ' : γ ≤ Real.pi / 2) (hs : α + β + γ < Real.pi) :
    (hTan β γ α : ℂ) * exp ((γ : ℂ) * I) - (hTan α γ β : ℂ) =
      -((hTan α β γ : ℂ) * exp (-((α : ℂ) * I))) *
        (1 - (hTan α γ β : ℂ) * ((hTan β γ α : ℂ) * exp ((γ : ℂ) * I))) := by
  have hDa := hTan_den_pos hα hα' hγ hγ' hβ hβ'
  have hDb := hTan_den_pos hβ hβ' hγ hγ' hα hα'
  have hDc := hTan_den_pos hα hα' hβ hβ' hγ hγ'
  have hΔ := hDelta_pos hα hα' hβ hβ' hγ hγ' hs
  have hss : Real.sqrt (hDelta α β γ) * Real.sqrt (hDelta α β γ) = hDelta α β γ :=
    Real.mul_self_sqrt hΔ.le
  have hA : hTan α γ β = Real.sqrt (hDelta α β γ) / (Real.cos β + Real.cos (α - γ)) := by
    rw [hTan, hDelta_swap_right]
  have hB : hTan β γ α = Real.sqrt (hDelta α β γ) / (Real.cos α + Real.cos (β - γ)) := by
    rw [hTan, show hDelta β γ α = hDelta α β γ by rw [hDelta_swap_right, hDelta_swap_left]]
  have hre := placement_re α β γ
  have him := placement_im α β γ
  rw [← hss] at hre him
  rw [hA, hB, hTan, exp_ofReal_mul_I, exp_neg_ofReal_mul_I_eq]
  exact placement_alg hDa.ne' hDb.ne' hDc.ne' hre him

theorem hTan_sq (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 2)
    (hγ : 0 < γ) (hγ' : γ ≤ Real.pi / 2) (hs : α + β + γ < Real.pi) :
    hTan α β γ ^ 2 = (Real.cos γ + Real.cos (α + β)) / (Real.cos γ + Real.cos (α - β)) := by
  have hD := hTan_den_pos hα hα' hβ hβ' hγ hγ'
  rw [hTan, div_pow, Real.sq_sqrt (hDelta_pos hα hα' hβ hβ' hγ hγ' hs).le, hDelta_eq]
  field_simp

theorem hTan_pos (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 2)
    (hγ : 0 < γ) (hγ' : γ ≤ Real.pi / 2) (hs : α + β + γ < Real.pi) : 0 < hTan α β γ :=
  div_pos (Real.sqrt_pos.2 (hDelta_pos hα hα' hβ hβ' hγ hγ' hs))
    (hTan_den_pos hα hα' hβ hβ' hγ hγ')

theorem hTan_lt_one (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 2)
    (hγ : 0 < γ) (hγ' : γ ≤ Real.pi / 2) (hs : α + β + γ < Real.pi) : hTan α β γ < 1 := by
  have hD := hTan_den_pos hα hα' hβ hβ' hγ hγ'
  have hp := hTan_pos hα hα' hβ hβ' hγ hγ' hs
  have h2 := hTan_sq hα hα' hβ hβ' hγ hγ' hs
  have hsa := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hsb := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  have hlt : Real.cos (α + β) < Real.cos (α - β) := by
    rw [Real.cos_add, Real.cos_sub]
    nlinarith
  have : hTan α β γ ^ 2 < 1 := by
    rw [h2, div_lt_one hD]
    linarith
  nlinarith

end DifferentialGeometry.Geometry.Hyperbolic

end
