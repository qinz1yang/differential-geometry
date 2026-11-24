module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Analysis.ODE.QuadraticBackwardBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped NNReal Topology

namespace DifferentialGeometry.Analysis.ODE

theorem exists_grid_point_mem_Icc {σ v β R : ℝ} (hβ : 0 < β) (hR : 0 < R) (hvσ : v ≤ σ) :
    ∃ j : ℕ, v ≤ σ - j * β / R ∧ σ - j * β / R - v ≤ β / R := by
  have h0 : 0 ≤ (σ - v) * R / β := div_nonneg (mul_nonneg (by linarith) hR.le) hβ.le
  refine ⟨⌊(σ - v) * R / β⌋₊, ?_, ?_⟩
  · have h := Nat.floor_le h0
    have h1 : (⌊(σ - v) * R / β⌋₊ : ℝ) * β ≤ (σ - v) * R := by
      rwa [le_div_iff₀ hβ] at h
    have h2 : (⌊(σ - v) * R / β⌋₊ : ℝ) * β / R ≤ σ - v := by
      rw [div_le_iff₀ hR]
      linarith
    linarith
  · have h := Nat.lt_floor_add_one ((σ - v) * R / β)
    have h1 : (σ - v) * R < (⌊(σ - v) * R / β⌋₊ + 1) * β := by
      rwa [div_lt_iff₀ hβ] at h
    have h2 : σ - v < (⌊(σ - v) * R / β⌋₊ + 1) * β / R := by
      rw [lt_div_iff₀ hR]
      linarith
    have h3 : ((⌊(σ - v) * R / β⌋₊ : ℝ) + 1) * β / R =
        (⌊(σ - v) * R / β⌋₊ : ℝ) * β / R + β / R := by ring
    linarith

theorem le_two_mul_of_grid_anchor_of_quadratic_deriv_bound
    {f f' : ℝ → ℝ} {a σ β R A Q C q : ℝ}
    (hβ : 0 < β) (hR : 0 < R) (hC : 0 ≤ C) (hA : 0 < A)
    (hQ : max A 1 ≤ Q) (hq : q ≤ A * R)
    (hcont : ContinuousOn f (Icc a σ))
    (hderiv : ∀ s ∈ Ioo a σ, q < f s → HasDerivWithinAt f (f' s) (Ici s) s)
    (hbound : ∀ s ∈ Ioo a σ, q < f s → |f' s| ≤ C * f s ^ 2)
    (hanchor : ∀ j : ℕ, a ≤ σ - j * β / R → f (σ - j * β / R) ≤ A * R)
    (hstep : 2 * C * Q * β ≤ 1) :
    ∀ t ∈ Icc a σ, f t ≤ 2 * (Q * R) := by
  intro t ht
  obtain ⟨j, hjt, hjw⟩ := exists_grid_point_mem_Icc (v := t) hβ hR ht.2
  let w : ℝ := σ - j * β / R
  have hwt : t ≤ w := hjt
  have hwσ : w ≤ σ := by
    have : 0 ≤ (j : ℝ) * β / R := by positivity
    dsimp only [w]
    linarith
  have haw : a ≤ w := ht.1.trans hwt
  have hcont' : ContinuousOn f (Icc t w) := hcont.mono (Icc_subset_Icc ht.1 hwσ)
  have hAQ : A ≤ Q := (le_max_left _ _).trans hQ
  have hQpos : 0 < Q := hA.trans_le hAQ
  have hQR : 0 < Q * R := mul_pos hQpos hR
  have hAQR : A * R ≤ Q * R := mul_le_mul_of_nonneg_right hAQ hR.le
  have hqQR : q ≤ Q * R := hq.trans hAQR
  have hwA : f w ≤ Q * R := (hanchor j haw).trans hAQR
  have htime : (⟨C, hC⟩ : ℝ≥0) * (w - t) ≤ (Q * R)⁻¹ - (2 * (Q * R))⁻¹ := by
    have hCβ : C * (w - t) ≤ C * (β / R) := mul_le_mul_of_nonneg_left hjw hC
    have hkey : C * (β / R) ≤ (Q * R)⁻¹ - (2 * (Q * R))⁻¹ := by
      field_simp [ne_of_gt hQR, ne_of_gt (by positivity : 0 < 2 * (Q * R))]
      nlinarith [hstep, hR, hQpos]
    exact hCβ.trans hkey
  have hB : 0 < 2 * (Q * R) := by positivity
  exact le_of_quadratic_derivWithin_bound (f := f) (f' := f') (a := t) (b := w)
    (q := q) (A := Q * R) (B := 2 * (Q * R)) (t := t)
    (C := ⟨C, hC⟩) hQR hB hqQR hcont'
    (fun s hs hqs => hderiv s ⟨lt_of_le_of_lt ht.1 hs.1, lt_of_lt_of_le hs.2 hwσ⟩ hqs)
    (fun s hs hqs => hbound s ⟨lt_of_le_of_lt ht.1 hs.1, lt_of_lt_of_le hs.2 hwσ⟩ hqs)
    hwA ⟨le_rfl, hwt⟩ htime

end DifferentialGeometry.Analysis.ODE
