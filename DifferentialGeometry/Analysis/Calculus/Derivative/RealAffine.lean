module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.Deriv.Comp

public section

set_option autoImplicit false

section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_affine_of_deriv_sq_eq_one
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsq : ∀ r, (deriv ψ r) ^ 2 = 1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ r, ψ r = ε * r + ψ 0 := by
  have hcont : Continuous (deriv ψ) := hψ.continuous_deriv_one
  have hsign : ∀ a b, deriv ψ a = deriv ψ b := by
    intro a b
    rcases (sq_eq_one_iff.mp (hsq a)) with ha | ha <;>
      rcases (sq_eq_one_iff.mp (hsq b)) with hb | hb
    · exact ha.trans hb.symm
    · exfalso
      have hz := intermediate_value_univ b a hcont
        (show (0 : ℝ) ∈ Set.Icc (deriv ψ b) (deriv ψ a) by simp [ha, hb])
      rcases hz with ⟨x, hx⟩
      have h := hsq x
      simp [hx] at h
    · exfalso
      have hz := intermediate_value_univ a b hcont
        (show (0 : ℝ) ∈ Set.Icc (deriv ψ a) (deriv ψ b) by simp [ha, hb])
      rcases hz with ⟨x, hx⟩
      have h := hsq x
      simp [hx] at h
    · exact ha.trans hb.symm
  let ε := deriv ψ 0
  have hε : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp (hsq 0)
  have hderiv : ∀ r, deriv ψ r = deriv (fun r : ℝ => ε * r + ψ 0) r := by
    intro r
    rw [hsign r 0]
    simp [ε]
  refine ⟨ε, hε, ?_⟩
  have heq : ψ = (fun r : ℝ => ε * r + ψ 0) := by
    apply eq_of_fderiv_eq (hψ.differentiable (by decide)) (by fun_prop)
      (fun r => ?_) 0 (by simp)
    rw [← toSpanSingleton_deriv, ← toSpanSingleton_deriv, hderiv r]
  exact congrFun heq

theorem affine_of_rate_in_band_of_le {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t)
    {α β c t₀ t₁ : ℝ} (hrate : ∀ t, h t ∈ Ioo α β → h' t = c) (h0 : h t₀ ∈ Ioo α β)
    (h1 : h t₀ + c * (t₁ - t₀) ∈ Ioo α β) (ht : t₀ ≤ t₁) :
    h t₁ = h t₀ + c * (t₁ - t₀) := by
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hmem : ∀ x ∈ Icc t₀ t₁, h t₀ + c * (x - t₀) ∈ Ioo α β := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨h0a, h0b⟩ := h0
    obtain ⟨h1a, h1b⟩ := h1
    rcases le_total 0 c with hc | hc
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  have key : Icc t₀ t₁ ⊆ {x | h x = h t₀ + c * (x - t₀)} := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    · exact (isClosed_eq hcont (by fun_prop)).inter isClosed_Icc
    · change h t₀ = h t₀ + c * (t₀ - t₀)
      ring
    · rintro x ⟨hx, hxI⟩
      have hx' : h x = h t₀ + c * (x - t₀) := hx
      have hxb : h x ∈ Ioo α β := by
        rw [hx']
        exact hmem x (Ico_subset_Icc_self hxI)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.preimage hcont) x hxb
      have hD : ∀ z ∈ Ioo (x - ε) (x + ε),
          HasDerivWithinAt (fun z => h z - c * z) 0 (Ioo (x - ε) (x + ε)) z := by
        intro z hz
        have hzb : h z ∈ Ioo α β := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hz.1, hz.2])
        have h2 : HasDerivAt (fun z => h z - c * z) (h' z - c * 1) z :=
          (hd z).sub ((hasDerivAt_id z).const_mul c)
        rw [hrate z hzb, mul_one, sub_self] at h2
        exact h2.hasDerivWithinAt
      refine Filter.mem_of_superset (Ico_mem_nhdsGT (by linarith : x < x + ε)) ?_
      intro y hy
      have hxm : x ∈ Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
      have hym : y ∈ Ioo (x - ε) (x + ε) := ⟨by linarith [hy.1], hy.2⟩
      have hn := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD (C := 0)
        (fun y hy => by simp) (convex_Ioo _ _) hxm hym
      have : (h y - c * y) - (h x - c * x) = 0 :=
        norm_le_zero_iff.mp (by simpa only [zero_mul] using hn)
      change h y = h t₀ + c * (y - t₀)
      linarith
  exact key ⟨ht, le_rfl⟩

theorem affine_of_rate_in_band {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t)
    {α β c t₀ t₁ : ℝ} (hrate : ∀ t, h t ∈ Ioo α β → h' t = c) (h0 : h t₀ ∈ Ioo α β)
    (h1 : h t₀ + c * (t₁ - t₀) ∈ Ioo α β) : h t₁ = h t₀ + c * (t₁ - t₀) := by
  rcases le_total t₀ t₁ with ht | ht
  · exact affine_of_rate_in_band_of_le hd hrate h0 h1 ht
  · have hd' : ∀ t, HasDerivAt (fun t => h (-t)) (-h' (-t)) t := by
      intro t
      have h2 : HasDerivAt (fun t => h (-t)) (h' (-t) * -1) t := (hd (-t)).comp t (hasDerivAt_neg t)
      rw [mul_neg_one] at h2
      exact h2
    have h2 := affine_of_rate_in_band_of_le (h := fun t => h (-t)) hd' (c := -c) (t₀ := -t₀)
      (t₁ := -t₁) (fun t ht => by rw [hrate (-t) ht]) (by simpa only [neg_neg] using h0)
      (by
        have h3 : h (- -t₀) + -c * (-t₁ - -t₀) = h t₀ + c * (t₁ - t₀) := by
          rw [neg_neg]
          ring
        change h (- -t₀) + -c * (-t₁ - -t₀) ∈ Ioo α β
        rw [h3]
        exact h1) (by linarith)
    simp only [neg_neg] at h2
    linarith

end DifferentialGeometry.Analysis
