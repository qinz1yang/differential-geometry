module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Uniqueness.NormalizedUniquenessR5
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Automorphism

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Filter Metric ComplexConjugate
open scoped Topology

namespace DifferentialGeometry.Geometry

theorem norm_diskMobius_lt_one {a c z : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (hz : ‖z‖ < 1) :
    ‖diskMobius a c z‖ < 1 := by
  have hden := Complex.diskMoebius_denominator_ne_zero ha hz.le
  have hkey := Complex.normSq_diskMoebius_identity a z
  have ha2 : Complex.normSq a < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg a]
  have hz2 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hpos : 0 < Complex.normSq (1 - conj a * z) := Complex.normSq_pos.mpr hden
  have hlt : Complex.normSq (z - a) < Complex.normSq (1 - conj a * z) := by
    nlinarith [mul_pos (sub_pos.mpr ha2) (sub_pos.mpr hz2)]
  have hsq : ‖z - a‖ ^ 2 < ‖1 - conj a * z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    exact hlt
  have hnorm : ‖z - a‖ < ‖1 - conj a * z‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  unfold diskMobius
  rw [norm_div, norm_mul, hc, one_mul, div_lt_one (norm_pos_iff.mpr hden)]
  exact hnorm

theorem diskMobius_neg_comp {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    diskMobius (-a) 1 (diskMobius a 1 z) = z := by
  have hD := Complex.diskMoebius_denominator_ne_zero ha hz
  have h1a : (1 : ℂ) - conj a * a ≠ 0 := by
    rw [Complex.conj_mul']
    intro h
    have hr' : (1 : ℝ) - ‖a‖ ^ 2 = 0 := by exact_mod_cast h
    nlinarith [norm_nonneg a]
  have key : 1 * (z - a) / (1 - conj a * z) * (1 - conj a * z) = z - a := by
    rw [one_mul, div_mul_cancel₀ _ hD]
  unfold diskMobius
  rw [map_neg]
  have hE : 1 - -conj a * (1 * (z - a) / (1 - conj a * z)) =
      (1 - conj a * a) / (1 - conj a * z) := by
    rw [eq_div_iff hD]
    linear_combination (conj a) * key
  have hN : 1 * (1 * (z - a) / (1 - conj a * z) - -a) =
      z * (1 - conj a * a) / (1 - conj a * z) := by
    rw [eq_div_iff hD]
    linear_combination key
  rw [hE, hN, div_div_div_cancel_right₀ hD, mul_div_assoc, div_self h1a, mul_one]

theorem diskMobius_self (a c : ℂ) : diskMobius a c a = 0 := by
  simp [diskMobius]

theorem diskMobius_neg_zero (a : ℂ) : diskMobius (-a) 1 0 = a := by
  simp [diskMobius]

theorem differentiableOn_diskMobius {a : ℂ} (ha : ‖a‖ < 1) (c : ℂ) :
    DifferentiableOn ℂ (diskMobius a c) (ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  apply DifferentiableAt.differentiableWithinAt
  unfold diskMobius
  apply DifferentiableAt.div
  · fun_prop
  · fun_prop
  · exact Complex.diskMoebius_denominator_ne_zero ha hz'

theorem eq_const_mul_of_bijOn_ball_of_map_zero {ψ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hmaps : MapsTo ψ (ball 0 1) (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) (hsurj : SurjOn ψ (ball 0 1) (ball 0 1)) (h0 : ψ 0 = 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, ψ z = c * z := by
  obtain ⟨a, c, ha, hc, hψ⟩ :=
    Complex.eqOn_diskMoebius_of_bijOn_ball hd hmaps hinj hsurj
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    norm_num at hc
  have hzero : c * Complex.diskMoebius a 0 = 0 := by
    have h := hψ (mem_ball_self one_pos)
    rw [h0] at h
    exact h.symm
  have ha0 : a = 0 := by
    have h : c * (-a) = 0 := by simpa [Complex.diskMoebius] using hzero
    exact neg_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc0)
  refine ⟨c, hc, fun z hz => ?_⟩
  simpa [Complex.diskMoebius, ha0] using hψ hz

theorem diskMobius_of_bijOn_ball {φ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (hinj : InjOn φ (ball 0 1)) (hsurj : SurjOn φ (ball 0 1) (ball 0 1)) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧ EqOn φ (diskMobius a c) (ball 0 1) := by
  obtain ⟨a, c, ha, hc, hφ⟩ :=
    Complex.eqOn_diskMoebius_of_bijOn_ball hd hmaps hinj hsurj
  refine ⟨a, c, ha, hc, fun z hz => ?_⟩
  rw [diskMobius, mul_div_assoc]
  exact hφ hz

end DifferentialGeometry.Geometry
