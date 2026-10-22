import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option autoImplicit false

noncomputable section
open Set
namespace DifferentialGeometry.RicciFlow.LongTime

theorem gronwall_log_upper_S45 {φ d : ℝ → ℝ} {t u η : ℝ} (ht : 0 < t) (htu : t ≤ u)
    (hφ : ∀ s ∈ Icc t u, HasDerivAt φ (d s) s) (hd : ∀ s ∈ Icc t u, d s ≤ η / s * φ s) :
    φ u ≤ (u / t) ^ η * φ t := by
  have hψ : ∀ s ∈ Icc t u, HasDerivAt (fun x => φ x * x ^ (-η))
      (d s * s ^ (-η) + φ s * (-η * s ^ (-η - 1))) s := fun s hs =>
    (hφ s hs).mul (Real.hasDerivAt_rpow_const (Or.inl (ht.trans_le hs.1).ne'))
  have hanti : AntitoneOn (fun x => φ x * x ^ (-η)) (Icc t u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t u)
    · exact fun s hs => (hψ s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hψ s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have hspos : 0 < s := ht.trans_le hs'.1
      rw [(hψ s hs').deriv]
      have h1 : s ^ (-η - 1) = s ^ (-η) / s := by
        rw [Real.rpow_sub hspos, Real.rpow_one]
      have h2 := hd s hs'
      have h3 : 0 < s ^ (-η) := Real.rpow_pos_of_pos hspos _
      rw [h1]
      have : d s * s ^ (-η) + φ s * (-η * (s ^ (-η) / s)) =
          (d s - η / s * φ s) * s ^ (-η) := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h3.le
  have key := hanti ⟨le_rfl, htu⟩ ⟨htu, le_rfl⟩ htu
  have hupos : 0 < u := ht.trans_le htu
  have hp1 : 0 < u ^ η := Real.rpow_pos_of_pos hupos _
  have hp2 : 0 < t ^ η := Real.rpow_pos_of_pos ht _
  simp only [Real.rpow_neg hupos.le, Real.rpow_neg ht.le, ← div_eq_mul_inv] at key
  rw [div_le_div_iff₀ hp1 hp2] at key
  rw [Real.div_rpow hupos.le ht.le, div_mul_eq_mul_div, le_div_iff₀ hp2]
  linarith [key]

theorem gronwall_log_lower_S45 {φ d : ℝ → ℝ} {t u η : ℝ} (ht : 0 < t) (htu : t ≤ u)
    (hφ : ∀ s ∈ Icc t u, HasDerivAt φ (d s) s) (hd : ∀ s ∈ Icc t u, -(η / s * φ s) ≤ d s) :
    φ t ≤ (u / t) ^ η * φ u := by
  have hψ : ∀ s ∈ Icc t u, HasDerivAt (fun x => φ x * x ^ η)
      (d s * s ^ η + φ s * (η * s ^ (η - 1))) s := fun s hs =>
    (hφ s hs).mul (Real.hasDerivAt_rpow_const (Or.inl (ht.trans_le hs.1).ne'))
  have hmono : MonotoneOn (fun x => φ x * x ^ η) (Icc t u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t u)
    · exact fun s hs => (hψ s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hψ s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have hspos : 0 < s := ht.trans_le hs'.1
      rw [(hψ s hs').deriv]
      have h1 : s ^ (η - 1) = s ^ η / s := by
        rw [Real.rpow_sub hspos, Real.rpow_one]
      have h2 := hd s hs'
      have h3 : 0 < s ^ η := Real.rpow_pos_of_pos hspos _
      rw [h1]
      have : d s * s ^ η + φ s * (η * (s ^ η / s)) =
          (d s + η / s * φ s) * s ^ η := by ring
      rw [this]
      exact mul_nonneg (by linarith) h3.le
  have key := hmono ⟨le_rfl, htu⟩ ⟨htu, le_rfl⟩ htu
  have hupos : 0 < u := ht.trans_le htu
  have hp1 : 0 < u ^ η := Real.rpow_pos_of_pos hupos _
  have hp2 : 0 < t ^ η := Real.rpow_pos_of_pos ht _
  simp only at key
  rw [Real.div_rpow hupos.le ht.le, div_mul_eq_mul_div, le_div_iff₀ hp2]
  linarith [key]

theorem metric_variation_S45 {gv rv : ℝ → ℝ} {t u η : ℝ} (ht : 0 < t) (htu : t ≤ u)
    (hflow : ∀ s ∈ Icc t u, HasDerivAt gv (-2 * rv s) s)
    (hdef : ∀ s ∈ Icc t u, |2 * s * rv s + gv s| ≤ η * gv s) :
    gv t / t ≤ (u / t) ^ η * (gv u / u) ∧ gv u / u ≤ (u / t) ^ η * (gv t / t) := by
  have hφ : ∀ s ∈ Icc t u, HasDerivAt (fun x => gv x / x)
      ((-2 * rv s * s - gv s) / s ^ 2) s := by
    intro s hs
    have hs0 : s ≠ 0 := (ht.trans_le hs.1).ne'
    have h := (hflow s hs).div (hasDerivAt_id' s) hs0
    convert h using 1
    ring
  have hbd : ∀ s ∈ Icc t u, |(-2 * rv s * s - gv s) / s ^ 2| ≤ η / s * (gv s / s) := by
    intro s hs
    have hspos : 0 < s := ht.trans_le hs.1
    have h1 := hdef s hs
    rw [abs_div, abs_of_pos (pow_pos hspos 2), div_le_iff₀ (pow_pos hspos 2)]
    have : |-2 * rv s * s - gv s| = |2 * s * rv s + gv s| := by
      rw [← abs_neg]; congr 1; ring
    rw [this]
    calc |2 * s * rv s + gv s| ≤ η * gv s := h1
      _ = η / s * (gv s / s) * s ^ 2 := by field_simp
  constructor
  · exact gronwall_log_lower_S45 ht htu hφ (fun s hs => by
      have := (abs_le.mp (hbd s hs)).1; linarith)
  · exact gronwall_log_upper_S45 ht htu hφ (fun s hs => by
      have := (abs_le.mp (hbd s hs)).2; linarith)

end DifferentialGeometry.RicciFlow.LongTime
