import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import DifferentialGeometry.Topology.Manifold.RatioCompatibleDefiner

set_option autoImplicit false

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem hlin_normalisation_v_two_R_FXR {u R : ℝ} (hR : R ≠ 0) :
    (u / R - 2 / 5) - 2 / 5 = (2 * R / R) * (u / (2 * R) - 2 / 5) := by
  have h2R : (2 : ℝ) * R ≠ 0 := mul_ne_zero two_ne_zero hR
  field_simp [hR, h2R]
  ring

theorem normalisation_ne_v_two_R_FXR {u R : ℝ} (hR : R ≠ 0) (hu : u ≠ 4 / 5 * R) :
    (2 * R / R) * (u / (2 * R) - 2 / 5) ≠ u / (2 * R) - 2 / 5 := by
  intro h
  apply hu
  have h2R : (2 : ℝ) * R ≠ 0 := mul_ne_zero two_ne_zero hR
  have h2 : 2 * R / R = (2 : ℝ) := by rw [mul_div_assoc, div_self hR, mul_one]
  have h3 : u / (2 * R) = 2 / 5 := by
    rw [h2] at h
    linarith only [h]
  have h4 := congrArg (fun t : ℝ => t * (2 * R)) h3
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ h2R, mul_one] at h4
  exact h4.trans (by ring)

theorem contMDiff_sub_FXR : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x - 4 / 5) :=
  contMDiff_id.sub contMDiff_const

theorem mfderiv_sub_ne_zero_FXR (x : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x - 4 / 5) x ≠ 0 := by
  have h := ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (M := ℝ) x).sub
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (M := ℝ) (M' := ℝ) (4 / 5 : ℝ) x)).mfderiv
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id - fun _ : ℝ => (4 / 5 : ℝ)) x ≠ 0
  rw [h]
  intro h0
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L (1 : ℝ)) h0
  have h2 : (1 : ℝ) - 0 = 0 := h1
  simp at h2

theorem ratio_definer_v_two_R_FXR :
    ∃ (F : ℝ → ℝ) (N : Set ℝ), IsOpen N ∧ {x : ℝ | x - 4 / 5 = 0} ⊆ N ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ F ∧ (∀ x ∈ N, F x = x / 2 - 2 / 5) ∧
      {x | F x ≤ 0} = Iic (4 / 5) ∧ {x | F x = 0} = {4 / 5} ∧
      (∀ x, F x = 0 → mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F x ≠ 0) ∧ ∃ x ∈ N, F x ≠ x - 4 / 5 := by
  obtain ⟨F, N, hNo, hZN, -, hF, hFN, hle, hlv, hreg⟩ :=
    exists_ratioCompatible_global_definer_ZSP35 (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (G := fun x : ℝ => x - 4 / 5) contMDiff_sub_FXR
      (fun x _ => mfderiv_sub_ne_zero_FXR x) (O := univ) isOpen_univ (subset_univ _)
      (r := fun x : ℝ => x / 2 - 2 / 5) (a := fun _ : ℝ => (2 : ℝ))
      contMDiff_const.contMDiffOn (fun _ _ => two_pos) (fun x _ => by ring)
  have h45 : (4 / 5 : ℝ) ∈ N := hZN (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hNo _ h45
  have hx : 4 / 5 + ε / 2 ∈ N := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith only [hε])]
    linarith only [hε])
  refine ⟨F, N, hNo, hZN, hF, hFN, ?_, ?_, fun x hx0 => ?_, 4 / 5 + ε / 2, hx, ?_⟩
  · rw [hle]
    ext x
    simp only [mem_ofPred_eq, mem_Iic]
    constructor <;> intro h <;> linarith only [h]
  · rw [hlv]
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith only [h]
  · exact hreg x hx0
  · rw [hFN _ hx]
    intro h
    linarith only [h, hε]

theorem contMDiff_one_add_sq_FXR : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => 1 + x ^ 2) :=
  contMDiff_const.add (contMDiff_id.pow 2)

theorem ratio_definer_variable_factor_FXR :
    ∃ (F : ℝ → ℝ) (N : Set ℝ), IsOpen N ∧ (4 / 5 : ℝ) ∈ N ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ F ∧ (∀ x ∈ N, F x = x - 4 / 5) ∧
      {x | F x ≤ 0} = Iic (4 / 5) ∧ ∃ x ∈ N, F x ≠ (x - 4 / 5) * (1 + x ^ 2) := by
  have hG : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => (x - 4 / 5) * (1 + x ^ 2)) :=
    contMDiff_sub_FXR.mul contMDiff_one_add_sq_FXR
  have hreg : ∀ x : ℝ, (x - 4 / 5) * (1 + x ^ 2) = 0 →
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => (x - 4 / 5) * (1 + x ^ 2)) x ≠ 0 := by
    intro x hx
    have hx45 : x - 4 / 5 = 0 := by
      rcases mul_eq_zero.mp hx with h | h
      · exact h
      · linarith [sq_nonneg x]
    rw [mfderiv_mul_of_eq_zero_ZSP35 (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (contMDiff_sub_FXR.mdifferentiableAt (by simp))
      (contMDiff_one_add_sq_FXR.mdifferentiableAt (by simp)) hx45]
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by linarith [sq_nonneg x]
    exact smul_ne_zero hpos.ne' (mfderiv_sub_ne_zero_FXR x)
  obtain ⟨F, N, hNo, hZN, -, hF, hFN, hle, -, -⟩ :=
    exists_ratioCompatible_global_definer_ZSP35 (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (G := fun x : ℝ => (x - 4 / 5) * (1 + x ^ 2)) hG hreg (O := univ) isOpen_univ
      (subset_univ _) (r := fun x : ℝ => x - 4 / 5) (a := fun x : ℝ => 1 + x ^ 2)
      contMDiff_one_add_sq_FXR.contMDiffOn (fun x _ => by positivity) (fun x _ => by ring)
  have h45 : (4 / 5 : ℝ) ∈ N := hZN (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hNo _ h45
  have hx : 4 / 5 + ε / 2 ∈ N := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith only [hε])]
    linarith only [hε])
  refine ⟨F, N, hNo, h45, hF, hFN, ?_, 4 / 5 + ε / 2, hx, ?_⟩
  · rw [hle]
    ext x
    simp only [mem_ofPred_eq, mem_Iic]
    constructor
    · intro h
      by_contra hlt
      have : 0 < (x - 4 / 5) * (1 + x ^ 2) :=
        mul_pos (by linarith only [not_le.mp hlt]) (by linarith [sq_nonneg x])
      linarith only [this, h]
    · intro h
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by linarith [sq_nonneg x])
  · rw [hFN _ hx]
    intro h
    have ht : 0 < 4 / 5 + ε / 2 := by linarith only [hε]
    have h1 : (4 / 5 + ε / 2 - 4 / 5) * (4 / 5 + ε / 2) ^ 2 = 0 := by linarith only [h]
    have h2 : 0 < (4 / 5 + ε / 2 - 4 / 5) * (4 / 5 + ε / 2) ^ 2 :=
      mul_pos (by linarith only [hε]) (pow_pos ht 2)
    linarith only [h1, h2]

theorem global_function_not_ratio_FXR {N : Set ℝ} (hN : IsOpen N) (h45 : (4 / 5 : ℝ) ∈ N) :
    ∃ x ∈ N, x - 4 / 5 ≠ x / 2 - 2 / 5 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hN _ h45
  refine ⟨4 / 5 + ε / 2, hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith only [hε])]
    linarith only [hε]), fun h => ?_⟩
  linarith only [h, hε]

end DifferentialGeometry.Topology.Manifold
