module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Analysis.ODE

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem indexIntegrand_smul_self
    (B : F → F → ℝ)
    (hB : ∀ (c : ℝ) (x y : F), B (c • x) (c • y) = c ^ 2 * B x y)
    (A : F →ₗ[ℝ] F) (P DP : F) (s f f' : ℝ)
    (hDP : DP = (-2 * s) • A P) :
    (1 / 2 : ℝ) * ⟪f' • P + f • DP, f' • P + f • DP⟫ + B (f • P) (f • P) =
      f ^ 2 * ((1 / 2 : ℝ) * ⟪DP, DP⟫ + B P P) +
        (1 / 2 : ℝ) * f' ^ 2 * ⟪P, P⟫ - 2 * s * f * f' * ⟪A P, P⟫ := by
  rw [hDP]
  rw [hB]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_comm P (A P), starRingEnd_apply, star_trivial, map_neg, map_mul]
  ring

theorem sum_indexIntegrand_smul
    [FiniteDimensional ℝ F] {n : ℕ}
    (hn : n = Module.finrank ℝ F)
    (ρ : F →L[ℝ] F)
    (hρ : ∀ x y : F, ⟪ρ x, y⟫ = ⟪x, ρ y⟫)
    (P : Fin n → F) (hON : ∀ i j, ⟪P i, P j⟫ = if i = j then 1 else 0)
    (DP : Fin n → F) (s χ χ' : ℝ)
    (hDP : ∀ i, DP i = (-2 * s) • ρ (P i)) :
    (∑ i : Fin n,
      (1 / 2 : ℝ) * (⟪χ' • P i + χ • DP i, χ' • P i + χ • DP i⟫ -
        ⟪ρ (χ • P i), χ • P i⟫)) =
      χ ^ 2 * (∑ i : Fin n,
        (1 / 2 : ℝ) * (⟪DP i, DP i⟫ - ⟪ρ (P i), P i⟫)) +
        (n / 2 : ℝ) * χ' ^ 2 -
          2 * s * χ * χ' * LinearMap.trace ℝ F ρ := by
  classical
  let B : F → F → ℝ := fun x y => -((1 / 2 : ℝ) * ⟪ρ x, y⟫)
  have hB : ∀ (c : ℝ) (x y : F), B (c • x) (c • y) = c ^ 2 * B x y := by
    intro c x y
    dsimp only [B]
    rw [map_smul, inner_smul_left, inner_smul_right]
    change -(1 / 2 * (c * (c * ⟪ρ x, y⟫))) = c ^ 2 * -(1 / 2 * ⟪ρ x, y⟫)
    ring
  have hterm : ∀ i : Fin n,
      (1 / 2 : ℝ) * (⟪χ' • P i + χ • DP i, χ' • P i + χ • DP i⟫ -
          ⟪ρ (χ • P i), χ • P i⟫) =
        χ ^ 2 * ((1 / 2 : ℝ) * (⟪DP i, DP i⟫ - ⟪ρ (P i), P i⟫)) +
          (1 / 2 : ℝ) * χ' ^ 2 * ⟪P i, P i⟫ -
            2 * s * χ * χ' * ⟪ρ (P i), P i⟫ := by
    intro i
    have h := indexIntegrand_smul_self B hB
      (ρ : F →ₗ[ℝ] F) (P i) (DP i) s χ χ' (hDP i)
    dsimp only [B] at h
    rw [map_smul, inner_smul_left, inner_smul_right] at h
    convert h using 1
    · simp only [map_smul, inner_smul_left, inner_smul_right]
      ring_nf
    · simp only [ContinuousLinearMap.coe_coe]
      ring_nf
  have hsumP : (∑ i : Fin n, ⟪P i, P i⟫) = (n : ℝ) := by
    simp only [hON, ite_true, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hon : Orthonormal ℝ P := orthonormal_iff_ite.mpr hON
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ F := by
    simpa using hn
  let b : Module.Basis (Fin n) ℝ F :=
    basisOfLinearIndependentOfCardEqFinrank' P hon.linearIndependent hcard
  have hb : ⇑b = P := by
    simpa only [b] using
      coe_basisOfLinearIndependentOfCardEqFinrank' P hon.linearIndependent hcard
  let ob : OrthonormalBasis (Fin n) ℝ F := b.toOrthonormalBasis (by simpa only [hb] using hon)
  have hob : ⇑ob = P := by
    simp only [ob, Module.Basis.coe_toOrthonormalBasis, hb]
  have htrace : (∑ i : Fin n, ⟪ρ (P i), P i⟫) = LinearMap.trace ℝ F ρ := by
    rw [← hob]
    rw [LinearMap.trace_eq_sum_inner (ρ : F →ₗ[ℝ] F) ob]
    exact Finset.sum_congr rfl (fun i _ => hρ (ob i) (ob i))
  calc
    (∑ i : Fin n,
        (1 / 2 : ℝ) * (⟪χ' • P i + χ • DP i, χ' • P i + χ • DP i⟫ -
          ⟪ρ (χ • P i), χ • P i⟫)) =
        ∑ i : Fin n,
          (χ ^ 2 * ((1 / 2 : ℝ) * (⟪DP i, DP i⟫ - ⟪ρ (P i), P i⟫)) +
            (1 / 2 : ℝ) * χ' ^ 2 * ⟪P i, P i⟫ -
              2 * s * χ * χ' * ⟪ρ (P i), P i⟫) :=
      Finset.sum_congr rfl (fun i _ => hterm i)
    _ = χ ^ 2 * (∑ i : Fin n,
          (1 / 2 : ℝ) * (⟪DP i, DP i⟫ - ⟪ρ (P i), P i⟫)) +
        (1 / 2 : ℝ) * χ' ^ 2 * (∑ i : Fin n, ⟪P i, P i⟫) -
          2 * s * χ * χ' * (∑ i : Fin n, ⟪ρ (P i), P i⟫) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum]
    _ = χ ^ 2 * (∑ i : Fin n,
          (1 / 2 : ℝ) * (⟪DP i, DP i⟫ - ⟪ρ (P i), P i⟫)) +
        (n / 2 : ℝ) * χ' ^ 2 -
          2 * s * χ * χ' * LinearMap.trace ℝ F ρ := by
      rw [hsumP, htrace]
      ring

section Bilinear

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

theorem indexIntegrand_smul_self_bilin
    (G : F → F → ℝ)
    (hGadd : ∀ x y z : F, G (x + y) z = G x z + G y z)
    (hGsmul : ∀ (c : ℝ) (x y : F), G (c • x) y = c * G x y)
    (hGsymm : ∀ x y : F, G x y = G y x)
    (B : F → F → ℝ)
    (hB : ∀ (c : ℝ) (x y : F), B (c • x) (c • y) = c ^ 2 * B x y)
    (A : F →ₗ[ℝ] F) (P DP : F) (s f f' : ℝ)
    (hDP : DP = (-2 * s) • A P) :
    (1 / 2 : ℝ) * G (f' • P + f • DP) (f' • P + f • DP) + B (f • P) (f • P) =
      f ^ 2 * ((1 / 2 : ℝ) * G DP DP + B P P) +
        (1 / 2 : ℝ) * f' ^ 2 * G P P - 2 * s * f * f' * G (A P) P := by
  have hGadd' : ∀ x y z : F, G x (y + z) = G x y + G x z := by
    intro x y z
    rw [hGsymm x (y + z), hGadd, hGsymm y x, hGsymm z x]
  have hGsmul' : ∀ (c : ℝ) (x y : F), G x (c • y) = c * G x y := by
    intro c x y
    rw [hGsymm x (c • y), hGsmul, hGsymm y x]
  rw [hDP, hB]
  simp only [hGadd, hGadd', hGsmul, hGsmul', hGsymm (A P) P]
  ring

theorem sum_indexIntegrand_smul_bilin
    {n : ℕ}
    (G : F → F → ℝ)
    (hGadd : ∀ x y z : F, G (x + y) z = G x z + G y z)
    (hGsmul : ∀ (c : ℝ) (x y : F), G (c • x) y = c * G x y)
    (hGsymm : ∀ x y : F, G x y = G y x)
    (B : F → F → ℝ)
    (hB : ∀ (c : ℝ) (x y : F), B (c • x) (c • y) = c ^ 2 * B x y)
    (A : F →ₗ[ℝ] F)
    (P : Fin n → F) (hON : ∀ i j, G (P i) (P j) = if i = j then 1 else 0)
    (DP : Fin n → F) (s f f' : ℝ)
    (hDP : ∀ i, DP i = (-2 * s) • A (P i)) :
    (∑ i : Fin n,
      ((1 / 2 : ℝ) * G (f' • P i + f • DP i) (f' • P i + f • DP i) +
        B (f • P i) (f • P i))) =
      f ^ 2 * (∑ i : Fin n,
        ((1 / 2 : ℝ) * G (DP i) (DP i) + B (P i) (P i))) +
        (n / 2 : ℝ) * f' ^ 2 - 2 * s * f * f' * (∑ i : Fin n, G (A (P i)) (P i)) := by
  classical
  have hterm : ∀ i : Fin n,
      (1 / 2 : ℝ) * G (f' • P i + f • DP i) (f' • P i + f • DP i) +
          B (f • P i) (f • P i) =
        f ^ 2 * ((1 / 2 : ℝ) * G (DP i) (DP i) + B (P i) (P i)) +
          (1 / 2 : ℝ) * f' ^ 2 * G (P i) (P i) -
            2 * s * f * f' * G (A (P i)) (P i) :=
    fun i => indexIntegrand_smul_self_bilin G hGadd hGsmul hGsymm B hB A
      (P i) (DP i) s f f' (hDP i)
  have hsumP : (∑ i : Fin n, G (P i) (P i)) = (n : ℝ) := by
    simp only [hON, ite_true, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  calc
    (∑ i : Fin n,
        ((1 / 2 : ℝ) * G (f' • P i + f • DP i) (f' • P i + f • DP i) +
          B (f • P i) (f • P i))) =
        ∑ i : Fin n,
          (f ^ 2 * ((1 / 2 : ℝ) * G (DP i) (DP i) + B (P i) (P i)) +
            (1 / 2 : ℝ) * f' ^ 2 * G (P i) (P i) -
              2 * s * f * f' * G (A (P i)) (P i)) :=
      Finset.sum_congr rfl (fun i _ => hterm i)
    _ = f ^ 2 * (∑ i : Fin n,
          ((1 / 2 : ℝ) * G (DP i) (DP i) + B (P i) (P i))) +
        (1 / 2 : ℝ) * f' ^ 2 * (∑ i : Fin n, G (P i) (P i)) -
          2 * s * f * f' * (∑ i : Fin n, G (A (P i)) (P i)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum]
    _ = f ^ 2 * (∑ i : Fin n,
          ((1 / 2 : ℝ) * G (DP i) (DP i) + B (P i) (P i))) +
        (n / 2 : ℝ) * f' ^ 2 - 2 * s * f * f' * (∑ i : Fin n, G (A (P i)) (P i)) := by
      rw [hsumP]
      ring

end Bilinear

end DifferentialGeometry.Analysis.ODE
