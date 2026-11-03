module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Tactic.Module
public import DifferentialGeometry.Analysis.LinearAlgebra.PlanarBilinear

@[expose] public section

noncomputable section

open Complex InnerProductSpace
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem complex_mul_I_decompose (z : ℂ) :
    z * Complex.I = -z.im • (1 : ℂ) + z.re • Complex.I := by
  apply Complex.ext <;> simp [Complex.real_smul]

theorem bilinear_trace_complex_eq_normSq_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] V) (d : ℂ) :
    B d d + B (d * Complex.I) (d * Complex.I) =
      ‖d‖ ^ 2 • (B 1 1 + B Complex.I Complex.I) := by
  rw [complex_mul_I_decompose, complex_eq_real_smul_add d]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  simp only [← complex_eq_real_smul_add d, Complex.sq_norm, Complex.normSq_apply]
  module

theorem fderiv_apply_eq_deriv_mul {ψ : ℂ → ℂ} {z : ℂ}
    (hψ : DifferentiableAt ℂ ψ z) (v : ℂ) :
    fderiv ℝ ψ z v = deriv ψ z * v := by
  rw [(hψ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [mul_comm]

private theorem bilin_trace_std {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] V) :
    (∑ i : Fin (Module.finrank ℝ ℂ), B (stdOrthonormalBasis ℝ ℂ i)
      (stdOrthonormalBasis ℝ ℂ i)) = B 1 1 + B Complex.I Complex.I := by
  calc
    _ = TensorProduct.lift B (canonicalCovariantTensor ℂ) := by
      rw [canonicalCovariantTensor_eq_sum ℂ (stdOrthonormalBasis ℝ ℂ)]
      simp
    _ = _ := by
      rw [canonicalCovariantTensor_eq_sum ℂ Complex.orthonormalBasisOneI]
      simp

theorem laplacian_comp_holomorphic {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : ℂ → V} {ψ : ℂ → ℂ} {z : ℂ}
    (hY : ContDiffAt ℝ 2 Y (ψ z)) (hψ : ContDiffAt ℂ 2 ψ z) :
    Laplacian.laplacian (Y ∘ ψ) z = ‖deriv ψ z‖ ^ 2 • Laplacian.laplacian Y (ψ z) := by
  let B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] V := LinearMap.mk₂ ℝ
    (fun v w => fderiv ℝ (fderiv ℝ Y) (ψ z) (fderiv ℝ ψ z v) (fderiv ℝ ψ z w))
    (by intros; simp only [map_add, _root_.add_apply])
    (by intros; simp only [map_smul, _root_.smul_apply])
    (by intros; simp only [map_add]) (by intros; simp only [map_smul])
  have hsum := bilin_trace_std B
  have hrot := bilinear_trace_complex_eq_normSq_smul (LinearMap.mk₂ ℝ
    (fun v w => fderiv ℝ (fderiv ℝ Y) (ψ z) v w)
    (by intros; simp only [map_add, _root_.add_apply])
    (by intros; simp only [map_smul, _root_.smul_apply])
    (by intros; simp only [map_add]) (by intros; simp only [map_smul])) (deriv ψ z)
  dsimp only [B, LinearMap.mk₂_apply] at hsum hrot
  rw [(hψ.restrict_scalars ℝ).laplacian_comp hY,
    hψ.harmonicAt.2.eq_of_nhds, Pi.zero_apply, map_zero, zero_add, hsum]
  simp only [fderiv_apply_eq_deriv_mul (hψ.differentiableAt (by norm_num)), mul_one]
  rw [hrot, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  rfl

end DifferentialGeometry.Analysis
