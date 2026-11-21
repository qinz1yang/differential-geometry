module

public import Mathlib.Analysis.Complex.Basic
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.MaximumPrinciple
public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.Gradient
public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LaplacianCalculus

@[expose] public section

noncomputable section

open InnerProductSpace Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem differential_laplacian_at_nonnegative_zero {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hn : ∀ᶠ q in 𝓝 z, 0 ≤ f q) (hz : f z = 0) :
    fderiv ℝ f z = 0 ∧ 0 ≤ Laplacian.laplacian f z := by
  have hm : IsLocalMin f z := by
    change ∀ᶠ q in 𝓝 z, f z ≤ f q
    simpa only [hz] using hn
  exact ⟨hm.fderiv_eq_zero, laplacian_nonneg_of_localMin hf hm⟩

private theorem partial_log {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hz : f z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun q => Real.log (f q)) z v = fderiv ℝ f z v / f z := by
  rw [(hf.hasFDerivAt.log hz).fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

theorem laplacian_log_add {a b : ℂ → ℝ} {z : ℂ}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (hapos : 0 < a z) (hbpos : 0 < b z) :
    Laplacian.laplacian (fun q => Real.log (a q + b q)) z =
      a z / (a z + b z) * Laplacian.laplacian (fun q => Real.log (a q)) z +
      b z / (a z + b z) * Laplacian.laplacian (fun q => Real.log (b q)) z +
      (a z * b z / (a z + b z) ^ 2) *
        ‖gradient (fun q => Real.log (a q)) z - gradient (fun q => Real.log (b q)) z‖ ^ 2 := by
  have ha0 := hapos.ne'
  have hb0 := hbpos.ne'
  have hab0 := (add_pos hapos hbpos).ne'
  rw [laplacian_log (ha.add hb) hab0, laplacian_log ha ha0, laplacian_log hb hb0,
    norm_gradient_sub_complex_sq]
  erw [ha.laplacian_add hb, fderiv_fun_add (ha.differentiableAt (by norm_num))
    (hb.differentiableAt (by norm_num))]
  simp only [_root_.add_apply, partial_log (ha.differentiableAt (by norm_num)) ha0,
    partial_log (hb.differentiableAt (by norm_num)) hb0]
  field_simp
  ring

theorem neg_half_laplacian_log_add_le {a b : ℂ → ℝ} {z : ℂ}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (hapos : 0 < a z) (hbpos : 0 < b z) :
    -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q + b q)) z ≤
      a z / (a z + b z) * (-(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q)) z) +
      b z / (a z + b z) * (-(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (b q)) z) := by
  rw [laplacian_log_add ha hb hapos hbpos]
  have hn : 0 ≤ (a z * b z / (a z + b z) ^ 2) *
      ‖gradient (fun q => Real.log (a q)) z - gradient (fun q => Real.log (b q)) z‖ ^ 2 := by
    positivity
  linarith

theorem neg_half_laplacian_log_add_at_zero {a b : ℂ → ℝ} {z : ℂ}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (han : ∀ᶠ q in 𝓝 z, 0 ≤ a q) (ha0 : a z = 0) (hbpos : 0 < b z) :
    -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q + b q)) z =
      -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (b q)) z -
        Laplacian.laplacian a z / (2 * b z) := by
  have hd := (differential_laplacian_at_nonnegative_zero ha han ha0).1
  have hab0 : a z + b z ≠ 0 := by simpa only [ha0, zero_add] using hbpos.ne'
  rw [laplacian_log (ha.add hb) hab0, laplacian_log hb hbpos.ne']
  erw [ha.laplacian_add hb, fderiv_fun_add (ha.differentiableAt (by norm_num))
    (hb.differentiableAt (by norm_num))]
  simp only [ha0, zero_add, hd]
  ring

theorem neg_half_laplacian_log_add_le_at_zero {a b : ℂ → ℝ} {z : ℂ}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (han : ∀ᶠ q in 𝓝 z, 0 ≤ a q) (ha0 : a z = 0) (hbpos : 0 < b z) :
    -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q + b q)) z ≤
      -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (b q)) z := by
  rw [neg_half_laplacian_log_add_at_zero ha hb han ha0 hbpos]
  exact sub_le_self _ (div_nonneg
    (differential_laplacian_at_nonnegative_zero ha han ha0).2 (by positivity))

theorem neg_half_laplacian_log_add_le_nonnegative {a b : ℂ → ℝ} {z : ℂ}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (han : ∀ᶠ q in 𝓝 z, 0 ≤ a q) (hbpos : 0 < b z) :
    -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q + b q)) z ≤
      (if a z = 0 then 0 else a z / (a z + b z) *
        (-(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q)) z)) +
      b z / (a z + b z) *
        (-(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (b q)) z) := by
  by_cases ha0 : a z = 0
  · simpa [ha0, hbpos.ne'] using
      neg_half_laplacian_log_add_le_at_zero ha hb han ha0 hbpos
  · rw [ite_eq_right ha0]
    exact neg_half_laplacian_log_add_le ha hb
      (lt_of_le_of_ne han.self_of_nhds (Ne.symm ha0)) hbpos

end DifferentialGeometry.Analysis
