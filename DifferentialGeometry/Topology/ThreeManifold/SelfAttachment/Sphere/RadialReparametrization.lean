module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalDiffeomorphStraightening
public import DifferentialGeometry.Topology.Manifold.IntervalDiffeomorphism

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem exists_stereographic_cylinder_reparametrization :
    ∃ D : ℝ ≃ₘ[ℝ] ℝ, StrictMono D ∧ D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 ∧
      (D : ℝ → ℝ) =ᶠ[𝓝 0] (fun t => t / 15) ∧
      (D : ℝ → ℝ) =ᶠ[𝓝 1] (fun t => (16 / (2 - t) - 1) / 15) := by
  have h₀ : ContDiffOn ℝ ∞ (fun t : ℝ => t / 15) univ := by fun_prop
  have h₁ : ContDiffOn ℝ ∞ (fun t : ℝ => (16 / (2 - t) - 1) / 15) (Iio 2) := by
    exact ((contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id)
      (fun t ht => by change t < 2 at ht; exact (sub_pos.mpr ht).ne')).sub contDiffOn_const).div_const 15
  have hd₀ : deriv (fun t : ℝ => t / 15) 0 = 1 / 15 := by
    exact ((hasDerivAt_id (0 : ℝ)).div_const 15).deriv
  have hd₁ : deriv (fun t : ℝ => (16 / (2 - t) - 1) / 15) 1 = 16 / 15 := by
    have h := (((hasDerivAt_const (1 : ℝ) 16).div
      ((hasDerivAt_const (1 : ℝ) 2).sub (hasDerivAt_id 1)) (by norm_num)).sub_const 1).div_const 15
    convert h.deriv using 1 <;> norm_num
  obtain ⟨D, hm, hlow, hupp, himg⟩ :=
    DifferentialGeometry.Analysis.exists_diffeomorph_eq_endpoint_germs (a := 0) (b := 1)
      (by norm_num) isOpen_univ (mem_univ _) h₀ isOpen_Iio (by norm_num) h₁
      (by norm_num) (by norm_num) (by rw [hd₀]; norm_num) (by rw [hd₁]; norm_num)
  exact ⟨D, hm, himg, hlow, hupp⟩

def unitIntervalRestriction (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1) :
    Diffeomorph (𝓡∂ 1) (𝓡∂ 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∞ :=
  Diffeomorph.of_image_Icc D hI

theorem unitIntervalRestriction_apply (D : ℝ ≃ₘ[ℝ] ℝ)
    (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1) (t : Icc (0 : ℝ) 1) :
    (unitIntervalRestriction D hI t).val = D t.val :=
  Diffeomorph.of_image_Icc_apply D hI t

end DifferentialGeometry.Topology.Manifold
