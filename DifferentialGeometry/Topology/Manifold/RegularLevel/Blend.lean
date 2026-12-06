module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import all Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Ring
public import Mathlib.Geometry.Manifold.Algebra.Structures

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

section Blend

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

def innerCollarCutoff (τ₁ τ₂ t : ℝ) : ℝ := Real.smoothTransition ((τ₂ - t) / (τ₂ - τ₁))

theorem innerCollarCutoff_of_le {τ₁ τ₂ t : ℝ} (h : τ₁ < τ₂) (ht : t ≤ τ₁) :
    innerCollarCutoff τ₁ τ₂ t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (sub_pos.mpr h)]; linarith)

theorem innerCollarCutoff_of_ge {τ₁ τ₂ t : ℝ} (h : τ₁ < τ₂) (ht : τ₂ ≤ t) :
    innerCollarCutoff τ₁ τ₂ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr h).le)

theorem innerCollarCutoff_mem (τ₁ τ₂ t : ℝ) :
    0 ≤ innerCollarCutoff τ₁ τ₂ t ∧ innerCollarCutoff τ₁ τ₂ t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem antitone_innerCollarCutoff {τ₁ τ₂ : ℝ} (h : τ₁ < τ₂) :
    Antitone (innerCollarCutoff τ₁ τ₂) := fun a b hab =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr h).le)

theorem contDiff_innerCollarCutoff (τ₁ τ₂ : ℝ) : ContDiff ℝ ∞ (innerCollarCutoff τ₁ τ₂) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem mfderiv_cutoffBlend_pos {h ρ : M → ℝ} {φ : ℝ → ℝ} {c : ℝ} {y : M}
    {v : TangentSpace I y}
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h y) (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y)
    (hφ : DifferentiableAt ℝ φ (ρ y)) (hφ0 : 0 ≤ φ (ρ y)) (hφ1 : φ (ρ y) ≤ 1)
    (hφ' : deriv φ (ρ y) ≤ 0) (hD : ρ y - c - h y ≤ 0)
    (hhv : 0 < (show ℝ from mfderiv I 𝓘(ℝ, ℝ) h y v))
    (hρv : 0 < (show ℝ from mfderiv I 𝓘(ℝ, ℝ) ρ y v)) :
    0 < (show ℝ from
      mfderiv I 𝓘(ℝ, ℝ) (fun y => h y + φ (ρ y) * (ρ y - c - h y)) y v) := by
  set Lh : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) h y with hLh
  set Lρ : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) ρ y with hLρ
  have hh' : HasMFDerivAt I 𝓘(ℝ, ℝ) h y Lh := hh.hasMFDerivAt
  have hρ' : HasMFDerivAt I 𝓘(ℝ, ℝ) ρ y Lρ := hρ.hasMFDerivAt
  have hcst : ∀ k : ℝ, HasMFDerivAt I 𝓘(ℝ, ℝ) (fun _ : M => k) y (0 : E →L[ℝ] ℝ) :=
    fun k => hasMFDerivAt_const k y
  set Lφ : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (ρ y))).comp Lρ with hLφ
  have hφρ : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => φ (ρ y)) y Lφ :=
    hφ.hasDerivAt.hasFDerivAt.hasMFDerivAt.comp y hρ'
  have hD' : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => ρ y - c - h y) y ((Lρ - 0 - Lh : E →L[ℝ] ℝ)) :=
    (hρ'.sub (hcst c)).sub hh'
  have hall : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => h y + φ (ρ y) * (ρ y - c - h y)) y
      ((Lh + (φ (ρ y) • (Lρ - 0 - Lh) + (ρ y - c - h y) • Lφ) : E →L[ℝ] ℝ)) :=
    hh'.add (hφρ.mul hD')
  change 0 < (show ℝ from mfderiv I 𝓘(ℝ, ℝ)
    (fun y => h y + φ (ρ y) * (ρ y - c - h y)) y v)
  rw [hall.mfderiv]
  change 0 < Lh v at hhv
  change 0 < Lρ v at hρv
  have hval : ∀ w : E,
      ((Lh + (φ (ρ y) • (Lρ - 0 - Lh) + (ρ y - c - h y) • Lφ)) : E →L[ℝ] ℝ) w =
      Lh w + (φ (ρ y) * (Lρ w - Lh w) + (ρ y - c - h y) * (deriv φ (ρ y) * Lρ w)) := by
    intro w
    simp only [sub_zero, hLφ, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ContinuousLinearMap.coe_comp, comp_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, one_apply_eq_self]
    ring
  change 0 < ((Lh + (φ (ρ y) • (Lρ - 0 - Lh) + (ρ y - c - h y) • Lφ)) : E →L[ℝ] ℝ) v
  rw [hval v]
  have hcross : 0 ≤ (ρ y - c - h y) * (deriv φ (ρ y) * Lρ v) :=
    mul_nonneg_of_nonpos_of_nonpos hD (mul_nonpos_of_nonpos_of_nonneg hφ' hρv.le)
  set m : ℝ := min (Lh v) (Lρ v) with hm
  have hm0 : 0 < m := lt_min hhv hρv
  have hm1 : m ≤ Lh v := min_le_left _ _
  have hm2 : m ≤ Lρ v := min_le_right _ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hφ1) (sub_nonneg.mpr hm1),
    mul_nonneg hφ0 (sub_nonneg.mpr hm2)]


theorem exists_regular_blend {g₁ g₂ : M → ℝ} {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (hg₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ g₁) (hg₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ g₂)
    (hreg₁ : ∀ x, g₁ x < c₁ → mfderiv I 𝓘(ℝ, ℝ) g₁ x ≠ 0)
    (hreg₂ : ∀ x, c₂ < g₁ x → mfderiv I 𝓘(ℝ, ℝ) g₂ x ≠ 0)
    (hle : ∀ x, c₁ ≤ g₁ x → g₁ x ≤ c₂ → g₁ x ≤ g₂ x)
    (htr : ∀ x, c₁ ≤ g₁ x → g₁ x ≤ c₂ → ∃ v : TangentSpace I x,
      0 < (show ℝ from mfderiv I 𝓘(ℝ, ℝ) g₁ x v) ∧
        0 < (show ℝ from mfderiv I 𝓘(ℝ, ℝ) g₂ x v)) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v ∧ (∀ x, mfderiv I 𝓘(ℝ, ℝ) v x ≠ 0) ∧
      (∀ x, g₁ x ≤ c₁ → v x = g₁ x) ∧ ∀ x, c₂ ≤ g₁ x → v x = g₂ x := by
  set χ : ℝ → ℝ := innerCollarCutoff c₁ c₂ with hχ
  have hχs : ContDiff ℝ ∞ χ := contDiff_innerCollarCutoff c₁ c₂
  refine ⟨fun y => g₂ y + χ (g₁ y) * (g₁ y - 0 - g₂ y), ?_, ?_, ?_, ?_⟩
  · exact hg₂.add ((hχs.contMDiff.comp hg₁).mul ((hg₁.sub contMDiff_const).sub hg₂))
  · intro x h0
    rcases lt_or_ge (g₁ x) c₁ with hx | hx
    · have hloc : (fun y => g₂ y + χ (g₁ y) * (g₁ y - 0 - g₂ y)) =ᶠ[𝓝 x] g₁ := by
        filter_upwards [(isOpen_lt hg₁.continuous continuous_const).mem_nhds hx] with y hy
        rw [hχ, innerCollarCutoff_of_le hc (le_of_lt hy)]
        ring
      rw [hloc.mfderiv_eq] at h0
      exact hreg₁ x hx h0
    rcases lt_or_ge c₂ (g₁ x) with hx' | hx'
    · have hloc : (fun y => g₂ y + χ (g₁ y) * (g₁ y - 0 - g₂ y)) =ᶠ[𝓝 x] g₂ := by
        filter_upwards [(isOpen_lt continuous_const hg₁.continuous).mem_nhds hx'] with y hy
        rw [hχ, innerCollarCutoff_of_ge hc (le_of_lt hy)]
        ring
      rw [hloc.mfderiv_eq] at h0
      exact hreg₂ x hx' h0
    obtain ⟨w, hw₁, hw₂⟩ := htr x hx hx'
    have hpos := mfderiv_cutoffBlend_pos (I := I) (h := g₂) (ρ := g₁) (φ := χ) (c := 0)
      (y := x) (v := w) ((hg₂ x).mdifferentiableAt (by simp))
      ((hg₁ x).mdifferentiableAt (by simp)) ((hχs.differentiable (by simp)).differentiableAt)
      (innerCollarCutoff_mem _ _ _).1 (innerCollarCutoff_mem _ _ _).2
      ((antitone_innerCollarCutoff hc).deriv_nonpos) (by linarith [hle x hx hx']) hw₂ hw₁
    rw [h0] at hpos
    exact lt_irrefl _ hpos
  · intro x hx
    change g₂ x + χ (g₁ x) * (g₁ x - 0 - g₂ x) = g₁ x
    rw [hχ, innerCollarCutoff_of_le hc hx]
    ring
  · intro x hx
    change g₂ x + χ (g₁ x) * (g₁ x - 0 - g₂ x) = g₂ x
    rw [hχ, innerCollarCutoff_of_ge hc hx]
    ring


end Blend

end DifferentialGeometry.Topology.Manifold
