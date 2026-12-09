module

public import DifferentialGeometry.Analysis.Calculus.FiniteDimensional.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul

public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.ODE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem inner_eq_initial_of_hasDerivWithinAt_selfAdjoint
    {g : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {A : ℝ → V →L[ℝ] V} {J : Set ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hderiv : ∀ t ∈ J, ∀ v w,
      HasDerivWithinAt (fun s => g s v w) (-2 * g t (A t v) w) J t)
    (hself : ∀ t ∈ J, ∀ v, g t (A t v) v = g t v (A t v))
    {Z : ℝ → V} (hZ : ∀ t ∈ J, HasDerivWithinAt Z (A t (Z t)) J t) :
    ∀ t ∈ J, g t (Z t) (Z t) = g t₀ (Z t₀) (Z t₀) := by
  have hzero : ∀ t ∈ J, HasDerivWithinAt (fun s => g s (Z s) (Z s)) 0 J t := by
    intro t ht
    let L : V →L[ℝ] V →L[ℝ] ℝ := (-2 : ℝ) • (g t).comp (A t)
    have hg : HasDerivWithinAt (fun s => g s) L J t := by
      apply hasDerivWithinAt_clm_apply.mpr
      intro v
      apply hasDerivWithinAt_clm_apply.mpr
      intro w
      simpa only [L, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        using hderiv t ht v w
    have hgZ : HasDerivWithinAt (fun s => g s (Z s))
        (L (Z t) + g t (A t (Z t))) J t :=
      hg.clm_apply (hZ t ht)
    have henergy : HasDerivWithinAt (fun s => g s (Z s) (Z s))
        ((L (Z t) + g t (A t (Z t))) (Z t) + g t (Z t) (A t (Z t))) J t :=
      hgZ.clm_apply (hZ t ht)
    convert henergy using 1
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply, add_apply, smul_eq_mul]
    rw [hself t ht (Z t)]
    ring
  intro t ht
  have hconv : Convex ℝ J := hJ.convex
  have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hzero
    (fun r hr => by simp : ∀ r ∈ J, ‖(0 : ℝ)‖ ≤ (0 : ℝ)) hconv ht₀ ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hbound))

theorem eqOn_of_hasDerivWithinAt_selfAdjoint
    {g : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {A : ℝ → V →L[ℝ] V} {J : Set ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hpos : ∀ t ∈ J, ∀ v, v ≠ 0 → 0 < g t v v)
    (hderiv : ∀ t ∈ J, ∀ v w,
      HasDerivWithinAt (fun s => g s v w) (-2 * g t (A t v) w) J t)
    (hself : ∀ t ∈ J, ∀ v, g t (A t v) v = g t v (A t v))
    {Z W : ℝ → V} (hZ : ∀ t ∈ J, HasDerivWithinAt Z (A t (Z t)) J t)
    (hW : ∀ t ∈ J, HasDerivWithinAt W (A t (W t)) J t)
    (h₀ : Z t₀ = W t₀) : EqOn Z W J := by
  let Y := fun s => Z s - W s
  have hY : ∀ s ∈ J, HasDerivWithinAt Y (A s (Y s)) J s := by
    intro s hs
    exact ((hZ s hs).sub (hW s hs)).congr_deriv (map_sub (A s) (Z s) (W s)).symm
  have hY₀ : Y t₀ = 0 := sub_eq_zero.mpr h₀
  intro t ht
  have he := inner_eq_initial_of_hasDerivWithinAt_selfAdjoint hJ ht₀ hderiv hself hY t ht
  rw [hY₀] at he
  simp only [map_zero] at he
  have hYt : Y t = 0 := by
    by_contra hne
    exact (ne_of_gt (hpos t ht (Y t) hne)) he
  exact sub_eq_zero.mp hYt

omit [FiniteDimensional ℝ V] in
theorem const_and_inner_eq_of_hasDerivWithinAt_eq_zero
    {g : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {A : ℝ → V →L[ℝ] V} {J : Set ℝ}
    (hJ : J.OrdConnected)
    (hderiv : ∀ t ∈ J, ∀ v w,
      HasDerivWithinAt (fun s => g s v w) (-2 * g t (A t v) w) J t)
    {Z : ℝ → V} (hZ : ∀ t ∈ J, HasDerivWithinAt Z (A t (Z t)) J t)
    (hzero : ∀ t ∈ J, A t (Z t) = 0) :
    (∀ s ∈ J, ∀ t ∈ J, Z s = Z t) ∧
      (∀ s ∈ J, ∀ t ∈ J, ∀ w, g s (Z s) w = g t (Z t) w) := by
  have hconv : Convex ℝ J := hJ.convex
  have hzeroZ : ∀ t ∈ J, HasDerivWithinAt Z 0 J t := by
    intro t ht
    exact (hZ t ht).congr_deriv (hzero t ht)
  have hconst : ∀ s ∈ J, ∀ t ∈ J, Z s = Z t := by
    intro s hs t ht
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hzeroZ
      (fun r hr => by simp : ∀ r ∈ J, ‖(0 : V)‖ ≤ (0 : ℝ)) hconv hs ht
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hle))).symm
  have hinner : ∀ s ∈ J, ∀ t ∈ J, ∀ w, g s (Z s) w = g t (Z t) w := by
    intro s hs t ht w
    let F : ℝ → ℝ := fun r => g r (Z t) w
    have hF : ∀ r ∈ J, HasDerivWithinAt F 0 J r := by
      intro r hr
      have hZrt : Z r = Z t := hconst r hr t ht
      have hAz : A r (Z t) = 0 := by
        rw [← hZrt]
        exact hzero r hr
      simpa only [F, hAz, map_zero, zero_apply, mul_zero] using hderiv r hr (Z t) w
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF
      (fun r hr => by simp : ∀ r ∈ J, ‖(0 : ℝ)‖ ≤ (0 : ℝ)) hconv ht hs
    have hFt : F s = F t :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hle))
    calc
      g s (Z s) w = g s (Z t) w := by rw [hconst s hs t ht]
      _ = g t (Z t) w := hFt
  exact ⟨hconst, hinner⟩

end DifferentialGeometry.Analysis.ODE
