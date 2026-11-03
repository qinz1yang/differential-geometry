module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

attribute [local instance] Classical.propDecidable

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

noncomputable def dualNormSq (g : LinearMap.BilinForm ℝ V) (xi : V →ₗ[ℝ] ℝ) : ℝ :=
  if h : g.Nondegenerate then
    g ((LinearMap.BilinForm.toDual g h).symm xi) ((LinearMap.BilinForm.toDual g h).symm xi)
  else 0

theorem dualNormSq_eq_of_forall_apply_eq {g : LinearMap.BilinForm ℝ V}
    (hg : g.Nondegenerate) {w : V} {xi : V →ₗ[ℝ] ℝ}
    (hw : ∀ v, g w v = xi v) :
    dualNormSq g xi = g w w := by
  have hw' : (LinearMap.BilinForm.toDual g hg).symm xi = w := by
    apply (LinearMap.BilinForm.toDual g hg).injective
    rw [LinearEquiv.apply_symm_apply]
    ext v
    rw [LinearMap.BilinForm.toDual_def]
    exact (hw v).symm
  rw [dualNormSq, dite_eq_left hg, hw']

omit [FiniteDimensional ℝ V] in
theorem nondegenerate_of_symm_of_pos {g : LinearMap.BilinForm ℝ V}
    (hgsymm : ∀ x y, g x y = g y x) (hg : ∀ v, v ≠ 0 → 0 < g v v) :
    g.Nondegenerate := by
  have hs : ∀ x, 0 ≤ g x x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact (hg x hx).le
  exact (LinearMap.BilinForm.nondegenerate_iff' g hs ⟨hgsymm⟩).2 hg

theorem dualNormSq_nonneg {g : LinearMap.BilinForm ℝ V}
    (hg : ∀ v, v ≠ 0 → 0 < g v v) (xi : V →ₗ[ℝ] ℝ) :
    0 ≤ dualNormSq g xi := by
  by_cases hgN : g.Nondegenerate
  · let w : V := (LinearMap.BilinForm.toDual g hgN).symm xi
    have hw : ∀ v, g w v = xi v := by
      intro v
      have h := congrArg (fun L : V →ₗ[ℝ] ℝ => L v)
        ((LinearMap.BilinForm.toDual g hgN).apply_symm_apply xi)
      simpa only [LinearMap.BilinForm.toDual_def] using h
    rw [dualNormSq_eq_of_forall_apply_eq hgN hw]
    by_cases hw0 : w = 0
    · simp [hw0]
    · exact (hg w hw0).le
  · simp only [dualNormSq, dite_eq_right hgN, le_refl]

theorem dualNormSq_le_of_forall_apply_self_le {g h : LinearMap.BilinForm ℝ V}
    (hgsymm : ∀ x y, g x y = g y x)
    (hhsymm : ∀ x y, h x y = h y x)
    (hg : ∀ v, v ≠ 0 → 0 < g v v)
    (hh : ∀ v, v ≠ 0 → 0 < h v v)
    {C : ℝ} (hle : ∀ v, g v v ≤ C * h v v) (xi : V →ₗ[ℝ] ℝ) :
    dualNormSq h xi ≤ C * dualNormSq g xi := by
  have hgN : g.Nondegenerate := nondegenerate_of_symm_of_pos hgsymm hg
  have hhN : h.Nondegenerate := nondegenerate_of_symm_of_pos hhsymm hh
  let w : V := (LinearMap.BilinForm.toDual g hgN).symm xi
  let u : V := (LinearMap.BilinForm.toDual h hhN).symm xi
  have hw : ∀ v, g w v = xi v := by
    intro v
    have h := congrArg (fun L : V →ₗ[ℝ] ℝ => L v)
      ((LinearMap.BilinForm.toDual g hgN).apply_symm_apply xi)
    simpa only [LinearMap.BilinForm.toDual_def] using h
  have hu : ∀ v, h u v = xi v := by
    intro v
    have h := congrArg (fun L : V →ₗ[ℝ] ℝ => L v)
      ((LinearMap.BilinForm.toDual h hhN).apply_symm_apply xi)
    simpa only [LinearMap.BilinForm.toDual_def] using h
  let p : ℝ := g w w
  let q : ℝ := h u u
  have hp0 : 0 ≤ p := by
    dsimp only [p]
    by_cases hw0 : w = 0
    · simp [hw0]
    · exact (hg w hw0).le
  have hq0 : 0 ≤ q := by
    dsimp only [q]
    by_cases hu0 : u = 0
    · simp [hu0]
    · exact (hh u hu0).le
  have hq_eq : q = g w u := by
    dsimp only [q]
    rw [hu u, hw u]
  have hg_nonneg : ∀ x, 0 ≤ g x x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact (hg x hx).le
  have hcs : (g w u) ^ 2 ≤ g w w * g u u :=
    LinearMap.BilinForm.apply_sq_le_of_symm g hg_nonneg ⟨hgsymm⟩ w u
  have hgu : g u u ≤ C * q := by
    simpa only [q] using hle u
  have hq2 : q ^ 2 ≤ p * (C * q) := by
    calc
      q ^ 2 = (g w u) ^ 2 := by rw [hq_eq]
      _ ≤ g w w * g u u := hcs
      _ = p * g u u := by rw [show p = g w w from rfl]
      _ ≤ p * (C * q) := mul_le_mul_of_nonneg_left hgu hp0
  by_cases hqzero : q = 0
  · have hu0 : u = 0 := by
      by_contra hu_ne
      have hpos := hh u hu_ne
      change 0 < q at hpos
      rw [hqzero] at hpos
      exact (lt_irrefl 0) hpos
    have hxi : xi = 0 := by
      ext v
      rw [← hu v, hu0]
      simp
    have hpzero : p = 0 := by
      dsimp only [p]
      simpa [hxi] using hw w
    rw [dualNormSq_eq_of_forall_apply_eq hgN hw,
      dualNormSq_eq_of_forall_apply_eq hhN hu]
    change q ≤ C * p
    rw [hqzero, hpzero, mul_zero]
  · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqzero)
    have hdiv : q ≤ p * C := by
      have h' : q * q ≤ (p * C) * q := by nlinarith
      exact le_of_mul_le_mul_right h' hqpos
    rw [dualNormSq_eq_of_forall_apply_eq hgN hw,
      dualNormSq_eq_of_forall_apply_eq hhN hu]
    change q ≤ C * p
    simpa only [mul_comm] using hdiv

theorem abs_dualNormSq_sub_le (g h : LinearMap.BilinForm ℝ V)
    (hgsymm : ∀ x y, g x y = g y x)
    (hhsymm : ∀ x y, h x y = h y x)
    (hg : ∀ v, v ≠ 0 → 0 < g v v)
    (hh : ∀ v, v ≠ 0 → 0 < h v v)
    {delta : ℝ} (h0 : 0 ≤ delta) (h1 : delta < 1)
    (hgh : ∀ v, (1 - delta) * g v v ≤ h v v ∧ h v v ≤ (1 + delta) * g v v)
    (xi : V →ₗ[ℝ] ℝ) :
    |dualNormSq h xi - dualNormSq g xi| ≤
      delta / (1 - delta) * dualNormSq g xi := by
  have hd : 0 < 1 - delta := by linarith
  have hd' : 0 < 1 + delta := by linarith
  have hlow : ∀ v, g v v ≤ (1 - delta)⁻¹ * h v v := by
    intro v
    exact (le_inv_mul_iff₀ hd).2 (hgh v).1
  have h1' : dualNormSq h xi ≤ (1 - delta)⁻¹ * dualNormSq g xi :=
    dualNormSq_le_of_forall_apply_self_le hgsymm hhsymm hg hh hlow xi
  have h2' : dualNormSq g xi ≤ (1 + delta) * dualNormSq h xi :=
    dualNormSq_le_of_forall_apply_self_le hhsymm hgsymm hh hg
      (fun v => (hgh v).2) xi
  let p : ℝ := dualNormSq g xi
  let q : ℝ := dualNormSq h xi
  have hp0 : 0 ≤ p := dualNormSq_nonneg hg xi
  have hq0 : 0 ≤ q := dualNormSq_nonneg hh xi
  have hupper : q ≤ p / (1 - delta) := by
    have h := h1'
    rw [inv_mul_eq_div] at h
    exact h
  have hlower : p / (1 + delta) ≤ q := by
    rw [div_le_iff₀ hd']
    simpa only [mul_comm] using h2'
  have hmain : |q - p| ≤ delta * p / (1 - delta) := by
    rw [abs_le]
    constructor
    · have hstep : p / (1 + delta) - p ≤ q - p := by linarith
      have hfrac : -(delta * p / (1 - delta)) ≤ p / (1 + delta) - p := by
        rw [show p / (1 + delta) - p = -(delta * p) / (1 + delta) by
          field_simp
          ring]
        have hle : (delta * p) / (1 + delta) ≤ (delta * p) / (1 - delta) :=
          div_le_div_of_nonneg_left (mul_nonneg h0 hp0) hd (by linarith)
        have hle' : -(delta * p / (1 - delta)) ≤ -(delta * p / (1 + delta)) :=
          neg_le_neg hle
        simpa only [neg_div] using hle'
      linarith
    · have hstep : q - p ≤ p / (1 - delta) - p := by linarith
      have hfrac : p / (1 - delta) - p = delta * p / (1 - delta) := by
        field_simp
        ring
      linarith
  change |q - p| ≤ delta / (1 - delta) * p
  convert hmain using 1
  ring

end DifferentialGeometry.Analysis.InnerProductSpace
