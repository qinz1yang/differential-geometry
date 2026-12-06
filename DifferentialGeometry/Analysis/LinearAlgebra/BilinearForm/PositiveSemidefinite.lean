module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

section

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem IsPosSemidef.abs_apply_le_mul_self_add_inv_mul_self
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : B.IsPosSemidef) (x y : V) {η : ℝ} (hη : 0 < η) :
    |B x y| ≤ (η * B x x + η⁻¹ * B y y) / 2 := by
  have hp := hB.nonneg (η • x + y)
  have hm := hB.nonneg (η • x - y)
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at hp hm
  rw [show B y x = B x y from hB.eq y x] at hp hm
  apply (mul_le_mul_iff_right₀ hη).mp
  calc
    η * |B x y| ≤ (η ^ 2 * B x x + B y y) / 2 := by
      by_cases hxy : 0 ≤ B x y
      · rw [abs_of_nonneg hxy]
        nlinarith only [hm]
      · rw [abs_of_neg (lt_of_not_ge hxy)]
        nlinarith only [hp]
    _ = η * ((η * B x x + η⁻¹ * B y y) / 2) := by
      field_simp [ne_of_gt hη]

theorem IsPosSemidef.abs_apply_sub_apply_le_energy
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : B.IsPosSemidef) (x₁ x₂ y₁ y₂ : V)
    {η : ℝ} (hη : 0 < η) :
    |B x₁ x₂ - B y₁ y₂| ≤
      η * (B x₁ x₁ + B x₂ x₂) +
        (η⁻¹ + 1) * (B (x₁ - y₁) (x₁ - y₁) + B (x₂ - y₂) (x₂ - y₂)) := by
  have h₁ := hB.abs_apply_le_mul_self_add_inv_mul_self x₁ (x₂ - y₂) hη
  have h₂ := hB.abs_apply_le_mul_self_add_inv_mul_self x₂ (x₁ - y₁) hη
  have h₃ := hB.abs_apply_le_mul_self_add_inv_mul_self (x₁ - y₁) (x₂ - y₂)
    (show (0 : ℝ) < 1 by norm_num)
  have hid : B x₁ x₂ - B y₁ y₂ = B x₁ (x₂ - y₂) + B x₂ (x₁ - y₁) -
      B (x₁ - y₁) (x₂ - y₂) := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [show B x₂ x₁ = B x₁ x₂ from hB.eq x₂ x₁,
      show B x₂ y₁ = B y₁ x₂ from hB.eq x₂ y₁]
    ring
  have : |B x₁ x₂ - B y₁ y₂| ≤
      |B x₁ (x₂ - y₂)| + |B x₂ (x₁ - y₁)| + |B (x₁ - y₁) (x₂ - y₂)| := by
    rw [hid]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  simp only [one_mul, inv_one] at h₃
  have hx₁ := hB.nonneg x₁
  have hx₂ := hB.nonneg x₂
  have hd₁ := hB.nonneg (x₁ - y₁)
  have hd₂ := hB.nonneg (x₂ - y₂)
  have : 0 ≤ η * (B x₁ x₁ + B x₂ x₂) +
      (η⁻¹ + 1) * (B (x₁ - y₁) (x₁ - y₁) + B (x₂ - y₂) (x₂ - y₂)) := by
    positivity
  linarith


theorem BilinForm.apply_eq_zero_of_nonneg_of_self_eq_zero
    {M : Type*} [AddCommGroup M] [Module ℝ M] {B : LinearMap.BilinForm ℝ M}
    (hsym : B.IsSymm) (hpos : ∀ v, 0 ≤ B v v) {v : M} (hv : B v v = 0) (w : M) :
    B v w = 0 := by
  let c : ℝ := B v w
  let q : ℝ := B w w
  have : 0 ≤ q := hpos w
  by_contra hc
  let a : ℝ := -c / (q + 1)
  have hden_pos : 0 < q + 1 := by linarith
  have hden_ne : q + 1 ≠ 0 := ne_of_gt hden_pos
  have := hpos (v + a • w)
  have hnonneg : 0 ≤ 2 * a * c + a * a * q := by
    have hp := hpos (v + a • w)
    simp only [map_add, map_smul, smul_eq_mul] at hp
    change 0 ≤ B v v + a * B w v + a * (B v w + a * B w w) at hp
    rw [hsym.eq w v] at hp
    simp only [hv] at hp
    dsimp [c, q]
    nlinarith
  have hcalc : 2 * a * c + a * a * q =
      - (c * c) * (q + 2) / ((q + 1) * (q + 1)) := by
    subst a
    field_simp [hden_ne]
    ring
  have hc_sq_pos : 0 < c * c := mul_self_pos.mpr hc
  have hq2_pos : 0 < q + 2 := by linarith
  have hden_sq_pos : 0 < (q + 1) * (q + 1) := mul_pos hden_pos hden_pos
  have hneg : -(c * c) * (q + 2) / ((q + 1) * (q + 1)) < 0 := by
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc_sq_pos) hq2_pos)
      hden_sq_pos
  exact not_le_of_gt (by simpa [hcalc] using hneg) hnonneg

private def degenerateCurvatureOperatorFamily (t : ℝ) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := fun i => (if i = 0 then 1 else t) * x i
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    ring

private theorem degenerateCurvatureOperatorFamily_nonneg (t : ℝ) (ht : 0 ≤ t)
    (x : Fin 3 → ℝ) :
    0 ≤ ∑ i, x i * (degenerateCurvatureOperatorFamily t x) i := by
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  simp only [degenerateCurvatureOperatorFamily, LinearMap.coe_mk, AddHom.coe_mk,
    Fin.sum_univ_three, h1, h2, ite_false, ite_true, one_mul]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private theorem degenerateCurvatureOperatorFamily_ker_zero :
    (degenerateCurvatureOperatorFamily 0).ker ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  refine ⟨(fun i : Fin 3 => if i = 0 then (0 : ℝ) else 1), ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    funext i
    by_cases hi : i = 0 <;> simp [degenerateCurvatureOperatorFamily, hi]
  · intro h
    have h1 := congrFun h 1
    simp at h1

private theorem degenerateCurvatureOperatorFamily_ker_one :
    (degenerateCurvatureOperatorFamily 1).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  funext i
  have h := congrFun (LinearMap.mem_ker.mp hx) i
  simpa [degenerateCurvatureOperatorFamily] using h

theorem exists_posSemidefinite_family_with_nonconstant_kernel :
    ∃ A : ℝ → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin 3 → ℝ,
        0 ≤ ∑ i, x i * (A t x) i) ∧
      (A 0).ker ≠ ⊥ ∧ (A 1).ker = ⊥ :=
  ⟨degenerateCurvatureOperatorFamily,
    fun t ht x => degenerateCurvatureOperatorFamily_nonneg t ht.1 x,
    degenerateCurvatureOperatorFamily_ker_zero,
    degenerateCurvatureOperatorFamily_ker_one⟩

theorem exists_posSemidefinite_family_with_constant_kernel :
    ∃ A : ℝ → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin 3 → ℝ,
        0 ≤ ∑ i, x i * (A t x) i) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (A t).ker = (A 0).ker :=
  ⟨fun _ => degenerateCurvatureOperatorFamily 0,
    fun _ _ x => degenerateCurvatureOperatorFamily_nonneg 0 le_rfl x,
    fun _ _ => rfl⟩

end LinearMap

end
