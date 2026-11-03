module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false

open scoped Matrix

noncomputable section

theorem crossProduct_ker_eq_span {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    (crossProduct a).ker = Submodule.span ℝ {a} := by
  apply le_antisymm
  · intro x hx
    have hax : a ⨯₃ x = 0 := LinearMap.mem_ker.mp hx
    have hxa : x ⨯₃ a = 0 := by
      rw [← cross_anticomm]
      simp [hax]
    have htriple := cross_cross_eq_smul_sub_smul a x a
    have hzero : (a ⬝ᵥ a) • x - (x ⬝ᵥ a) • a = 0 := by
      simpa [hax, hxa] using htriple.symm
    have hEq : (a ⬝ᵥ a) • x = (x ⬝ᵥ a) • a := sub_eq_zero.mp hzero
    have haa : a ⬝ᵥ a ≠ 0 := by
      intro haa
      exact ha (dotProduct_self_eq_zero.mp haa)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(a ⬝ᵥ a)⁻¹ * (x ⬝ᵥ a), ?_⟩
    have hscaled : x = (a ⬝ᵥ a)⁻¹ • ((x ⬝ᵥ a) • a) := by
      calc
        x = (a ⬝ᵥ a)⁻¹ • ((a ⬝ᵥ a) • x) := (inv_smul_smul₀ haa x).symm
        _ = (a ⬝ᵥ a)⁻¹ • ((x ⬝ᵥ a) • a) := by rw [hEq]
    simpa [smul_smul, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hscaled.symm
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (by
      simp [cross_self]))

theorem crossProduct_ker_finrank {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    Module.finrank ℝ (crossProduct a).ker = 1 := by
  rw [crossProduct_ker_eq_span ha, finrank_span_singleton]
  exact ha

theorem crossProduct_range_finrank {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    Module.finrank ℝ (crossProduct a).range = 2 := by
  have hdim := (crossProduct a).finrank_range_add_finrank_ker
  rw [crossProduct_ker_finrank ha] at hdim
  have hsource : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
    simp
  rw [hsource] at hdim
  omega

theorem dotProductBilin_ker_finrank {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (dotProductBilin ℝ ℝ a)) = 2 := by
  have haa : a ⬝ᵥ a ≠ 0 := by
    intro haa
    exact ha (dotProduct_self_eq_zero.mp haa)
  have hrange : LinearMap.range (dotProductBilin ℝ ℝ a) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro c
    refine ⟨(c * (a ⬝ᵥ a)⁻¹) • a, ?_⟩
    change a ⬝ᵥ ((c * (a ⬝ᵥ a)⁻¹) • a) = c
    rw [dotProduct_smul]
    simp [smul_eq_mul, haa]
  have hdim := (dotProductBilin ℝ ℝ a).finrank_range_add_finrank_ker
  rw [hrange] at hdim
  have hsource : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
    simp
  rw [hsource] at hdim
  simp at hdim
  omega

theorem crossProduct_range_eq_dotProduct_ker {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    (crossProduct a).range = LinearMap.ker (dotProductBilin ℝ ℝ a) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (by
      change a ⬝ᵥ (a ⨯₃ x) = 0
      exact dot_self_cross a x)
  · rw [crossProduct_range_finrank ha, dotProductBilin_ker_finrank ha]
