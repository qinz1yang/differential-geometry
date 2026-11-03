module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Collapse.EdgeDisk

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem ne_zero_of_comp_ne_zero (A : V →ₗ[ℝ] W) (b : W →ₗ[ℝ] ℝ) (h : b ∘ₗ A ≠ 0) : b ≠ 0 := by
  intro hb
  apply h
  rw [hb, LinearMap.zero_comp]

theorem pair_surjective_smul_left (g T : V →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (h : Function.Surjective fun v => (g v, T v)) :
    Function.Surjective fun v => (c * g v, T v) := by
  intro y
  obtain ⟨v, hv⟩ := h (y.1 / c, y.2)
  refine ⟨v, ?_⟩
  simp only [Prod.mk.injEq] at hv
  change (c * g v, T v) = y
  rw [hv.1, hv.2, mul_div_cancel₀ _ hc]

theorem bijective_of_comp_surjective_of_finrank_eq_two [FiniteDimensional ℝ W]
    (hW : Module.finrank ℝ W = 2) (A : V →ₗ[ℝ] W) (L : W →ₗ[ℝ] ℝ × ℝ)
    (h : Function.Surjective (L ∘ₗ A)) : Function.Bijective L := by
  have hsurj : Function.Surjective L := by
    intro y
    obtain ⟨v, hv⟩ := h y
    exact ⟨A v, hv⟩
  have hdim : Module.finrank ℝ W = Module.finrank ℝ (ℝ × ℝ) := by
    rw [hW, Module.finrank_prod, Module.finrank_self]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

theorem corner_base_pair_bijective [FiniteDimensional ℝ W] (hW : Module.finrank ℝ W = 2)
    (A : V →ₗ[ℝ] W) (L : W →ₗ[ℝ] ℝ × ℝ) (h : Function.Surjective (L ∘ₗ A)) {c : ℝ}
    (hc : c ≠ 0) : Function.Bijective fun w => (c * (L w).1, (L w).2) := by
  have hL := bijective_of_comp_surjective_of_finrank_eq_two hW A L h
  let M : W →ₗ[ℝ] ℝ × ℝ :=
    (c • LinearMap.fst ℝ ℝ ℝ ∘ₗ L).prod (LinearMap.snd ℝ ℝ ℝ ∘ₗ L)
  have hM : ∀ w, M w = (c * (L w).1, (L w).2) := fun w => rfl
  have hsurj : Function.Surjective M := by
    have := pair_surjective_smul_left (LinearMap.fst ℝ ℝ ℝ ∘ₗ L) (LinearMap.snd ℝ ℝ ℝ ∘ₗ L) hc
      (by
        intro y
        obtain ⟨w, hw⟩ := hL.2 y
        exact ⟨w, by simp [hw]⟩)
    intro y
    obtain ⟨w, hw⟩ := this y
    exact ⟨w, by rw [hM]; simpa using hw⟩
  have hdim : Module.finrank ℝ W = Module.finrank ℝ (ℝ × ℝ) := by
    rw [hW, Module.finrank_prod, Module.finrank_self]
  have hbij : Function.Bijective M :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩
  have hfun : (fun w => (c * (L w).1, (L w).2)) = ⇑M := funext fun w => (hM w).symm
  rw [hfun]
  exact hbij

end DifferentialGeometry.Geometry.Collapse.EdgeDisk
