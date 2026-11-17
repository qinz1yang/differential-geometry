module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic
public import DifferentialGeometry.Analysis.FiniteDimensional.Rank

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.LinearAlgebra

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

theorem surjective_pair_of_comp {V B : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup B]
    [Module ℝ B] (hB : Module.finrank ℝ B = 1) (L₁ : V →ₗ[ℝ] B) (L₂ : V →ₗ[ℝ] ℝ)
    (u : B →ₗ[ℝ] ℝ) (h : ∀ r s : ℝ, ∃ v, u (L₁ v) = r ∧ L₂ v = s) :
    Function.Surjective (fun v => (L₁ v, L₂ v)) := by
  have hu : u ≠ 0 := by
    obtain ⟨v, hv, -⟩ := h 1 0
    intro h0
    rw [h0] at hv
    simp only [LinearMap.zero_apply] at hv
    exact zero_ne_one hv
  have hu_inj : Function.Injective u := by
    obtain ⟨b₀, hb₀⟩ : ∃ b, u b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hu (LinearMap.ext hcon)
    have hb₀' : b₀ ≠ 0 := fun h0 => hb₀ (by rw [h0, map_zero])
    intro x y hxy
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' b₀ hb₀').mp hB x
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' b₀ hb₀').mp hB y
    have hx : u x = a * u b₀ := by rw [← ha, map_smul, smul_eq_mul]
    have hy : u y = c * u b₀ := by rw [← hc, map_smul, smul_eq_mul]
    have hac : a = c := by
      have hmul : u b₀ * a = u b₀ * c := by
        rw [mul_comm (u b₀) a, mul_comm (u b₀) c]
        rw [← hx, ← hy, hxy]
      exact (mul_right_inj' hb₀).mp hmul
    rw [← ha, ← hc, hac]
  have hsurj : Function.Surjective fun v => (u (L₁ v), L₂ v) := by
    rintro ⟨r, s⟩
    obtain ⟨v, hv1, hv2⟩ := h r s
    exact ⟨v, Prod.ext hv1 hv2⟩
  exact DifferentialGeometry.Analysis.surjective_prod_of_injective_comp_prod L₁ L₂ u hu_inj hsurj

theorem surjective_of_comp_functional {V B : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup B] [Module ℝ B] (hB : Module.finrank ℝ B = 1) (L : V →ₗ[ℝ] B)
    (u : B →ₗ[ℝ] ℝ) (h : ∀ r : ℝ, ∃ v, u (L v) = r) : Function.Surjective L := by
  obtain ⟨v₀, hv₀⟩ := h 1
  have hb₀ : L v₀ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hv₀
    exact zero_ne_one hv₀
  intro b
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (L v₀) hb₀).mp hB b
  refine ⟨a • v₀, ?_⟩
  rw [map_smul]
  exact ha

end DifferentialGeometry.Analysis.LinearAlgebra
