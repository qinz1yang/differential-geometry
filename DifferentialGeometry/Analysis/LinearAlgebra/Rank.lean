module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

variable {V H E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup H]
  [Module ℝ H] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

protected theorem surjective_of_rank_le (B : V →ₗ[ℝ] H) (Q : H →ₗ[ℝ] H) (Tm : Submodule ℝ H)
    [FiniteDimensional ℝ Tm] (hQ : LinearMap.range Q ≤ Tm) (κ : H →ₗ[ℝ] E)
    (hκ : Set.InjOn κ Tm) (hdim : Module.finrank ℝ Tm = Module.finrank ℝ E)
    (hrank : Module.finrank ℝ E ≤ Module.finrank ℝ (LinearMap.range (Q ∘ₗ B))) :
    Function.Surjective (κ ∘ₗ Q ∘ₗ B) := by
  have hle : LinearMap.range (Q ∘ₗ B) ≤ Tm := (LinearMap.range_comp_le_range _ _).trans hQ
  have heq : LinearMap.range (Q ∘ₗ B) = Tm :=
    Submodule.eq_of_le_of_finrank_le hle (hdim.le.trans hrank)
  have hinj : Function.Injective (κ.domRestrict Tm) := fun a b hab =>
    Subtype.ext (hκ a.2 b.2 hab)
  have hsurj : Function.Surjective (κ.domRestrict Tm) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  intro y
  obtain ⟨t, ht⟩ := hsurj y
  have htm : (t : H) ∈ LinearMap.range (Q ∘ₗ B) := by
    rw [heq]
    exact t.2
  obtain ⟨v, hv⟩ := htm
  refine ⟨v, ?_⟩
  rw [LinearMap.comp_apply, hv]
  exact ht

theorem surjective_prod_of_finrank_range_prod_eq_two
    {U X Y : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (L1 : U →ₗ[ℝ] X) (L2 : U →ₗ[ℝ] ℝ) (M : X →ₗ[ℝ] Y) (hX : Module.finrank ℝ X = 1)
    (h : Module.finrank ℝ (LinearMap.range (LinearMap.prod (M.comp L1) L2)) = 2) :
    Function.Surjective fun v => (L1 v, L2 v) := by
  have hcomp : LinearMap.prod (M.comp L1) L2 = (LinearMap.prodMap M LinearMap.id).comp
      (LinearMap.prod L1 L2) := by
    ext v <;> simp
  rw [hcomp, LinearMap.range_comp] at h
  have h1 := Submodule.finrank_map_le (LinearMap.prodMap M (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    (LinearMap.range (LinearMap.prod L1 L2))
  have h2 := Submodule.finrank_le (LinearMap.range (LinearMap.prod L1 L2))
  rw [Module.finrank_prod, hX, Module.finrank_self] at h2
  have h3 : LinearMap.range (LinearMap.prod L1 L2) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_prod, hX, Module.finrank_self]
      omega)
  intro p
  have : p ∈ LinearMap.range (LinearMap.prod L1 L2) := by rw [h3]; trivial
  obtain ⟨v, hv⟩ := this
  exact ⟨v, hv⟩

variable {V H : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup H] [Module ℝ H]

theorem finrank_range_prod_eq_two_of_surjective_comp
    (L : V →ₗ[ℝ] H) (ℓ : V →ₗ[ℝ] ℝ) (μ' : H →ₗ[ℝ] ℝ)
    (h1 : Module.finrank ℝ (LinearMap.range L) = 1)
    (hs : Function.Surjective fun v => (μ' (L v), ℓ v)) :
    Module.finrank ℝ (LinearMap.range (L.prod ℓ)) = 2 := by
  have hfin1 : Module.Finite ℝ (LinearMap.range L) := Module.finite_of_finrank_pos (by omega)
  have hmem : ∀ x : LinearMap.range (L.prod ℓ), x.1.1 ∈ LinearMap.range L := by
    rintro ⟨_, v, rfl⟩
    exact ⟨v, rfl⟩
  let f : LinearMap.range (L.prod ℓ) →ₗ[ℝ] (LinearMap.range L) × ℝ :=
    (LinearMap.codRestrict (LinearMap.range L)
      (LinearMap.fst ℝ H ℝ ∘ₗ (LinearMap.range (L.prod ℓ)).subtype) hmem).prod
      (LinearMap.snd ℝ H ℝ ∘ₗ (LinearMap.range (L.prod ℓ)).subtype)
  have hf : Function.Injective f := by
    intro x y hxy
    have h1' := congrArg (fun z : (LinearMap.range L) × ℝ => z.1.1) hxy
    have h2' := congrArg (fun z : (LinearMap.range L) × ℝ => z.2) hxy
    exact Subtype.ext (Prod.ext h1' h2')
  have hle : Module.finrank ℝ (LinearMap.range (L.prod ℓ)) ≤ 2 := by
    have := LinearMap.finrank_le_finrank_of_injective hf
    rw [Module.finrank_prod, h1, Module.finrank_self] at this
    exact this
  have hfin : Module.Finite ℝ (LinearMap.range (L.prod ℓ)) := Module.Finite.of_injective f hf
  let Φ : H × ℝ →ₗ[ℝ] ℝ × ℝ := μ'.prodMap LinearMap.id
  let f2 : LinearMap.range (L.prod ℓ) →ₗ[ℝ] ℝ × ℝ := Φ ∘ₗ (LinearMap.range (L.prod ℓ)).subtype
  have hf2 : LinearMap.range f2 = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨v, rfl⟩ := hs y
    exact ⟨⟨(L.prod ℓ) v, v, rfl⟩, rfl⟩
  have hge : 2 ≤ Module.finrank ℝ (LinearMap.range (L.prod ℓ)) := by
    have h := LinearMap.finrank_range_le f2
    rw [hf2, finrank_top, Module.finrank_prod, Module.finrank_self] at h
    omega
  omega

theorem surjective_of_apply_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] ℝ) {v : V} (hv : A v ≠ 0) : Function.Surjective A := fun y =>
  ⟨(y / A v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩

end DifferentialGeometry.Analysis
