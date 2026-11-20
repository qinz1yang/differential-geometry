module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

open Function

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

theorem surjective_pair_of_linear_maps {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c b : V →ₗ[ℝ] ℝ) {u w : V} (hu : c u ≠ 0) (hw : c w = 0) (hbw : b w ≠ 0) :
    Surjective fun v : V => (c v, b v) := by
  intro ⟨α, β⟩
  refine ⟨(α / c u) • u + ((β - α / c u * b u) / b w) • w, ?_⟩
  simp only [map_add, map_smul, smul_eq_mul, hw, mul_zero, add_zero, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp
    ring

theorem exists_mem_ne_zero_of_finrank_range {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup F] [Module ℝ F] (A : V →ₗ[ℝ] F) (b : V →ₗ[ℝ] ℝ)
    (hV : Module.finrank ℝ V = 3) (P : Submodule ℝ V) (hP : Module.finrank ℝ P = 2)
    (hA : ∀ w ∈ P, A w = 0) (hrk : Module.finrank ℝ (LinearMap.range (A.prod b)) = 2) :
    ∃ w ∈ P, b w ≠ 0 := by
  by_contra h
  have h' : ∀ w ∈ P, b w = 0 := fun w hw => not_not.mp fun hb => h ⟨w, hw, hb⟩
  have hker : P ≤ LinearMap.ker (A.prod b) := fun w hw =>
    LinearMap.mem_ker.mpr (Prod.ext (hA w hw) (h' w hw))
  have h1 := LinearMap.finrank_range_add_finrank_ker (A.prod b)
  have h2 := Submodule.finrank_mono hker
  omega

theorem finrank_range_prod_zero {V F : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : V →L[ℝ] F) :
    Module.finrank ℝ (LinearMap.range ((A.prod (0 : V →L[ℝ] ℝ) : V →L[ℝ] F × ℝ) :
      V →ₗ[ℝ] F × ℝ)) = Module.finrank ℝ (LinearMap.range (A : V →ₗ[ℝ] F)) := by
  have h : ((A.prod (0 : V →L[ℝ] ℝ) : V →L[ℝ] F × ℝ) : V →ₗ[ℝ] F × ℝ) =
      (LinearMap.inl ℝ F ℝ).comp (A : V →ₗ[ℝ] F) := by
    ext v <;> simp
  rw [h, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective (LinearMap.inl ℝ F ℝ) LinearMap.inl_injective
    (LinearMap.range (A : V →ₗ[ℝ] F))).finrank_eq.symm

theorem surjective_const_of_ne_zero {ι V : Type*} [AddCommGroup V] [Module ℝ V] [Subsingleton ι]
    (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) : Surjective fun v : V => fun _ : ι => ℓ v := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, ℓ v₀ ≠ 0 := by
    by_contra h
    exact hℓ (LinearMap.ext fun v => not_not.mp fun hv => h ⟨v, hv⟩)
  intro w
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    refine ⟨(w i₀ / ℓ v₀) • v₀, funext fun i => ?_⟩
    change ℓ ((w i₀ / ℓ v₀) • v₀) = w i
    rw [Subsingleton.elim i i₀, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]
  · exact ⟨0, funext fun i => absurd ⟨i⟩ hι⟩

theorem finrank_euclideanTwo_prod_euclideanOne :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by
  simp

theorem finrank_prod_euclidean_one_eq_euclidean_three : Module.finrank ℝ
      ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  simp [Module.finrank_prod]

theorem finrank_euclidean_three_sub_one :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ ℝ = 2 := by
  rw [finrank_euclideanSpace_fin, Module.finrank_self]

theorem finrank_real_prod_euclideanTwo :
    Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 1 + 1 + Module.finrank ℝ ℝ := by
  simp

theorem exists_family_linearMap_finrank_ne_two_not_constant :
    ∃ A : ℝ → (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
      (∀ t : ℝ, Module.finrank ℝ (A t).range ≠ 2) ∧
        ¬ ∃ q : ℕ, ∀ t : ℝ, Module.finrank ℝ (A t).range = q := by
  let id3 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.id
  have hbot : Module.finrank ℝ (LinearMap.range ((0 : ℝ) • id3)) = 0 := by
    rw [zero_smul ℝ id3, LinearMap.range_zero]
    simp
  have htop : Module.finrank ℝ (LinearMap.range ((1 : ℝ) • id3)) = 3 := by
    rw [one_smul ℝ id3, LinearMap.range_id, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  refine ⟨fun t => t • id3, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · subst ht
      rw [hbot]
      norm_num
    · have hrange : LinearMap.range (t • id3) = ⊤ := by
        refine LinearMap.range_eq_top.mpr fun y => ⟨t⁻¹ • y, ?_⟩
        simp [id3, ht, smul_smul]
      rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      norm_num
  · rintro ⟨q, hq⟩
    have h0 := hq 0
    have h1 := hq 1
    rw [hbot] at h0
    rw [htop] at h1
    omega


namespace ContinuousLinearMap

theorem ne_zero_of_finrank_range {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] (f : E →L[ℝ] F) {k : ℕ}
    (hk : k ≠ 0) (h : Module.finrank ℝ (LinearMap.range (f : E →ₗ[ℝ] F)) = k) : f ≠ 0 := by
  rintro rfl
  have hb : LinearMap.range ((0 : E →L[ℝ] F) : E →ₗ[ℝ] F) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    rfl
  rw [hb, finrank_bot] at h
  exact hk h.symm

end ContinuousLinearMap

end DifferentialGeometry.Analysis
