module

public import DifferentialGeometry.Topology.Homology.LiftedSphere

@[expose] public section

noncomputable section

universe u

namespace DifferentialGeometry.Topology

theorem isGenerator_iff_exists_isUnit {M : Type*} [AddCommGroup M] [Module ℤ M]
    (e : M ≃ₗ[ℤ] ℤ) (c : M) :
    (∀ x : M, ∃ k : ℤ, x = k • c) ↔ IsUnit (e c) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h (e.symm 1)
    have hk' : e c * k = 1 := by
      have h2 := congrArg e hk
      rw [LinearEquiv.apply_symm_apply, map_zsmul, smul_eq_mul] at h2
      rw [mul_comm]
      exact h2.symm
    exact Int.isUnit_iff.mpr (Int.eq_one_or_neg_one_of_mul_eq_one hk')
  · intro h x
    obtain ⟨u, hu⟩ := h
    refine ⟨e x * ((u⁻¹ : ℤˣ) : ℤ), ?_⟩
    apply e.injective
    rw [map_zsmul, smul_eq_mul, ← hu, mul_assoc, Units.inv_mul, mul_one]

theorem bijective_zsmul_iff_forall_exists_zsmul {M : Type*} [AddCommGroup M] [Module ℤ M]
    (e : M ≃ₗ[ℤ] ℤ) (c : M) :
    Function.Bijective (fun z : ℤ => z • c) ↔ ∀ x : M, ∃ k : ℤ, x = k • c := by
  constructor
  · intro h x
    obtain ⟨k, hk⟩ := h.surjective x
    exact ⟨k, hk.symm⟩
  · intro h
    have hu : IsUnit (e c) := (isGenerator_iff_exists_isUnit e c).mp h
    obtain ⟨u, hu'⟩ := hu
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h2 : (a : ℤ) * (u : ℤ) = (b : ℤ) * (u : ℤ) := by
        have h3 := congrArg e hab
        rw [map_zsmul, map_zsmul, ← hu', smul_eq_mul, smul_eq_mul] at h3
        exact h3
      exact mul_right_cancel₀ (Units.ne_zero u) h2
    · intro x
      obtain ⟨k, hk⟩ := h x
      exact ⟨k, hk.symm⟩

theorem isGenerator_iff_exists_surjective_functional {M : Type*} [AddCommGroup M] [Module ℤ M]
    (e : M ≃ₗ[ℤ] ℤ) (c : M) :
    (∀ x : M, ∃ k : ℤ, x = k • c) ↔
      ∃ φ : M →ₗ[ℤ] ℤ, Function.Surjective φ ∧ φ c = 1 := by
  constructor
  · intro h
    have hu : IsUnit (e c) := (isGenerator_iff_exists_isUnit e c).mp h
    rcases Int.isUnit_iff.mp hu with h1 | h1
    · exact ⟨e.toLinearMap, fun y => ⟨e.symm y, e.apply_symm_apply y⟩, h1⟩
    · refine ⟨-e.toLinearMap, fun y => ⟨e.symm (-y), ?_⟩, ?_⟩
      · simp only [LinearMap.neg_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply, neg_neg]
      · simp only [LinearMap.neg_apply, LinearEquiv.coe_toLinearMap, h1]
        norm_num
  · rintro ⟨φ, -, hc⟩
    apply (isGenerator_iff_exists_isUnit e c).mpr
    set ψ : ℤ →ₗ[ℤ] ℤ := φ.comp e.symm.toLinearMap
    have hval : ∀ x : ℤ, ψ x = x * ψ 1 := by
      intro x
      have hx : x = x • (1 : ℤ) := (mul_one x).symm
      rw [hx, map_zsmul, smul_eq_mul, smul_eq_mul, mul_one]
    have h2 : ψ (e c) = 1 := by
      rw [← hc]
      simp [ψ]
    have h3 : e c * ψ 1 = 1 := by
      rw [← hval (e c)]
      exact h2
    exact isUnit_iff_exists_inv.mpr ⟨ψ 1, h3⟩

def IsSphereHomologyGenerator (n : ℕ)
    (c : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n)) : Prop :=
  ∃ e : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n) ≃ₗ[ℤ] ℤ, e c = 1

theorem integralLiftedSphereGenerator_isGenerator (n : ℕ) :
    IsSphereHomologyGenerator n (integralLiftedSphereGenerator.{u} n) :=
  ⟨integralLiftedSphereTopEquiv n, integralLiftedSphereGenerator_coordinate n⟩

theorem IsSphereHomologyGenerator.ne_zero (n : ℕ)
    {c : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n)}
    (h : IsSphereHomologyGenerator n c) : c ≠ 0 := by
  obtain ⟨e, he⟩ := h
  intro hc
  rw [hc, map_zero] at he
  exact zero_ne_one he

theorem isSphereHomologyGenerator_iff_forall_exists_zsmul (n : ℕ)
    (c : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n)) :
    IsSphereHomologyGenerator n c ↔
      ∀ x : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n),
        ∃ k : ℤ, x = k • c := by
  constructor
  · rintro ⟨e, he⟩ x
    exact (isGenerator_iff_exists_isUnit e c).mpr (by rw [he]; exact isUnit_one) x
  · intro h
    have hu : IsUnit ((integralLiftedSphereTopEquiv n) c) :=
      (isGenerator_iff_exists_isUnit (integralLiftedSphereTopEquiv n) c).mp h
    rcases Int.isUnit_iff.mp hu with h1 | h1
    · exact ⟨integralLiftedSphereTopEquiv n, h1⟩
    · exact ⟨(integralLiftedSphereTopEquiv n).trans (LinearEquiv.neg ℤ), by
        rw [LinearEquiv.trans_apply, h1]
        simp⟩

theorem IsSphereHomologyGenerator.eq_or_eq_neg (n : ℕ)
    {c g : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n)}
    (hc : IsSphereHomologyGenerator n c) (hg : IsSphereHomologyGenerator n g) :
    c = g ∨ c = -g := by
  have hcU : IsUnit ((integralLiftedSphereTopEquiv n) c) :=
    (isGenerator_iff_exists_isUnit (integralLiftedSphereTopEquiv n) c).mp
      ((isSphereHomologyGenerator_iff_forall_exists_zsmul n c).mp hc)
  have hgU : IsUnit ((integralLiftedSphereTopEquiv n) g) :=
    (isGenerator_iff_exists_isUnit (integralLiftedSphereTopEquiv n) g).mp
      ((isSphereHomologyGenerator_iff_forall_exists_zsmul n g).mp hg)
  have hc_eq : c = ((integralLiftedSphereTopEquiv n) c *
      (integralLiftedSphereTopEquiv n) g) • g := by
    apply (integralLiftedSphereTopEquiv n).injective
    rw [map_zsmul, smul_eq_mul]
    rcases Int.isUnit_iff.mp hgU with h | h <;> rw [h] <;> ring
  have hkU : IsUnit ((integralLiftedSphereTopEquiv n) c *
      (integralLiftedSphereTopEquiv n) g) := hcU.mul hgU
  rcases Int.isUnit_iff.mp hkU with h | h
  · left
    rw [hc_eq, h, one_smul]
  · right
    rw [hc_eq, h]
    simp

theorem isSphereHomologyGenerator_iff_eq_or_eq_neg_integralLiftedSphereGenerator (n : ℕ)
    (c : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n)) :
    IsSphereHomologyGenerator n c ↔
      c = integralLiftedSphereGenerator.{u} n ∨ c = -integralLiftedSphereGenerator.{u} n := by
  constructor
  · intro hc
    exact IsSphereHomologyGenerator.eq_or_eq_neg n hc
      (integralLiftedSphereGenerator_isGenerator n)
  · rintro (rfl | h)
    · exact integralLiftedSphereGenerator_isGenerator n
    · rw [h]
      exact ⟨(integralLiftedSphereTopEquiv n).trans (LinearEquiv.neg ℤ), by
        simp [integralLiftedSphereGenerator_coordinate]⟩

theorem isSphereHomologyGenerator_iff_exists_surjective_functional (n : ℕ)
    (c : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n)) :
    IsSphereHomologyGenerator n c ↔
      ∃ φ : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n) →ₗ[ℤ] ℤ,
        Function.Surjective φ ∧ φ c = 1 := by
  constructor
  · rintro ⟨e, he⟩
    exact (isGenerator_iff_exists_surjective_functional e c).mp
      ((isGenerator_iff_exists_isUnit e c).mpr (by rw [he]; exact isUnit_one))
  · intro h
    exact (isSphereHomologyGenerator_iff_forall_exists_zsmul n c).mpr
      ((isGenerator_iff_exists_surjective_functional (integralLiftedSphereTopEquiv n) c).mpr h)

end DifferentialGeometry.Topology
