import DifferentialGeometry.Geometry.Hyperbolic.Isometry.TranslationLength
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.BoundaryFixedPoint
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Busemann
import DifferentialGeometry.Geometry.Metric.Isometry.Conjugation

noncomputable section

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Hyperboloid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem boundaryHomeomorph_mul_apply (f g : Hyperboloid E ≃ᵢ Hyperboloid E)
    (ξ : Metric.sphere (0 : E) 1) :
    boundaryHomeomorph (f * g) ξ = boundaryHomeomorph f (boundaryHomeomorph g ξ) := by
  change boundaryHomeomorph (g.trans f) ξ = _
  rw [boundaryHomeomorph_trans]
  rfl

private theorem boundaryHomeomorph_pow_fixed
    (f : Hyperboloid E ≃ᵢ Hyperboloid E) (ξ : Metric.sphere (0 : E) 1)
    (hξ : boundaryHomeomorph f ξ = ξ) (n : ℕ) :
    boundaryHomeomorph (f ^ n) ξ = ξ := by
  induction n with
  | zero =>
    change boundaryHomeomorph (IsometryEquiv.refl (Hyperboloid E)) ξ = ξ
    rw [boundaryHomeomorph_refl]
    rfl
  | succ n ih =>
    rw [pow_succ', boundaryHomeomorph_mul_apply, ih, hξ]

private theorem boundary_fixed_of_commute_of_lorentzExtension_time_gt_one
    (f g : Hyperboloid E ≃ᵢ Hyperboloid E) (ξ η : Metric.sphere (0 : E) 1)
    (hne : ξ ≠ η) (hfξ : boundaryHomeomorph f ξ = ξ)
    (hfη : boundaryHomeomorph f η = η) (hgξ : boundaryHomeomorph g ξ = ξ)
    (ha : 1 < (lorentzExtension f (1, (ξ : E))).1) (n : ℕ) (hn : 0 < n)
    (hcomm : Commute (f ^ n) g) : boundaryHomeomorph g η = η := by
  let a := (lorentzExtension f (1, (ξ : E))).1
  have hA : lorentzExtension f (1, (ξ : E)) = a • (1, (ξ : E)) := by
    simpa only [hfξ] using lorentzExtension_sphere_eq_smul_boundaryHomeomorph f ξ
  have htime : (lorentzExtension (f ^ n) (1, (ξ : E))).1 = a ^ n := by
    have h := congrArg Prod.fst (lorentzExtension_pow_apply_of_eigenvector f _ a hA n)
    change (lorentzExtension (f ^ n) (1, (ξ : E))).1 = a ^ n * 1 at h
    simpa only [mul_one] using h
  have hfξn := boundaryHomeomorph_pow_fixed f ξ hfξ n
  have hfηn := boundaryHomeomorph_pow_fixed f η hfη n
  have hfree : ∀ x : Hyperboloid E, (f ^ n) x ≠ x := by
    intro x hx
    have h := abs_log_lorentzExtension_time_le_dist_of_boundary_fixed (f ^ n) ξ hfξn x
    rw [htime, hx, dist_self] at h
    have hp : 0 < Real.log (a ^ n) := Real.log_pos (one_lt_pow₀ ha hn.ne')
    exact (not_le_of_gt (abs_pos.mpr hp.ne')) h
  have hcard := fixedPoints_boundaryHomeomorph_encard_le_two (f ^ n) hfree
  have hpair : ({ξ, η} : Set (Metric.sphere (0 : E) 1)) ⊆
      Function.fixedPoints (boundaryHomeomorph (f ^ n)) := by
    intro ζ hζ
    rcases Set.mem_insert_iff.mp hζ with rfl | hζ
    · exact hfξn
    · rw [Set.mem_singleton_iff.mp hζ]
      exact hfηn
  have heq : ({ξ, η} : Set (Metric.sphere (0 : E) 1)) =
      Function.fixedPoints (boundaryHomeomorph (f ^ n)) :=
    ((Set.finite_singleton η).insert ξ).eq_of_subset_of_encard_le hpair
      (by simpa only [Set.encard_pair hne] using hcard)
  have hfix : boundaryHomeomorph (f ^ n) (boundaryHomeomorph g η) =
      boundaryHomeomorph g η := by
    rw [← boundaryHomeomorph_mul_apply, hcomm.eq, boundaryHomeomorph_mul_apply, hfηn]
  have hmem : boundaryHomeomorph g η ∈ ({ξ, η} : Set (Metric.sphere (0 : E) 1)) := by
    rw [heq]
    exact hfix
  rcases Set.mem_insert_iff.mp hmem with h | h
  · exact (hne ((boundaryHomeomorph g).injective (hgξ.trans h.symm))).elim
  · exact Set.mem_singleton_iff.mp h

private theorem boundary_fixed_of_discrete_of_lorentzExtension_time_gt_one
    [FiniteDimensional ℝ E]
    (Γ : Subgroup (Hyperboloid E ≃ᵢ Hyperboloid E)) [DiscreteTopology Γ]
    (f g : Γ) (ξ η : Metric.sphere (0 : E) 1) (hne : ξ ≠ η)
    (hfξ : boundaryHomeomorph (f : Hyperboloid E ≃ᵢ Hyperboloid E) ξ = ξ)
    (hfη : boundaryHomeomorph (f : Hyperboloid E ≃ᵢ Hyperboloid E) η = η)
    (hgξ : boundaryHomeomorph (g : Hyperboloid E ≃ᵢ Hyperboloid E) ξ = ξ)
    (ha : 1 < (lorentzExtension (f : Hyperboloid E ≃ᵢ Hyperboloid E) (1, (ξ : E))).1) :
    boundaryHomeomorph (g : Hyperboloid E ≃ᵢ Hyperboloid E) η = η := by
  obtain ⟨x, hx⟩ := exists_forall_dist_pow_apply_le_of_boundary_fixed
    (f : Hyperboloid E ≃ᵢ Hyperboloid E) ξ η hne hfξ hfη ha.le
  obtain ⟨n, hn, hcomm⟩ := IsometryEquiv.exists_pos_pow_commute_of_bounded_displacement Γ f g x
    (dist ((g : Hyperboloid E ≃ᵢ Hyperboloid E) x) x)
    (fun n => by simpa only [Subgroup.coe_pow] using hx g hgξ n)
  apply boundary_fixed_of_commute_of_lorentzExtension_time_gt_one
    (f : Hyperboloid E ≃ᵢ Hyperboloid E) g ξ η hne hfξ hfη hgξ ha n hn
  exact congrArg Subtype.val hcomm

theorem boundaryMap_eq_self_of_discrete_of_scale_ne_one
    [FiniteDimensional ℝ E]
    (Γ : Subgroup (Hyperboloid E ≃ᵢ Hyperboloid E)) [DiscreteTopology Γ]
    (f g : Γ) (ξ η : Metric.sphere (0 : E) 1) (hne : ξ ≠ η)
    (hfξ : boundaryHomeomorph (f : Hyperboloid E ≃ᵢ Hyperboloid E) ξ = ξ)
    (hfη : boundaryHomeomorph (f : Hyperboloid E ≃ᵢ Hyperboloid E) η = η)
    (hgξ : boundaryHomeomorph (g : Hyperboloid E ≃ᵢ Hyperboloid E) ξ = ξ)
    (ha : (lorentzExtension (f : Hyperboloid E ≃ᵢ Hyperboloid E) (1, (ξ : E))).1 ≠ 1) :
    boundaryHomeomorph (g : Hyperboloid E ≃ᵢ Hyperboloid E) η = η := by
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · let F : Hyperboloid E ≃ᵢ Hyperboloid E := f
    let a := (lorentzExtension F (1, (ξ : E))).1
    have ha0 : 0 < a := lorentzExtension_sphere_time_pos F ξ
    have hfξi : boundaryHomeomorph (↑(f⁻¹) : Hyperboloid E ≃ᵢ Hyperboloid E) ξ = ξ := by
      change boundaryHomeomorph F.symm ξ = ξ
      rw [← boundaryHomeomorph_symm]
      exact (boundaryHomeomorph F).symm_apply_eq.mpr hfξ.symm
    have hfηi : boundaryHomeomorph (↑(f⁻¹) : Hyperboloid E ≃ᵢ Hyperboloid E) η = η := by
      change boundaryHomeomorph F.symm η = η
      rw [← boundaryHomeomorph_symm]
      exact (boundaryHomeomorph F).symm_apply_eq.mpr hfη.symm
    have hA : lorentzExtension F (1, (ξ : E)) = a • (1, (ξ : E)) := by
      have hfξF : boundaryHomeomorph F ξ = ξ := hfξ
      simpa only [hfξF] using lorentzExtension_sphere_eq_smul_boundaryHomeomorph F ξ
    have hAi : lorentzExtension F.symm (1, (ξ : E)) = a⁻¹ • (1, (ξ : E)) := by
      rw [lorentzExtension_symm]
      apply (lorentzExtension F).injective
      change lorentzExtension F ((lorentzExtension F).symm (1, (ξ : E))) =
        lorentzExtension F (a⁻¹ • (1, (ξ : E)))
      calc
        _ = (1, (ξ : E)) := (lorentzExtension F).toLinearEquiv.apply_symm_apply _
        _ = _ := by rw [map_smul, hA, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul]
    have htime : (lorentzExtension F.symm (1, (ξ : E))).1 = a⁻¹ := by
      have h := congrArg Prod.fst hAi
      change (lorentzExtension F.symm (1, (ξ : E))).1 = a⁻¹ * 1 at h
      simpa only [mul_one] using h
    apply boundary_fixed_of_discrete_of_lorentzExtension_time_gt_one
      Γ f⁻¹ g ξ η hne hfξi hfηi hgξ
    change 1 < (lorentzExtension F.symm (1, (ξ : E))).1
    rw [htime]
    exact (one_lt_inv₀ ha0).mpr hlt
  · exact boundary_fixed_of_discrete_of_lorentzExtension_time_gt_one
      Γ f g ξ η hne hfξ hfη hgξ hgt


end DifferentialGeometry.Geometry.Hyperbolic
