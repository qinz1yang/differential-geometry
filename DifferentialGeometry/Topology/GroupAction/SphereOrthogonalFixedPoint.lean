import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import DifferentialGeometry.Analysis.InnerProductSpace.CylinderDeckAlgebra
import DifferentialGeometry.Topology.GroupAction.OrthogonalSphere

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

local notation "SphereAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : SphereAmbient) 1
local notation "OrthogonalThree" => SphereAmbient ≃ₗᵢ[ℝ] SphereAmbient

private theorem sphereAmbient_finrank_odd : Odd (Module.finrank ℝ SphereAmbient) := by
  rw [finrank_euclideanSpace_fin]
  exact ⟨1, rfl⟩

theorem sphereOrthogonal_exists_nonzero_square_fixed (A : OrthogonalThree) :
    ∃ v : SphereAmbient, v ≠ 0 ∧ A (A v) = v :=
  LinearIsometryEquiv.exists_ne_zero_sq_apply_eq_self_of_odd_finrank
    sphereAmbient_finrank_odd A

theorem sphereOrthogonal_square_has_fixed_point (A : OrthogonalThree) :
    ∃ y : SphereTwo, A (A (y : SphereAmbient)) = (y : SphereAmbient) := by
  obtain ⟨v, hv, hfixed⟩ := sphereOrthogonal_exists_nonzero_square_fixed A
  have hnorm : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := norm_smul_inv_norm hv
  let y : SphereTwo := ⟨(‖v‖⁻¹ : ℝ) • v, by
    simpa only [Metric.mem_sphere, dist_zero_right] using hnorm⟩
  refine ⟨y, ?_⟩
  change A (A ((‖v‖⁻¹ : ℝ) • v)) = (‖v‖⁻¹ : ℝ) • v
  simp only [map_smul, hfixed]

theorem sphereOrthogonal_square_eq_one_of_mem_free_subgroup
    (G : Subgroup OrthogonalThree)
    (hfree : ∀ A : OrthogonalThree, A ∈ G → A ≠ 1 →
      ∀ y : SphereTwo, A (y : SphereAmbient) ≠ (y : SphereAmbient))
    (A : OrthogonalThree) (hA : A ∈ G) : A * A = 1 := by
  by_contra hne
  exact hne (LinearIsometryEquiv.sq_eq_one_of_forall_sq_apply_ne sphereAmbient_finrank_odd A
    (fun y => hfree (A * A) (G.mul_mem hA hA) hne y))

theorem sphereOrthogonal_eq_one_or_neg_of_mem_free_subgroup
    (G : Subgroup OrthogonalThree)
    (hfree : ∀ A : OrthogonalThree, A ∈ G → A ≠ 1 →
      ∀ y : SphereTwo, A (y : SphereAmbient) ≠ (y : SphereAmbient))
    (A : OrthogonalThree) (hA : A ∈ G) :
    A = 1 ∨ A = LinearIsometryEquiv.neg ℝ := by
  classical
  have hnegneg : (LinearIsometryEquiv.neg ℝ : OrthogonalThree) *
      LinearIsometryEquiv.neg ℝ = 1 := by
    ext x
    simp
  let H : Subgroup OrthogonalThree :=
    { carrier := {1, LinearIsometryEquiv.neg ℝ}
      one_mem' := Set.mem_insert_iff.mpr (Or.inl rfl)
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hnegneg]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
        rcases ha with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (inv_eq_of_mul_eq_one_right hnegneg) }
  have hclass := DifferentialGeometry.Topology.orthogonal_free_subgroup_eq_bot_or_neg G hfree
  rcases hclass with hbot | hz
  · left
    rw [hbot] at hA
    exact Subgroup.mem_bot.mp hA
  · have hmem : A ∈ Subgroup.zpowers (LinearIsometryEquiv.neg ℝ : OrthogonalThree) := by
      rw [hz] at hA
      exact hA
    have hAle : Subgroup.zpowers (LinearIsometryEquiv.neg ℝ : OrthogonalThree) ≤ H :=
      Subgroup.zpowers_le.mpr (Or.inr rfl)
    have hAH : A ∈ H := hAle hmem
    have hAH' : A ∈ ({1, LinearIsometryEquiv.neg ℝ} : Set OrthogonalThree) := hAH
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hAH'

theorem sphereOrthogonal_free_subgroup_eq_bot_or_antipodal
    (G : Subgroup OrthogonalThree)
    (hfree : ∀ A : OrthogonalThree, A ∈ G → A ≠ 1 →
      ∀ y : SphereTwo, A (y : SphereAmbient) ≠ (y : SphereAmbient)) :
    G = ⊥ ∨ G = Subgroup.zpowers (LinearIsometryEquiv.neg ℝ : OrthogonalThree) :=
  DifferentialGeometry.Topology.orthogonal_free_subgroup_eq_bot_or_neg G hfree

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
