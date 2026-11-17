module

public import DifferentialGeometry.Topology.Manifold.Orientation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

namespace Orientation

theorem map_smul_of_pos {s : _root_.Orientation ℝ ℝ (Fin 1)} {a : ℝ} (ha : 0 < a) :
    _root_.Orientation.map (Fin 1) (LinearEquiv.smulOfNeZero ℝ ℝ a ha.ne') s = s := by
  refine (_root_.Orientation.map_eq_iff_det_pos s _ (by simp)).mpr ?_
  have h : ((LinearEquiv.smulOfNeZero ℝ ℝ a ha.ne' : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
      a • LinearMap.id := LinearMap.ext fun v => rfl
  rw [h, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  exact ha

theorem map_smul_of_neg {s : _root_.Orientation ℝ ℝ (Fin 1)} {a : ℝ} (ha : a < 0) :
    _root_.Orientation.map (Fin 1) (LinearEquiv.smulOfNeZero ℝ ℝ a ha.ne) s = -s := by
  refine (_root_.Orientation.map_eq_neg_iff_det_neg s _ (by simp)).mpr ?_
  have h : ((LinearEquiv.smulOfNeZero ℝ ℝ a ha.ne : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
      a • LinearMap.id := LinearMap.ext fun v => rfl
  rw [h, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  exact ha

theorem map_eq_self_of_nilpotent_sub_id {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] {n : ℕ} (x : _root_.Orientation ℝ M (Fin n))
    (hn : Fintype.card (Fin n) = Module.finrank ℝ M) (S : M ≃ₗ[ℝ] M)
    (hS : ∀ v, S (S v - v) - (S v - v) = 0) : _root_.Orientation.map (Fin n) S x = x := by
  refine (_root_.Orientation.map_eq_iff_det_pos x S hn).mpr ?_
  let T : M →ₗ[ℝ] M := LinearMap.id + (1 / 2 : ℝ) • ((S : M →ₗ[ℝ] M) - LinearMap.id)
  have hT : T ∘ₗ T = (S : M →ₗ[ℝ] M) := by
    refine LinearMap.ext fun v => ?_
    have h := sub_eq_zero.mp (hS v)
    simp only [T, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearEquiv.coe_coe, map_add, map_smul,
      map_sub] at h ⊢
    linear_combination (norm := module) (1 / 4 : ℝ) • h
  have hne : LinearMap.det (S : M →ₗ[ℝ] M) ≠ 0 := S.isUnit_det'.ne_zero
  rw [← hT, LinearMap.det_comp] at hne ⊢
  exact lt_of_le_of_ne (mul_self_nonneg _) (Ne.symm hne)

end Orientation

end DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry

theorem tangentChartEquiv_modelWithCornersSelf_apply (p y : ℝ)
    (h : y ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p).baseSet)
    (v : TangentSpace 𝓘(ℝ, ℝ) y) : tangentChartEquiv 𝓘(ℝ, ℝ) ℝ p y h v = v := by
  rw [tangentChartEquiv, Bundle.Trivialization.linearEquivAt_apply]
  simp
  rfl

end DifferentialGeometry
