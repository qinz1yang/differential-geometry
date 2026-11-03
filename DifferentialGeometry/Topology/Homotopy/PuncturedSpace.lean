module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

set_option autoImplicit false

noncomputable section

open unitInterval

namespace DifferentialGeometry.Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def puncturedSpaceRadialProjection : C(({0}ᶜ : Set E), Metric.sphere (0 : E) 1) where
  toFun x := ⟨NormedSpace.normalize x.1, by
    rw [mem_sphere_zero_iff_norm]
    exact NormedSpace.norm_normalize x.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_norm.comp continuous_subtype_val).inv₀
      (fun x ↦ norm_ne_zero_iff.mpr x.2)).smul continuous_subtype_val

def sphereInclusionPuncturedSpace : C(Metric.sphere (0 : E) 1, ({0}ᶜ : Set E)) where
  toFun x := ⟨x.1, by
    intro hx
    have hnorm : ‖(x.1 : E)‖ = 1 := by
      simpa only [mem_sphere_zero_iff_norm] using x.2
    rw [hx, norm_zero] at hnorm
    norm_num at hnorm⟩
  continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val

private theorem puncturedSpaceRadialProjection_sphereInclusion
    (x : Metric.sphere (0 : E) 1) :
    puncturedSpaceRadialProjection (sphereInclusionPuncturedSpace x) = x := by
  apply Subtype.ext
  change NormedSpace.normalize x.1 = x.1
  exact NormedSpace.normalize_eq_self_of_norm_eq_one
    (by simpa only [mem_sphere_zero_iff_norm] using x.2)

omit [NormedSpace ℝ E] in
private theorem radialHomotopyCoefficient_pos (t : unitInterval) (x : ({0}ᶜ : Set E)) :
    0 < (1 - (t : ℝ)) * ‖(x.1 : E)‖⁻¹ + (t : ℝ) := by
  have hnorm : 0 < ‖(x.1 : E)‖ := norm_pos_iff.mpr x.2
  by_cases ht : (t : ℝ) = 1
  · simp [ht]
  · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr htlt) (inv_pos.mpr hnorm)) t.2.1

def puncturedSpaceRadialHomotopy :
    ContinuousMap.Homotopy
      (sphereInclusionPuncturedSpace.comp puncturedSpaceRadialProjection)
      (ContinuousMap.id ({0}ᶜ : Set E)) where
  toFun tx :=
    ⟨((1 - (tx.1 : ℝ)) * ‖(tx.2.1 : E)‖⁻¹ + (tx.1 : ℝ)) • tx.2.1,
      by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        apply norm_ne_zero_iff.mp
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (radialHomotopyCoefficient_pos tx.1 tx.2)]
        exact mul_ne_zero (radialHomotopyCoefficient_pos tx.1 tx.2).ne'
          (norm_ne_zero_iff.mpr tx.2.2)⟩
  continuous_toFun := by
    have ht : Continuous (fun tx : unitInterval × ({0}ᶜ : Set E) ↦ (tx.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous
        (fun tx : unitInterval × ({0}ᶜ : Set E) ↦ (tx.2.1 : E)) :=
      continuous_subtype_val.comp continuous_snd
    have hnorm : Continuous
        (fun tx : unitInterval × ({0}ᶜ : Set E) ↦ ‖(tx.2.1 : E)‖) :=
      hx.norm
    have hinv : Continuous
        (fun tx : unitInterval × ({0}ᶜ : Set E) ↦ ‖(tx.2.1 : E)‖⁻¹) :=
      hnorm.inv₀ (fun tx ↦ norm_ne_zero_iff.mpr tx.2.2)
    apply Continuous.subtype_mk
    exact ((continuous_const.sub ht).mul hinv |>.add ht).smul hx
  map_zero_left x := by
    apply Subtype.ext
    dsimp [puncturedSpaceRadialProjection, sphereInclusionPuncturedSpace,
      NormedSpace.normalize]
    change ((1 - (0 : ℝ)) * ‖(x.1 : E)‖⁻¹ + 0) • x.1 =
      ‖(x.1 : E)‖⁻¹ • x.1
    simp
  map_one_left x := by
    apply Subtype.ext
    simp

noncomputable def puncturedSpaceHomotopyEquivSphere :
    ContinuousMap.HomotopyEquiv ({0}ᶜ : Set E) (Metric.sphere (0 : E) 1) where
  toFun := puncturedSpaceRadialProjection
  invFun := sphereInclusionPuncturedSpace
  left_inv := ⟨puncturedSpaceRadialHomotopy⟩
  right_inv := by
    rw [show puncturedSpaceRadialProjection.comp sphereInclusionPuncturedSpace =
      ContinuousMap.id (Metric.sphere (0 : E) 1) by
        apply ContinuousMap.ext
        exact puncturedSpaceRadialProjection_sphereInclusion]

end DifferentialGeometry.Topology
