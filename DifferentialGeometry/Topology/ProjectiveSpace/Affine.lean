module

public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphImmersion
public import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

open scoped Manifold ContDiff
open TopologicalSpace

namespace DifferentialGeometry.ProjectiveSpace

local instance affineDimensionFact (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨by simp⟩

noncomputable def affineSplit (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.finAddEquivProd (n := n) (m := 1)

def scalarLine (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => t)

private theorem scalarLine_apply (t : ℝ) :
    scalarLine t 0 = t := rfl

private theorem scalarLine_ext (w : EuclideanSpace ℝ (Fin 1)) :
    scalarLine (w 0) = w := by
  ext i
  fin_cases i
  rfl

private theorem scalarLine_smul (a t : ℝ) :
    scalarLine (a * t) = a • scalarLine t := by
  ext i
  fin_cases i
  simp [scalarLine]

def affineVector (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (affineSplit n).symm (v, scalarLine 1)

private def affineHeight (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin 1))).comp (affineSplit n).toContinuousLinearMap)

private theorem affineHeight_affineVector (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    affineHeight n (affineVector n v) = 1 := by
  change (affineSplit n (affineSplit n |>.symm (v, scalarLine 1))).2 0 = 1
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem affineVector_ne_zero (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    affineVector n v ≠ 0 := by
  intro h
  have hh := affineHeight_affineVector n v
  rw [h, map_zero] at hh
  exact zero_ne_one hh

def affineLift (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨NormedSpace.normalize (affineVector n v),
    mem_sphere_zero_iff_norm.mpr
      (NormedSpace.norm_normalize (affineVector_ne_zero n v))⟩

def affineChart (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    RealProjectiveSpace (EuclideanSpace ℝ (Fin (n + 1))) :=
  realProjectiveSpaceQuotientMap (affineLift n v)

private theorem affineLift_coe (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    (affineLift n v : EuclideanSpace ℝ (Fin (n + 1))) =
      ‖affineVector n v‖⁻¹ • affineVector n v := rfl

private theorem affineHeight_affineLift (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    affineHeight n (affineLift n v) = ‖affineVector n v‖⁻¹ := by
  rw [affineLift_coe, map_smul, affineHeight_affineVector, smul_eq_mul, mul_one]

private theorem affineHeight_affineLift_pos (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    0 < affineHeight n (affineLift n v) := by
  rw [affineHeight_affineLift]
  exact inv_pos.mpr (norm_pos_iff.mpr (affineVector_ne_zero n v))

private def affinePositiveHemisphere (n : ℕ) :
    Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨{z | 0 < affineHeight n z.1},
    isOpen_lt continuous_const
      ((affineHeight n).continuous.comp continuous_subtype_val)⟩

private def affineLiftPositive (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    affinePositiveHemisphere n :=
  ⟨affineLift n v, affineHeight_affineLift_pos n v⟩

private def affineInverse (n : ℕ) (z : affinePositiveHemisphere n) :
    EuclideanSpace ℝ (Fin n) :=
  (affineHeight n z.1.1)⁻¹ • (affineSplit n z.1.1).1

private theorem affineInverse_left_inv (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    affineInverse n (affineLiftPositive n v) = v := by
  change (affineHeight n (affineLift n v))⁻¹ •
    (affineSplit n (affineLift n v)).1 = v
  rw [affineHeight_affineLift, affineLift_coe, map_smul, affineVector,
    (affineSplit n).apply_symm_apply]
  change (‖affineVector n v‖⁻¹)⁻¹ • (‖affineVector n v‖⁻¹ • v) = v
  rw [inv_inv, smul_smul, mul_inv_cancel₀
    (norm_ne_zero_iff.mpr (affineVector_ne_zero n v)), one_smul]

private theorem affineInverse_right_inv (n : ℕ) (z : affinePositiveHemisphere n) :
    affineLiftPositive n (affineInverse n z) = z := by
  have hv : affineVector n (affineInverse n z) =
      (affineHeight n z.1.1)⁻¹ • z.1.1 := by
    apply (affineSplit n).injective
    rw [affineVector, (affineSplit n).apply_symm_apply, map_smul]
    apply Prod.ext
    · rfl
    · change scalarLine 1 = (affineHeight n z.1.1)⁻¹ • (affineSplit n z.1.1).2
      rw [← scalarLine_ext (affineSplit n z.1.1).2, ← scalarLine_smul]
      change scalarLine 1 =
        scalarLine ((affineHeight n z.1.1)⁻¹ * affineHeight n z.1.1)
      rw [inv_mul_cancel₀ (ne_of_gt z.2)]
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.normalize (affineVector n (affineInverse n z)) = z.1.1
  rw [hv, NormedSpace.normalize_smul_of_pos (inv_pos.mpr z.2),
    NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere z.1)]

private theorem affineLift_contMDiff (n : ℕ) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (affineLift n) := by
  have hv : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (affineVector n) :=
    (affineSplit n).symm.contDiff.contMDiff.comp
      (contMDiff_id.prodMk_space contMDiff_const)
  have hn : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun v => ‖affineVector n v‖⁻¹) := by
    intro v
    exact ((contDiffAt_norm ℝ (affineVector_ne_zero n v)).comp_contMDiffAt
      hv.contMDiffAt).inv₀ (norm_ne_zero_iff.mpr (affineVector_ne_zero n v))
  have hmem (v) : ‖affineVector n v‖⁻¹ • affineVector n v ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    (affineLift n v).2
  exact (hn.smul hv).codRestrict_sphere (n := n) hmem

private theorem affineInverse_contMDiff (n : ℕ) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (affineInverse n) := by
  have hsphere : ContMDiff (𝓡 n) (𝓡 n) ∞
      (Subtype.val : affinePositiveHemisphere n →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    contMDiff_subtype_val (U := affinePositiveHemisphere n)
  have he : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (fun z : affinePositiveHemisphere n => z.1.1) :=
    contMDiff_coe_sphere.comp hsphere
  have ht : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun z : affinePositiveHemisphere n => affineHeight n z.1.1) :=
    (affineHeight n).contDiff.contMDiff.comp he
  have hu : ContMDiff (𝓡 n) (𝓡 n) ∞
      (fun z : affinePositiveHemisphere n => (affineSplit n z.1.1).1) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin 1))).contDiff.contMDiff.comp
        ((affineSplit n).contDiff.contMDiff.comp he)
  exact (ht.inv₀ (fun z => ne_of_gt z.2)).smul hu

private def affineDiffeomorph (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n, 𝓡 n⟯ affinePositiveHemisphere n where
  toFun := affineLiftPositive n
  invFun := affineInverse n
  left_inv := affineInverse_left_inv n
  right_inv := affineInverse_right_inv n
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (affinePositiveHemisphere n) _).mp
      (affineLift_contMDiff n)
  contMDiff_invFun := affineInverse_contMDiff n

theorem affineChart_isLocalDiffeomorph (n : ℕ) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (affineChart n) := by
  have hlift : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (affineLift n) :=
    isLocalDiffeomorph_comp
      (isLocalDiffeomorph_subtype_val (affinePositiveHemisphere n))
      (affineDiffeomorph n).isLocalDiffeomorph
  exact isLocalDiffeomorph_comp realProjectiveSpaceQuotientMap_isLocalDiffeomorph hlift

theorem affineChart_injective (n : ℕ) : Function.Injective (affineChart n) := by
  intro v w h
  rcases realProjectiveSpaceQuotientMap_eq_iff.mp h with hsame | hneg
  · apply (affineDiffeomorph n).injective
    exact Subtype.ext hsame
  · have he := congrArg (affineHeight n) hneg
    rw [map_neg] at he
    have hv := affineHeight_affineLift_pos n v
    have hw := affineHeight_affineLift_pos n w
    linarith

theorem affineChart_isSmoothEmbedding (n : ℕ) :
    Manifold.IsSmoothEmbedding (𝓡 n) (𝓡 n) ∞ (affineChart n) :=
  Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
    (affineChart_isLocalDiffeomorph n) (affineChart_injective n)

end DifferentialGeometry.ProjectiveSpace
