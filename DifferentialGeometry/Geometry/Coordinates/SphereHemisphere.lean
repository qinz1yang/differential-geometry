module

public import DifferentialGeometry.Geometry.Coordinates.SphereEquator
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SolidTorus
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry

def discToClosedHemisphere (b : Bool) (z : UnitDisc.{0}) : SphereTwo :=
  let w := if b then z.down.val else star z.down.val
  let h := if b then ‖z.down.val‖ ^ 2 - 1 else 1 - ‖z.down.val‖ ^ 2
  sphereOfPlaneHeight (Real.sqrt (2 - ‖z.down.val‖ ^ 2) • w) h (by
    have hb : ‖z.down.val‖ ^ 2 ≤ 1 := z.down.property
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by linarith : 0 ≤ 2 - ‖z.down.val‖ ^ 2)]
    dsimp only [w, h]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, norm_star] <;> ring)

theorem discToClosedHemisphere_plane (b : Bool) (z : UnitDisc.{0}) :
    spherePlane (discToClosedHemisphere b z) =
      Real.sqrt (2 - ‖z.down.val‖ ^ 2) • (if b then z.down.val else star z.down.val) := by
  unfold discToClosedHemisphere
  exact spherePlane_ofPlaneHeight _ _ _

theorem discToClosedHemisphere_height (b : Bool) (z : UnitDisc.{0}) :
    sphereHeight (discToClosedHemisphere b z) =
      if b then ‖z.down.val‖ ^ 2 - 1 else 1 - ‖z.down.val‖ ^ 2 := by
  unfold discToClosedHemisphere
  exact sphereHeight_ofPlaneHeight _ _ _

noncomputable def discToClosedHemisphereInverse (b : Bool) (x : SphereTwo) : ℂ :=
  let v := (Real.sqrt (if b then 1 - sphereHeight x else 1 + sphereHeight x))⁻¹ •
    spherePlane x
  if b then v else star v

theorem discToClosedHemisphereInverse_apply (b : Bool) (z : UnitDisc.{0}) :
    discToClosedHemisphereInverse b (discToClosedHemisphere b z) = z.down.val := by
  have hp : 0 < Real.sqrt (2 - ‖z.down.val‖ ^ 2) :=
    Real.sqrt_pos.mpr (by have hz : ‖z.down.val‖ ^ 2 ≤ 1 := z.down.property; linarith)
  rw [discToClosedHemisphereInverse, discToClosedHemisphere_plane,
    discToClosedHemisphere_height]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [show 1 + (1 - ‖z.down.val‖ ^ 2) = 2 - ‖z.down.val‖ ^ 2 by ring,
      smul_smul, inv_mul_cancel₀ hp.ne', one_smul, star_star]
  · rw [show 1 - (‖z.down.val‖ ^ 2 - 1) = 2 - ‖z.down.val‖ ^ 2 by ring,
      smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

theorem discToClosedHemisphereInverse_smoothAt (b : Bool) (x : SphereTwo)
    (hp : 0 < if b then 1 - sphereHeight x else 1 + sphereHeight x) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (discToClosedHemisphereInverse b) x := by
  have hh : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun y => if b then 1 - sphereHeight y else 1 + sphereHeight y) x := by
    cases b
    · exact (contMDiff_const.add sphereHeight_smooth).contMDiffAt
    · exact (contMDiff_const.sub sphereHeight_smooth).contMDiffAt
  have hs := (Real.contDiffAt_sqrt hp.ne').contMDiffAt.comp x hh
  have hv := (hs.inv₀ (Real.sqrt_pos.mpr hp).ne').smul spherePlane_smooth.contMDiffAt
  cases b
  · exact Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp x hv
  · exact hv

theorem discToClosedHemisphere_smooth (b : Bool) :
    ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (discToClosedHemisphere b) := by
  have hv := contMDiff_disc_val.{0}
  have hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun z : UnitDisc.{0} => ‖z.down.val‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff.comp hv
  have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (fun z : UnitDisc.{0} => Real.sqrt (2 - ‖z.down.val‖ ^ 2)) := by
    intro z
    apply (Real.contDiffAt_sqrt ?_).contMDiffAt.comp z ((contMDiff_const.sub hn) z)
    have hb : ‖z.down.val‖ ^ 2 ≤ 1 := z.down.property
    linarith
  have hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞
      (fun z : UnitDisc.{0} => if b then z.down.val else star z.down.val) := by
    cases b
    · exact Complex.conjCLE.contDiff.contMDiff.comp hv
    · exact hv
  have hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (fun z : UnitDisc.{0} => if b then ‖z.down.val‖ ^ 2 - 1 else 1 - ‖z.down.val‖ ^ 2) := by
    cases b
    · exact contMDiff_const.sub hn
    · exact hn.sub contMDiff_const
  have hval : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun z => (discToClosedHemisphere b z).val) :=
    ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts.splitCoords.symm.contDiff.contMDiff.comp ((hs.smul hw).prodMk_space hh)
  exact ContMDiff.codRestrict_sphere hval (fun z => (discToClosedHemisphere b z).property)

theorem discToClosedHemisphere_mfderiv_bijective (b : Bool) (z : UnitDisc.{0}) :
    Function.Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (discToClosedHemisphere b) z) := by
  have hp : 0 < if b then 1 - sphereHeight (discToClosedHemisphere b z)
      else 1 + sphereHeight (discToClosedHemisphere b z) := by
    rw [discToClosedHemisphere_height]
    have hz : ‖z.down.val‖ ^ 2 ≤ 1 := z.down.property
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hc := mfderiv_comp z
    ((discToClosedHemisphereInverse_smoothAt b (discToClosedHemisphere b z) hp).mdifferentiableAt (by simp))
    ((discToClosedHemisphere_smooth b).mdifferentiableAt (by simp))
  have he : discToClosedHemisphereInverse b ∘ discToClosedHemisphere b =
      fun w : UnitDisc.{0} => w.down.val := funext (discToClosedHemisphereInverse_apply b)
  rw [he] at hc
  have hv : Function.Bijective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun w : UnitDisc.{0} => w.down.val) z) := by
    rw [show (fun w : UnitDisc.{0} => w.down.val) =
      Subtype.val ∘ (uliftDiffeomorph (𝓡∂ 2) unitDiscSet).symm by rfl,
      mfderiv_comp z (unitDiscAtlas.contMDiff_subtype_val.mdifferentiableAt (by simp))
        ((uliftDiffeomorph (𝓡∂ 2) unitDiscSet).symm.contMDiff.mdifferentiableAt (by simp))]
    exact (unitDiscAtlas.mfderiv_subtypeVal_bijective z.down).comp
      ((uliftDiffeomorph (𝓡∂ 2) unitDiscSet).symm.mfderivToContinuousLinearEquiv
        (by simp) z).bijective
  have hi : Function.Injective (mfderiv (𝓡∂ 2) (𝓡 2) (discToClosedHemisphere b) z) := by
    intro v w hvw
    apply hv.injective
    rw [hc]
    exact congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (discToClosedHemisphereInverse b)
      (discToClosedHemisphere b z)) hvw
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

theorem discToClosedHemisphere_injective (b : Bool) :
    Function.Injective (discToClosedHemisphere b) := by
  intro z w he
  apply ULift.ext
  apply Subtype.ext
  exact (discToClosedHemisphereInverse_apply b z).symm.trans
    ((congrArg (discToClosedHemisphereInverse b) he).trans (discToClosedHemisphereInverse_apply b w))

private def discHemisphereSide (b : Bool) (x : SphereTwo) : Prop :=
  if b then sphereHeight x ≤ 0 else 0 ≤ sphereHeight x

private theorem discToClosedHemisphereInverse_norm_sq (b : Bool) (x : SphereTwo)
    (hx : discHemisphereSide b x) :
    ‖discToClosedHemisphereInverse b x‖ ^ 2 =
      if b then 1 + sphereHeight x else 1 - sphereHeight x := by
  have hcoords := sphere_coordinates x
  unfold discHemisphereSide at hx
  unfold discToClosedHemisphereInverse
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
  · rw [norm_star, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by linarith : 0 ≤ 1 + sphereHeight x)]
    rw [inv_mul_eq_div]
    apply (div_eq_iff (by linarith : 1 + sphereHeight x ≠ 0)).mpr
    nlinarith
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by linarith : 0 ≤ 1 - sphereHeight x)]
    rw [inv_mul_eq_div]
    apply (div_eq_iff (by linarith : 1 - sphereHeight x ≠ 0)).mpr
    nlinarith

private def discHemispherePreimage (b : Bool) (x : SphereTwo)
    (hx : discHemisphereSide b x) : UnitDisc.{0} :=
  ⟨⟨discToClosedHemisphereInverse b x, by
    change ‖discToClosedHemisphereInverse b x‖ ^ 2 ≤ 1
    rw [discToClosedHemisphereInverse_norm_sq b x hx]
    unfold discHemisphereSide at hx
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;> linarith⟩⟩

private theorem discToClosedHemisphere_preimage (b : Bool) (x : SphereTwo)
    (hx : discHemisphereSide b x) :
    discToClosedHemisphere b (discHemispherePreimage b x hx) = x := by
  have hn := discToClosedHemisphereInverse_norm_sq b x hx
  have hs := hx
  unfold discHemisphereSide at hs
  apply sphere_ext
  · rw [discToClosedHemisphere_plane]
    change Real.sqrt (2 - ‖discToClosedHemisphereInverse b x‖ ^ 2) •
      (if b then discToClosedHemisphereInverse b x
        else star (discToClosedHemisphereInverse b x)) = _
    rw [hn, discToClosedHemisphereInverse]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, star_star] at hs ⊢
    · rw [show 2 - (1 - sphereHeight x) = 1 + sphereHeight x by ring,
        smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne', one_smul]
    · rw [show 2 - (1 + sphereHeight x) = 1 - sphereHeight x by ring,
        smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne', one_smul]
  · rw [discToClosedHemisphere_height]
    change (if b then ‖discToClosedHemisphereInverse b x‖ ^ 2 - 1
      else 1 - ‖discToClosedHemisphereInverse b x‖ ^ 2) = _
    rw [hn]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem discToClosedHemisphere_covers (x : SphereTwo) :
    ∃ b z, discToClosedHemisphere b z = x := by
  rcases le_total (sphereHeight x) 0 with hx | hx
  · exact ⟨true, discHemispherePreimage true x hx, discToClosedHemisphere_preimage true x hx⟩
  · exact ⟨false, discHemispherePreimage false x hx,
      discToClosedHemisphere_preimage false x hx⟩

end DifferentialGeometry.Geometry
