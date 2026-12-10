module

public import DifferentialGeometry.Topology.Manifold.StereographicCylinder
public import DifferentialGeometry.Topology.Attachment.Basic
public import DifferentialGeometry.Topology.Manifold.StereographicChart
public import DifferentialGeometry.Topology.Manifold.StereographicAntipodal
public import DifferentialGeometry.Topology.Manifold.ClosedCellInterior
public import DifferentialGeometry.Topology.Manifold.Embedding.Interior
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
public import DifferentialGeometry.Topology.Covering.ImmersionLift
public import DifferentialGeometry.Topology.Embedding.FiniteDimension
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.PUnit
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.PUnit
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.PUnit
import all Mathlib.Analysis.Normed.Group.BallSphere
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Submodule
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Complex.FiniteDimensional
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.DedekindDomain.Basic
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Noetherian.Basic
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Abs
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Metric
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Topology.Manifold

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

abbrev Sphere.E3 := EuclideanSpace ℝ (Fin 3)
abbrev Sphere.E4 := EuclideanSpace ℝ (Fin 4)
abbrev Sphere.S3 := Metric.sphere (0 : DifferentialGeometry.Topology.Manifold.Sphere.E4) 1

private def spherePole : DifferentialGeometry.Topology.Manifold.Sphere.S3 := ⟨EuclideanSpace.single 0 1, by simp⟩

private def sphereMap (x : ClosedCell 3) : DifferentialGeometry.Topology.Manifold.Sphere.S3 :=
  (stereographic' 3 spherePole).symm ((LinearEquiv.smulOfNeZero ℝ DifferentialGeometry.Topology.Manifold.Sphere.E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv x.val)

private def sphereAntipodal (b : Bool) : DifferentialGeometry.Topology.Manifold.Sphere.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ DifferentialGeometry.Topology.Manifold.Sphere.S3 :=
  if b then sphereAntipodalDiffeomorph else Diffeomorph.refl (𝓡 3) DifferentialGeometry.Topology.Manifold.Sphere.S3 ∞

private theorem sphereStereo_height (x : DifferentialGeometry.Topology.Manifold.Sphere.E3) :
    (((stereographic' 3 spherePole).symm x).val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 =
      (‖x‖ ^ 2 + 4)⁻¹ * (‖x‖ ^ 2 - 4) := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
    (ne_zero_of_mem_unit_sphere spherePole)).repr
  have ho : inner ℝ (spherePole : DifferentialGeometry.Topology.Manifold.Sphere.E4) (U.symm x : DifferentialGeometry.Topology.Manifold.Sphere.E4) = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (U.symm x).property
  have hn : ‖(U.symm x : DifferentialGeometry.Topology.Manifold.Sphere.E4)‖ = ‖x‖ := U.symm.norm_map x
  have hh (y : DifferentialGeometry.Topology.Manifold.Sphere.E4) : inner ℝ (spherePole : DifferentialGeometry.Topology.Manifold.Sphere.E4) y = y 0 := by
    simp [spherePole, EuclideanSpace.inner_single_left]
  rw [← hh, stereographic'_symm_apply]
  change inner ℝ (spherePole : DifferentialGeometry.Topology.Manifold.Sphere.E4)
    ((‖(U.symm x : DifferentialGeometry.Topology.Manifold.Sphere.E4)‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (U.symm x : DifferentialGeometry.Topology.Manifold.Sphere.E4) +
      (‖(U.symm x : DifferentialGeometry.Topology.Manifold.Sphere.E4)‖ ^ 2 + 4)⁻¹ •
        (‖(U.symm x : DifferentialGeometry.Topology.Manifold.Sphere.E4)‖ ^ 2 - 4) • spherePole.val) = _
  rw [hn]
  simp only [inner_add_right, inner_smul_right, ho, mul_zero, zero_add]
  have hp : inner ℝ (spherePole : DifferentialGeometry.Topology.Manifold.Sphere.E4) spherePole = 1 := by
    simp [spherePole]
  rw [hp, mul_one]

private theorem sphereMap_range :
    range sphereMap = (stereographic' 3 spherePole).symm ''
      Metric.closedBall (0 : DifferentialGeometry.Topology.Manifold.Sphere.E3) 2 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(2 : ℝ) • x.val, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
    norm_num
    linarith [x.property]
  · rintro ⟨x, hx, rfl⟩
    have hn : ‖x‖ ≤ 2 := mem_closedBall_zero_iff.mp hx
    let z : ClosedCell 3 := ⟨(2 : ℝ)⁻¹ • x, by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      linarith⟩
    refine ⟨z, ?_⟩
    change (stereographic' 3 spherePole).symm ((2 : ℝ) • ((2 : ℝ)⁻¹ • x)) = _
    rw [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem sphereMap_hemisphere :
    range sphereMap = {x : DifferentialGeometry.Topology.Manifold.Sphere.S3 | (x.val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 ≤ 0} := by
  rw [sphereMap_range]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (((stereographic' 3 spherePole).symm x).val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 ≤ 0
    rw [sphereStereo_height]
    have hn : ‖x‖ ≤ 2 := mem_closedBall_zero_iff.mp hx
    have hnum : ‖x‖ ^ 2 - 4 ≤ 0 := by
      have h := (sq_le_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 2)).mpr hn
      norm_num at h
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by positivity)) hnum
  · intro hy
    have hne : y ≠ spherePole := by
      intro he
      subst y
      norm_num [spherePole] at hy
    let x := stereographic' 3 spherePole y
    have hx : (stereographic' 3 spherePole).symm x = y :=
      (stereographic' 3 spherePole).left_inv
        (by simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hne)
    refine ⟨x, ?_, hx⟩
    change (y.val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 ≤ 0 at hy
    rw [← hx, sphereStereo_height] at hy
    have hi : 0 < (‖x‖ ^ 2 + 4)⁻¹ := inv_pos.mpr (by positivity)
    have hs : ‖x‖ ^ 2 - 4 ≤ 0 := le_of_not_gt fun hpos => by
      have := mul_pos hi hpos
      linarith
    rw [mem_closedBall_zero_iff]
    have h4 : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      norm_num
      linarith
    exact (sq_le_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 2)).mp h4

private theorem sphereMap_injective : Injective sphereMap := by
  intro x y h
  apply Subtype.ext
  apply (LinearEquiv.smulOfNeZero ℝ DifferentialGeometry.Topology.Manifold.Sphere.E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv.injective
  exact (stereographic' 3 spherePole).symm.injOn (by simp) (by simp) h

private theorem sphereMap_isSmoothEmbedding :
    IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ sphereMap := by
  have hScaleLoc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (LinearEquiv.smulOfNeZero ℝ DifferentialGeometry.Topology.Manifold.Sphere.E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv.symm :=
    (LinearEquiv.smulOfNeZero ℝ DifferentialGeometry.Topology.Manifold.Sphere.E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv.symm.toDiffeomorph.isLocalDiffeomorph
  have hScaleEmb : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞
      (fun x : ClosedCell 3 => (LinearEquiv.smulOfNeZero ℝ DifferentialGeometry.Topology.Manifold.Sphere.E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv x.val) :=
    DifferentialGeometry.Topology.isSmoothEmbedding_of_lift_through_localDiffeomorph
      (p := (LinearEquiv.smulOfNeZero ℝ DifferentialGeometry.Topology.Manifold.Sphere.E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv.symm) (f := fun x : ClosedCell 3 => x.val)
      (g := fun x : ClosedCell 3 => (LinearEquiv.smulOfNeZero ℝ DifferentialGeometry.Topology.Manifold.Sphere.E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv x.val) hScaleLoc
      (isSmoothEmbedding_closedCell_inclusion 2)
      (by fun_prop)
      (by intro x; exact (LinearEquiv.smulOfNeZero ℝ DifferentialGeometry.Topology.Manifold.Sphere.E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv.symm_apply_apply x.val)
  have hsub : range sphereMap ⊆ (stereographic' 3 spherePole).source := by
    rw [sphereMap_hemisphere, stereographic'_source]
    rintro y hy
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h
    subst y
    norm_num [spherePole] at hy
  have hloc : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞
      (stereographic' 3 spherePole) (range sphereMap) :=
    fun y => stereographic_isLocalDiffeomorphOn (n := 3) spherePole ⟨y.val, hsub y.property⟩
  have hfImm : IsImmersionOfComplement PUnit.{1} (𝓡∂ 3) (𝓡 3) ∞
      (fun x : ClosedCell 3 => (LinearEquiv.smulOfNeZero ℝ DifferentialGeometry.Topology.Manifold.Sphere.E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv x.val) :=
    Manifold.IsImmersion.isImmersionOfComplement_of_finrank_eq hScaleEmb.isImmersion
      (C := PUnit) (by
        have h : Module.finrank ℝ PUnit.{1} = 0 := by
          apply finrank_zero_iff_forall_zero.mpr
          intro x
          exact Subsingleton.elim x 0
        rw [h]
        simp)
  have himm : IsImmersionOfComplement PUnit.{1} (𝓡∂ 3) (𝓡 3) ∞ sphereMap :=
    DifferentialGeometry.Topology.isImmersionOfComplement_of_lift_through_localDiffeomorphOn
      (p := stereographic' 3 spherePole) hloc hfImm
      ((stereographicInverse_isLocalDiffeomorph (n := 3) spherePole).contMDiff.continuous.comp
        hScaleEmb.contMDiff.continuous)
      (by intro x; exact (stereographic' 3 spherePole).right_inv (by simp))
  have hcont : Continuous sphereMap :=
    (stereographicInverse_isLocalDiffeomorph (n := 3) spherePole).contMDiff.continuous.comp
      hScaleEmb.contMDiff.continuous
  exact ⟨himm.isImmersion, (hcont.isClosedEmbedding sphereMap_injective).isEmbedding⟩

private def hemisphereMap (b : Bool) : ClosedCell 3 → DifferentialGeometry.Topology.Manifold.Sphere.S3 :=
  sphereAntipodal b ∘ sphereMap

private theorem hemisphereMap_isSmoothEmbedding (b : Bool) :
    IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ (hemisphereMap b) := by
  simpa only [hemisphereMap] using
    sphereMap_isSmoothEmbedding.diffeomorph_comp (sphereAntipodal b)

private theorem hemisphereMap_range (b : Bool) :
    range (hemisphereMap b) =
      {x : DifferentialGeometry.Topology.Manifold.Sphere.S3 | if b then 0 ≤ (x.val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 else (x.val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 ≤ 0} := by
  cases b
  · change range sphereMap = {x : DifferentialGeometry.Topology.Manifold.Sphere.S3 | (x.val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 ≤ 0}
    exact sphereMap_hemisphere
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hxmem : sphereMap x ∈ {z : DifferentialGeometry.Topology.Manifold.Sphere.S3 | (z.val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 ≤ 0} :=
        sphereMap_hemisphere ▸ mem_range_self x
      change ((sphereMap x).val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 ≤ 0 at hxmem
      exact neg_nonneg.mpr hxmem
    · intro hy
      have hy0 : 0 ≤ (y.val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 := by
        simpa using hy
      have hneg : -y ∈ range sphereMap := by
        rw [sphereMap_hemisphere]
        exact neg_nonpos.mpr hy0
      obtain ⟨x, hx⟩ := hneg
      refine ⟨x, ?_⟩
      change -(sphereMap x) = y
      rw [hx, neg_neg]

private theorem hemisphereMap_cover :
    range (hemisphereMap false) ∪ range (hemisphereMap true) = univ := by
  rw [hemisphereMap_range, hemisphereMap_range]
  ext y
  simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
  exact le_total ((y.val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0) 0

private theorem hemisphereMap_inter_eq_equator :
    range (hemisphereMap false) ∩ range (hemisphereMap true) =
      {x : DifferentialGeometry.Topology.Manifold.Sphere.S3 | (x.val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 = 0} := by
  rw [hemisphereMap_range, hemisphereMap_range]
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq, Bool.false_eq_true, ite_false, ite_true]
  constructor
  · rintro ⟨hle, hge⟩
    exact le_antisymm hle hge
  · intro h
    exact ⟨le_of_eq h, le_of_eq h.symm⟩

private theorem sphereMap_height_neg {x : ClosedCell 3} (hx : ‖x.val‖ < 1) :
    ((sphereMap x).val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 < 0 := by
  rw [sphereMap, sphereStereo_height]
  have hnorm : ‖(LinearEquiv.smulOfNeZero ℝ DifferentialGeometry.Topology.Manifold.Sphere.E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv x.val‖ = 2 * ‖x.val‖ := by
    change ‖(2 : ℝ) • x.val‖ = 2 * ‖x.val‖
    rw [norm_smul, Real.norm_eq_abs]
    norm_num
  rw [hnorm]
  have hden : 0 < (2 * ‖x.val‖) ^ 2 + 4 := by positivity
  have hnum : (2 * ‖x.val‖) ^ 2 - 4 < 0 := by
    nlinarith [hx, norm_nonneg x.val]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hden) hnum

private theorem hemisphereMap_height_neg {x : ClosedCell 3}
    (hx : x ∈ (𝓡∂ 3).interior (ClosedCell 3)) :
    ((hemisphereMap false x).val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 < 0 := by
  change ((sphereMap x).val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 < 0
  rw [closedCell_interior_eq_ball] at hx
  exact sphereMap_height_neg hx

private theorem hemisphereMap_height_pos {x : ClosedCell 3}
    (hx : x ∈ (𝓡∂ 3).interior (ClosedCell 3)) :
    0 < ((hemisphereMap true x).val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 := by
  change 0 < (-(sphereMap x)).val 0
  change 0 < -(((sphereMap x).val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0)
  rw [closedCell_interior_eq_ball] at hx
  exact neg_pos.mpr (sphereMap_height_neg hx)

abbrev Sphere.S2 := Metric.sphere (0 : DifferentialGeometry.Topology.Manifold.Sphere.E3) 1
private abbrev Cyl := DifferentialGeometry.Topology.Manifold.Sphere.S2 × ℝ
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)

private def cylinderShift : Cyl ≃ₘ⟮IC, IC⟯ Cyl where
  toFun p := (p.1, Real.log 2 + p.2)
  invFun p := (p.1, p.2 - Real.log 2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.add contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)

private def sphereTubeMap (p : Cyl) : DifferentialGeometry.Topology.Manifold.Sphere.S3 :=
  stereographicCylinderMap spherePole (cylinderShift p)

private theorem sphereTube_local : IsLocalDiffeomorph IC (𝓡 3) ∞ sphereTubeMap := by
  have hcont : ContMDiff IC (𝓡 3) ∞ sphereTubeMap :=
    (stereographicCylinderMap_isLocalDiffeomorph spherePole).contMDiff.comp cylinderShift.contMDiff
  refine DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
    sphereTubeMap hcont ?_ (by simp)
  intro p
  have hshift := cylinderShift.contMDiff.mdifferentiableAt (x := p) (by simp)
  have hcyl := (stereographicCylinderMap_isLocalDiffeomorph spherePole (cylinderShift p)).contMDiffAt
    |>.mdifferentiableAt (x := cylinderShift p) (by simp)
  change Injective (mfderiv IC (𝓡 3)
    (stereographicCylinderMap spherePole ∘ cylinderShift) p)
  rw [mfderiv_comp p hcyl hshift]
  exact ((stereographicCylinderMap_isLocalDiffeomorph spherePole (cylinderShift p)).mfderivToContinuousLinearEquiv
    (by simp)).injective.comp
      (cylinderShift.mfderivToContinuousLinearEquiv (by simp) p).injective

private theorem sphereTube_injective : Injective sphereTubeMap :=
  (stereographicCylinderMap_isOpenEmbedding spherePole).injective.comp cylinderShift.injective

private theorem sphereTube_exists :
    ∃ D : PartialDiffeomorph IC (𝓡 3) Cyl DifferentialGeometry.Topology.Manifold.Sphere.S3 ∞,
      D.source = univ ×ˢ Set.Ioo (-1) 1 ∧ ∀ p, D p = sphereTubeMap p := by
  have ho : IsOpen (univ ×ˢ Set.Ioo (-1) 1 : Set Cyl) := isOpen_univ.prod isOpen_Ioo
  let z : DifferentialGeometry.Topology.Manifold.Sphere.S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hn : (univ ×ˢ Set.Ioo (-1) 1 : Set Cyl).Nonempty :=
    ⟨(z, 0), ⟨mem_univ _, by constructor <;> norm_num⟩⟩
  obtain ⟨D, hD, ht, he⟩ :=
    LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
      (sphereTube_local.isLocalDiffeomorphOn (univ ×ˢ Set.Ioo (-1) 1)) ho hn
      sphereTube_injective.injOn
  exact ⟨D, hD, fun p => congrFun he p⟩

private def sphereCollar : PartialDiffeomorph IC (𝓡 3) Cyl DifferentialGeometry.Topology.Manifold.Sphere.S3 ∞ :=
  sphereTube_exists.choose

private theorem sphereCollar_source :
    sphereCollar.source = univ ×ˢ Set.Ioo (-1) 1 :=
  sphereTube_exists.choose_spec.1

private theorem sphereCollar_apply (p : Cyl) : sphereCollar p = sphereTubeMap p :=
  sphereTube_exists.choose_spec.2 p

private theorem sphereTubeMap_zero (z : DifferentialGeometry.Topology.Manifold.Sphere.S2) :
    sphereTubeMap (z, 0) = (stereographic' 3 spherePole).symm ((2 : ℝ) • z.val) := by
  change (stereographic' 3 spherePole).symm
    (Real.exp (Real.log 2 + 0) • z.val) = _
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  simp

private theorem sphereTubeMap_zero_height (z : DifferentialGeometry.Topology.Manifold.Sphere.S2) :
    ((sphereTubeMap (z, 0)).val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 = 0 := by
  rw [sphereTubeMap_zero, sphereStereo_height]
  have hn : ‖(2 : ℝ) • z.val‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      norm_eq_of_mem_sphere, mul_one]
  rw [hn]
  norm_num

private theorem sphereTubeMap_zero_surjective :
    ∀ x : DifferentialGeometry.Topology.Manifold.Sphere.S3, ((x.val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 = 0) → ∃ z : DifferentialGeometry.Topology.Manifold.Sphere.S2, sphereTubeMap (z, 0) = x := by
  intro x hx
  have hxne : x ≠ spherePole := by
    intro h
    subst h
    norm_num [spherePole] at hx
  let y := stereographic' 3 spherePole x
  have hy : (stereographic' 3 spherePole).symm y = x :=
    (stereographic' 3 spherePole).left_inv (by
      simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hxne)
  have hheight := sphereStereo_height y
  have hy0 : ((stereographic' 3 spherePole).symm y).val 0 = 0 := by rw [hy]; exact hx
  rw [hy0] at hheight
  have hi : 0 < (‖y‖ ^ 2 + 4)⁻¹ := inv_pos.mpr (by positivity)
  have hnum : ‖y‖ ^ 2 - 4 = 0 := by
    rcases mul_eq_zero.mp hheight.symm with h | h
    · exact False.elim ((ne_of_gt hi) h)
    · exact h
  have hnorm : ‖y‖ = 2 := by
    have hsq : ‖y‖ ^ 2 = 2 ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg y) (by norm_num : (0 : ℝ) ≤ 2)).mp hsq
  let z : DifferentialGeometry.Topology.Manifold.Sphere.S2 := ⟨(2 : ℝ)⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm]
    rw [norm_smul, Real.norm_eq_abs, hnorm]
    norm_num⟩
  refine ⟨z, ?_⟩
  rw [sphereTubeMap_zero]
  change (stereographic' 3 spherePole).symm ((2 : ℝ) • ((2 : ℝ)⁻¹ • y)) = x
  rw [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact hy

private theorem sphereCollar_zero_image :
    sphereCollar '' (univ ×ˢ ({0} : Set ℝ)) = {x : DifferentialGeometry.Topology.Manifold.Sphere.S3 | (x.val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 = 0} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [sphereCollar_apply]
    rw [mem_prod] at hp
    have hp2 : p.2 = 0 := hp.2
    have hp' : p = (p.1, 0) := Prod.ext rfl hp2
    rw [hp']
    exact sphereTubeMap_zero_height p.1
  · intro hx
    obtain ⟨z, hz⟩ := sphereTubeMap_zero_surjective x hx
    refine ⟨(z, 0), ?_, ?_⟩
    · exact ⟨mem_univ _, mem_singleton 0⟩
    · rw [sphereCollar_apply, hz]

private theorem hemisphereMap_interiors_disjoint :
    Disjoint (interior (range (hemisphereMap false)))
      (interior (range (hemisphereMap true))) := by
  rw [← (hemisphereMap_isSmoothEmbedding false).image_interior_eq_interior_range (by simp),
    ← (hemisphereMap_isSmoothEmbedding true).image_interior_eq_interior_range (by simp)]
  rw [disjoint_left]
  rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
  have hxneg := hemisphereMap_height_neg hx
  have hzpos := hemisphereMap_height_pos hz
  rw [hxy] at hxneg
  rw [← hzy] at hxneg
  linarith

theorem sphere_hemisphere_decomposition :
    ∃ Pminus Pplus : ClosedCell 3 → DifferentialGeometry.Topology.Manifold.Sphere.S3,
      IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ Pminus ∧
      IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ Pplus ∧
      range Pminus ∪ range Pplus = univ ∧
      Disjoint (interior (range Pminus)) (interior (range Pplus)) ∧
      range Pminus ∩ range Pplus = {x : DifferentialGeometry.Topology.Manifold.Sphere.S3 | (x.val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 = 0} ∧
      ∃ Φ : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
        (DifferentialGeometry.Topology.Manifold.Sphere.S2 × ℝ) DifferentialGeometry.Topology.Manifold.Sphere.S3 ∞,
        Φ.source = univ ×ˢ Set.Ioo (-1) 1 ∧
        Φ '' (univ ×ˢ ({0} : Set ℝ)) = {x : DifferentialGeometry.Topology.Manifold.Sphere.S3 | (x.val : DifferentialGeometry.Topology.Manifold.Sphere.E4) 0 = 0} :=
  ⟨hemisphereMap false, hemisphereMap true,
    hemisphereMap_isSmoothEmbedding false, hemisphereMap_isSmoothEmbedding true,
    hemisphereMap_cover, hemisphereMap_interiors_disjoint,
    hemisphereMap_inter_eq_equator, sphereCollar, sphereCollar_source,
    sphereCollar_zero_image⟩

end DifferentialGeometry.Topology.Manifold
