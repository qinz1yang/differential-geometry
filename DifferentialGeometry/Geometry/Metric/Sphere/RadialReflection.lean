module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Analysis.Calculus.InnerProductSpace.Radial
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Intrinsic
public import DifferentialGeometry.Topology.Manifold.SphereOrientation
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.Finsupp.SMulWithZero
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

noncomputable section

open Set Function Metric
open scoped Topology InnerProductSpace Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def unitVector (x : E) (hx : x ≠ 0) : Metric.sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

@[simp]
theorem unitVector_val (x : E) (hx : x ≠ 0) :
    ((unitVector x hx : Metric.sphere (0 : E) 1) : E) = ‖x‖⁻¹ • x := rfl

theorem norm_unitVector (x : E) (hx : x ≠ 0) :
    ‖((unitVector x hx : Metric.sphere (0 : E) 1) : E)‖ = 1 := by
  rw [unitVector_val, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg x),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem smul_unitVector (x : E) (hx : x ≠ 0) :
    ‖x‖ • ((unitVector x hx : Metric.sphere (0 : E) 1) : E) = x := by
  rw [unitVector_val, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem unitVector_eq_of_smul_eq {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : r • ((unitVector x hx : Metric.sphere (0 : E) 1) : E) =
      s • ((unitVector y hy : Metric.sphere (0 : E) 1) : E)) :
    unitVector x hx = unitVector y hy := by
  have hrs : r = s := by
    have h1 : ‖r • ((unitVector x hx : Metric.sphere (0 : E) 1) : E)‖ =
        ‖s • ((unitVector y hy : Metric.sphere (0 : E) 1) : E)‖ := by rw [h]
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_unitVector, mul_one,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs, norm_unitVector, mul_one] at h1
  have h2 := h
  rw [hrs] at h2
  have h3 := congrArg (fun w : E => s⁻¹ • w) h2
  exact Subtype.ext (by
    simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_smul] using h3)

abbrev shell (R : ℝ) : Set E := {x | 0 < ‖x‖ ∧ ‖x‖ < R}

abbrev Shell (R : ℝ) := {x : E // x ∈ shell R}

omit [NormedSpace ℝ E] in
theorem isOpen_shell (R : ℝ) : IsOpen (shell (E := E) R) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

noncomputable def shellReflect
    (a : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1) (R : ℝ) (x : E) : E := by
  classical
  exact if hx : x = 0 then 0 else
    (R - ‖x‖) • ((a (unitVector x hx) : Metric.sphere (0 : E) 1) : E)

@[simp]
theorem shellReflect_of_ne
    (a : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1) (R : ℝ)
    {x : E} (hx : x ≠ 0) :
    shellReflect a R x =
      (R - ‖x‖) • ((a (unitVector x hx) : Metric.sphere (0 : E) 1) : E) := by
  classical
  rw [shellReflect]
  exact dite_eq_right hx

@[simp]
theorem shellReflect_zero
    (a : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1) (R : ℝ) :
    shellReflect a R 0 = 0 := by
  classical
  rw [shellReflect]
  exact dite_eq_left rfl

theorem norm_shellReflect_of_mem
    (a : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1) {R : ℝ} {x : E}
    (hx : x ∈ shell R) : ‖shellReflect a R x‖ = R - ‖x‖ := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hx.1)
  rw [shellReflect_of_ne a R hx0, norm_smul, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hx.2)]
  rw [show ‖((a (unitVector x hx0) : Metric.sphere (0 : E) 1) : E)‖ = 1 by
    simpa only [Metric.mem_sphere, dist_zero_right] using (a (unitVector x hx0)).2]
  ring

theorem shellReflect_mapsTo
    (a : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1) {R : ℝ} (_hR : 0 < R) :
    MapsTo (shellReflect a R) (shell R) (shell R) := by
  intro x hx
  constructor
  · rw [norm_shellReflect_of_mem a hx]
    linarith [hx.2]
  · rw [norm_shellReflect_of_mem a hx]
    linarith [hx.1]

theorem unitVector_shellReflect
    (a : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1) {R : ℝ} {x : E}
    (hx : x ∈ shell R) :
    unitVector (shellReflect a R x) (norm_ne_zero_iff.mp (by
      rw [norm_shellReflect_of_mem a hx]
      linarith [hx.2])) = a (unitVector x (norm_ne_zero_iff.mp (ne_of_gt hx.1))) := by
  apply Subtype.ext
  rw [unitVector_val, shellReflect_of_ne a R (norm_ne_zero_iff.mp (ne_of_gt hx.1))]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx.2)]
  rw [show ‖((a (unitVector x (norm_ne_zero_iff.mp (ne_of_gt hx.1))) :
      Metric.sphere (0 : E) 1) : E)‖ = 1 by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      (a (unitVector x (norm_ne_zero_iff.mp (ne_of_gt hx.1)))).2]
  rw [mul_one, smul_smul, inv_mul_cancel₀ (by linarith [hx.2]), one_smul]

theorem shellReflect_symm_shellReflect
    (a : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1) {R : ℝ} (hR : 0 < R)
    {x : E} (hx : x ∈ shell R) :
    shellReflect a.symm R (shellReflect a R x) = x := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hx.1)
  have hy : shellReflect a R x ∈ shell R := shellReflect_mapsTo a hR hx
  have hy0 : shellReflect a R x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hy.1)
  rw [shellReflect_of_ne a.symm R hy0, norm_shellReflect_of_mem a hx]
  rw [unitVector_shellReflect a hx]
  rw [show R - (R - ‖x‖) = ‖x‖ by ring]
  rw [a.symm_apply_apply]
  exact smul_unitVector x hx0

theorem shellReflect_shellReflect_symm
    (a : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1) {R : ℝ} (hR : 0 < R)
    {x : E} (hx : x ∈ shell R) :
    shellReflect a R (shellReflect a.symm R x) = x := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hx.1)
  have hy : shellReflect a.symm R x ∈ shell R := shellReflect_mapsTo a.symm hR hx
  have hy0 : shellReflect a.symm R x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hy.1)
  rw [shellReflect_of_ne a R hy0, norm_shellReflect_of_mem a.symm hx]
  rw [unitVector_shellReflect a.symm hx]
  rw [show R - (R - ‖x‖) = ‖x‖ by ring]
  rw [a.apply_symm_apply]
  exact smul_unitVector x hx0

theorem continuousOn_shellReflect
    (a : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1) (R : ℝ) :
    ContinuousOn (shellReflect a R) (shell R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let u : Shell R → E := fun x => x.1
  have hu : Continuous u := continuous_subtype_val
  have hbase : Continuous (fun x : Shell R => ‖u x‖⁻¹ • u x) :=
    (hu.norm.inv₀ fun x => norm_ne_zero_iff.mpr
      (norm_ne_zero_iff.mp (ne_of_gt x.2.1))).smul hu
  have hmem : ∀ x : Shell R, ‖x.1‖⁻¹ • x.1 ∈ Metric.sphere (0 : E) 1 := by
    intro x
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (by
        exact norm_ne_zero_iff.mp (ne_of_gt x.2.1)))]
  have hsphere : Continuous (fun z : Metric.sphere (0 : E) 1 => z.1) :=
    continuous_subtype_val
  have hunit : Continuous (fun x : Shell R =>
      (a ⟨‖x.1‖⁻¹ • x.1, hmem x⟩ : Metric.sphere (0 : E) 1).1) :=
    hsphere.comp (a.continuous.comp (hbase.subtype_mk hmem))
  have hmain : Continuous (fun x : Shell R =>
      (R - ‖x.1‖) • (a ⟨‖x.1‖⁻¹ • x.1, hmem x⟩ :
        Metric.sphere (0 : E) 1).1) :=
    (continuous_const.sub hu.norm).smul hunit
  convert hmain using 1
  funext x
  have hx0 : x.1 ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt x.2.1)
  have hs : (⟨‖x.1‖⁻¹ • x.1, hmem x⟩ : Metric.sphere (0 : E) 1) =
      unitVector x.1 hx0 := by
    apply Subtype.ext
    rw [unitVector_val]
  rw [Set.domRestrict_apply, shellReflect_of_ne a R hx0, hs]

theorem isOpen_shellReflect_image
    (a : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1) {R : ℝ} (hR : 0 < R)
    {W : Set (Shell R)} (hW : IsOpen W) :
    IsOpen (shellReflect a R '' (Subtype.val '' W)) := by
  have hWz : IsOpen (Subtype.val '' W) := (isOpen_shell R).isOpenMap_subtype_val W hW
  have hpre : IsOpen (shell R ∩ (shellReflect a.symm R) ⁻¹' (Subtype.val '' W)) :=
    (continuousOn_shellReflect a.symm R).isOpen_inter_preimage (isOpen_shell R) hWz
  have hset : shellReflect a R '' (Subtype.val '' W) =
      shell R ∩ (shellReflect a.symm R) ⁻¹' (Subtype.val '' W) := by
    ext y
    constructor
    · rintro ⟨x, hxW, rfl⟩
      obtain ⟨x', hxW', rfl⟩ := hxW
      have hx : (x' : E) ∈ shell (E := E) R := x'.2
      refine ⟨shellReflect_mapsTo a hR hx, ?_⟩
      exact ⟨x', hxW', (shellReflect_symm_shellReflect a hR hx).symm⟩
    · rintro ⟨hy, ⟨x, hxW, hxy⟩⟩
      refine ⟨(x : E), ⟨x, hxW, rfl⟩, ?_⟩
      rw [hxy]
      exact shellReflect_shellReflect_symm a hR hy
  rw [hset]
  exact hpre




abbrev csModel : Type := EuclideanSpace ℝ (Fin 3)

abbrev csSphere : Type := Metric.sphere (0 : csModel) 1

noncomputable def unitVecFun (x : csModel) : csSphere :=
  if hx : x = 0 then ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right]
    simp⟩
  else unitVector x hx

private theorem unitVecFun_of_ne {x : csModel} (hx : x ≠ 0) :
    unitVecFun x = unitVector x hx := by
  simp only [unitVecFun, dite_eq_right hx]

noncomputable def shellReflectPoint (a : csSphere ≃ₜ csSphere) (x : csModel) : csModel :=
  (2 - ‖x‖) • ((a (unitVecFun x) : csSphere) : csModel)

private theorem radial_norm_inv_self {y : csModel} (hy : y ≠ 0) :
    ‖((‖y‖)⁻¹ • y : csModel)‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg y),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

private theorem hasFDerivAt_norm_aux {y : csModel} (hy : y ≠ 0) :
    HasFDerivAt (fun x : csModel => ‖x‖) (innerSL ℝ ((‖y‖)⁻¹ • y)) y := by
  have hsq : HasFDerivAt (fun x : csModel => ‖x‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖y‖ ^ 2))) (‖y‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  have hcomp := hsqrt.hasFDerivAt.comp y hsq
  have hfun : (Real.sqrt ∘ fun x : csModel => ‖x‖ ^ 2) = fun x : csModel => ‖x‖ := by
    funext x
    exact Real.sqrt_sq (norm_nonneg x)
  rw [hfun] at hcomp
  have hf' : ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt (‖y‖ ^ 2))) ∘SL
      (2 • innerSL ℝ y) = innerSL ℝ ((‖y‖)⁻¹ • y) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_apply]
    rw [Real.sqrt_sq (norm_nonneg y), nsmul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hf'] at hcomp
  exact hcomp


private theorem fderiv_radial_self {y : csModel} (hy : y ≠ 0) :
    fderiv ℝ (fun x : csModel => ‖x‖⁻¹ • x) y (‖y‖⁻¹ • y) = 0 := by
  rw [DifferentialGeometry.Analysis.fderiv_normalize_apply hy]
  have hinner : inner ℝ y (‖y‖⁻¹ • y) = ‖y‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hy]
  rw [hinner, smul_smul, smul_smul]
  have hcoef : ‖y‖⁻¹ * ‖y‖⁻¹ = (‖y‖ ^ 3)⁻¹ * ‖y‖ := by
    field_simp [norm_ne_zero_iff.mpr hy]
  rw [hcoef, sub_self]

private theorem fderiv_radial_eq_of_orthogonal {y v : csModel} (hy : y ≠ 0)
    (hv : inner ℝ (‖y‖⁻¹ • y) v = 0) :
    fderiv ℝ (fun x : csModel => ‖x‖⁻¹ • x) y v = ‖y‖⁻¹ • v := by
  rw [DifferentialGeometry.Analysis.fderiv_normalize_apply hy]
  have hyv : inner ℝ y v = 0 := by
    rw [real_inner_smul_left] at hv
    exact (mul_eq_zero.mp hv).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hy))
  rw [hyv, zero_smul, smul_zero, sub_zero]

private local instance : Fact (Module.finrank ℝ csModel = 2 + 1) := ⟨by simp⟩

private theorem contMDiffAt_unitVecFun_self (x : csModel) (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, csModel) (𝓡 2) ∞ (fun y : csModel => unitVecFun y) x := by
  set U : TopologicalSpace.Opens csModel := ⟨{y | y ≠ 0}, isOpen_ne⟩ with hU
  have hbase : ContMDiff 𝓘(ℝ, csModel) 𝓘(ℝ, csModel) ∞
      (fun y : U => (‖(y : csModel)‖)⁻¹ • (y : csModel)) := by
    intro y
    exact (contMDiffAt_subtype_iff (U := U) (f := fun z : csModel => (‖z‖)⁻¹ • z)
      (x := y)).mpr (contMDiffAt_iff_contDiffAt.mpr
      (((contDiffAt_norm ℝ y.2).inv (norm_ne_zero_iff.mpr y.2)).smul
        (contDiffAt_id (x := (y : csModel)))))
  have hmem : ∀ y : U, (‖(y : csModel)‖)⁻¹ • (y : csModel) ∈ Metric.sphere (0 : csModel) 1 := by
    intro y
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)]
  have hsphere := hbase.codRestrict_sphere (n := 2) hmem
  have heq : (Set.codRestrict (fun y : U => (‖(y : csModel)‖)⁻¹ • (y : csModel))
        (Metric.sphere (0 : csModel) 1) hmem :
        U → csSphere) = fun y : U => unitVecFun (y : csModel) := by
    funext y
    rw [unitVecFun_of_ne y.2]
    rfl
  have h1 : ContMDiff 𝓘(ℝ, csModel) (𝓡 2) ∞ (fun y : U => unitVecFun (y : csModel)) := by
    rw [← heq]
    exact hsphere
  exact contMDiffAt_subtype_iff.mp (h1.contMDiffAt (x := (⟨x, hx⟩ : U)))

private theorem contMDiffOn_sphereReflectCoe (a : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere) :
    ContMDiffOn 𝓘(ℝ, csModel) 𝓘(ℝ, csModel) ∞
      (fun x : csModel => ((a (unitVecFun x) : csSphere) : csModel)) {x | x ≠ 0} := by
  intro x hx
  have h1 : ContMDiffAt 𝓘(ℝ, csModel) (𝓡 2) ∞ (fun y : csModel => a (unitVecFun y)) x :=
    ContMDiffAt.comp x a.contMDiff.contMDiffAt (contMDiffAt_unitVecFun_self x hx)
  have h2 : ContMDiffAt 𝓘(ℝ, csModel) 𝓘(ℝ, csModel) ∞
      (fun y : csModel => ((a (unitVecFun y) : csSphere) : csModel)) x :=
    ContMDiffAt.comp x (contMDiff_coe_sphere (n := 2)).contMDiffAt h1
  exact h2.contMDiffWithinAt

private theorem unitVecFun_coe_eventuallyEq {y : csModel} (hy : y ≠ 0) :
    ((↑) : csSphere → csModel) ∘ unitVecFun =ᶠ[𝓝 y] (fun x : csModel => (‖x‖)⁻¹ • x) := by
  refine Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hy) fun x hx => ?_
  rw [Function.comp_apply, unitVecFun_of_ne hx]
  rfl

private theorem mvfderiv_unitVecFun_eq_radial {y : csModel} (hy : y ≠ 0) (v : csModel) :
    dIncl (n := 2) (unitVecFun y) (mfderiv (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y v)
      = fderiv ℝ (fun x : csModel => (‖x‖)⁻¹ • x) y v := by
  have hu : MDifferentiableAt (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y :=
    (contMDiffAt_unitVecFun_self y hy).mdifferentiableAt (by simp)
  have hincl : MDifferentiableAt (𝓡 2) (𝓡 3) ((↑) : csSphere → csModel) (unitVecFun y) :=
    (contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply (x := y) hincl hu v
  rw [Filter.EventuallyEq.mfderiv_eq (unitVecFun_coe_eventuallyEq hy)] at hc
  rw [mfderiv_eq_fderiv] at hc
  change mfderiv (𝓡 2) (𝓡 3) ((↑) : csSphere → csModel) (unitVecFun y)
      (mfderiv (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y v)
      = fderiv ℝ (fun x : csModel => (‖x‖)⁻¹ • x) y v
  exact hc.symm

theorem dIncl_unitVecFun_injective (y : csModel) :
    Function.Injective (dIncl (n := 2) (unitVecFun y)) := by
  have h := injective_mvfderiv_subtypeVal_sphere (n := 2) (unitVecFun y)
  have hd : dIncl (n := 2) (unitVecFun y)
      = mvfderiv (𝓡 2) ((↑) : csSphere → csModel) (unitVecFun y) := rfl
  rwa [hd]

private theorem coe_unitVecFun_eq {y : csModel} (hy : y ≠ 0) :
    ((unitVecFun y : csSphere) : csModel) = (‖y‖)⁻¹ • y := by
  rw [unitVecFun_of_ne hy]
  rfl

private theorem mfderiv_unitVecFun_self {y : csModel} (hy : y ≠ 0) :
    mfderiv (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y ((‖y‖)⁻¹ • y) = 0 := by
  refine dIncl_unitVecFun_injective y ?_
  rw [map_zero, mvfderiv_unitVecFun_eq_radial hy, fderiv_radial_self hy]

private theorem mfderiv_unitVecFun_eq_smul {y : csModel} (hy : y ≠ 0)
    (b : TangentSpace (𝓡 2) (unitVecFun y)) :
    mfderiv (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y (dIncl (n := 2) (unitVecFun y) b)
      = (‖y‖)⁻¹ • b := by
  refine dIncl_unitVecFun_injective y ?_
  rw [mvfderiv_unitVecFun_eq_radial hy,
    fderiv_radial_eq_of_orthogonal hy (v := dIncl (n := 2) (unitVecFun y) b) ?_,
    map_smul]
  rw [← coe_unitVecFun_eq hy]
  exact dIncl_orth (n := 2) (unitVecFun y) b

variable (a : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere)

noncomputable def pushCoe : csModel → csModel :=
  fun x => ((a (unitVecFun x) : csSphere) : csModel)

theorem mfderiv_pushCoe_apply {y : csModel} (hy : y ≠ 0) (v : csModel) :
    mfderiv (𝓘(ℝ, csModel)) (𝓡 3) (pushCoe a) y v =
      dIncl (n := 2) (a (unitVecFun y))
        (mfderiv (𝓡 2) (𝓡 2) a (unitVecFun y)
          (mfderiv (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y v)) := by
  have hu : MDifferentiableAt (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y :=
    (contMDiffAt_unitVecFun_self y hy).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt (𝓡 2) (𝓡 2) a (unitVecFun y) :=
    a.contMDiff.mdifferentiableAt (by simp)
  have hincl : MDifferentiableAt (𝓡 2) (𝓡 3) (Subtype.val : csSphere → csModel)
      (a (unitVecFun y)) :=
    (contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply (x := y) hincl (ha.comp y hu) v
  have h2 := mfderiv_comp_apply (x := y) ha hu v
  rw [h2] at h1
  have hfun : (Subtype.val : csSphere → csModel) ∘ (a ∘ unitVecFun) = pushCoe a := rfl
  rw [hfun] at h1
  exact h1

private theorem fderiv_pushCoe_self {y : csModel} (hy : y ≠ 0) :
    fderiv ℝ (pushCoe a) y ((‖y‖)⁻¹ • y) = 0 := by
  have h := mfderiv_pushCoe_apply a hy ((‖y‖)⁻¹ • y)
  rw [mfderiv_unitVecFun_self hy, map_zero] at h
  simp only [mfderiv_eq_fderiv, map_zero] at h
  exact h

private theorem fderiv_pushCoe_dIncl {y : csModel} (hy : y ≠ 0)
    (b : TangentSpace (𝓡 2) (unitVecFun y)) :
    fderiv ℝ (pushCoe a) y (dIncl (n := 2) (unitVecFun y) b) =
      (‖y‖)⁻¹ • dIncl (n := 2) (a (unitVecFun y))
        (mfderiv (𝓡 2) (𝓡 2) a (unitVecFun y) b) := by
  have h := mfderiv_pushCoe_apply a hy (dIncl (n := 2) (unitVecFun y) b)
  rw [mfderiv_unitVecFun_eq_smul hy b] at h
  simp only [mfderiv_eq_fderiv, map_smul] at h
  exact h

private theorem differentiableAt_pushCoe {y : csModel} (hy : y ≠ 0) :
    DifferentiableAt ℝ (pushCoe a) y := by
  have hu : MDifferentiableAt (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y :=
    (contMDiffAt_unitVecFun_self y hy).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt (𝓡 2) (𝓡 2) a (unitVecFun y) :=
    a.contMDiff.mdifferentiableAt (by simp)
  have hincl : MDifferentiableAt (𝓡 2) (𝓡 3) (Subtype.val : csSphere → csModel)
      (a (unitVecFun y)) :=
    (contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt (by simp)
  have hmd : MDifferentiableAt (𝓘(ℝ, csModel)) (𝓡 3) (pushCoe a) y :=
    hincl.comp y (ha.comp y hu)
  rwa [mdifferentiableAt_iff_differentiableAt] at hmd

private theorem hasFDerivAt_pushCoe {y : csModel} (hy : y ≠ 0) :
    HasFDerivAt (pushCoe a) (fderiv ℝ (pushCoe a) y) y :=
  (differentiableAt_pushCoe a hy).hasFDerivAt

private theorem hasFDerivAt_shellReflectPoint {y : csModel} (hy : y ≠ 0) :
    HasFDerivAt (shellReflectPoint a.toHomeomorph)
      ((2 - ‖y‖) • fderiv ℝ (pushCoe a) y +
        (-(innerSL ℝ ((‖y‖)⁻¹ • y))).smulRight (pushCoe a y)) y := by
  have h1 : HasFDerivAt (fun x : csModel => 2 - ‖x‖) (-(innerSL ℝ ((‖y‖)⁻¹ • y))) y := by
    have h := (hasFDerivAt_const (c := (2 : ℝ)) y).sub (hasFDerivAt_norm_aux hy)
    rw [zero_sub] at h
    refine h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
    funext x
    rfl
  have h2 := hasFDerivAt_pushCoe a hy
  have h := h1.smul h2
  have hfun : ((fun x : csModel => 2 - ‖x‖) • pushCoe a) = shellReflectPoint a.toHomeomorph := by
    funext x
    rw [shellReflectPoint]
    rfl
  exact h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)

private theorem fderiv_shellReflectPoint_self {y : csModel} (hy : y ≠ 0) :
    fderiv ℝ (shellReflectPoint a.toHomeomorph) y ((‖y‖)⁻¹ • y) = - pushCoe a y := by
  have hinner : ⟪((‖y‖)⁻¹ • y : csModel), ((‖y‖)⁻¹ • y : csModel)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_mul_norm, radial_norm_inv_self hy, mul_one]
  rw [(hasFDerivAt_shellReflectPoint a hy).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, neg_apply, fderiv_pushCoe_self a hy, smul_zero, zero_add, hinner,
    neg_one_smul]

theorem fderiv_shellReflectPoint_dIncl {y : csModel} (hy : y ≠ 0)
    (b : TangentSpace (𝓡 2) (unitVecFun y)) :
    fderiv ℝ (shellReflectPoint a.toHomeomorph) y (dIncl (n := 2) (unitVecFun y) b) =
      ((2 - ‖y‖) * (‖y‖)⁻¹) • dIncl (n := 2) (a (unitVecFun y))
        (mfderiv (𝓡 2) (𝓡 2) a (unitVecFun y) b) := by
  have hinner : ⟪((‖y‖)⁻¹ • y : csModel), dIncl (n := 2) (unitVecFun y) b⟫_ℝ = 0 := by
    rw [← coe_unitVecFun_eq hy]
    exact dIncl_orth (n := 2) (unitVecFun y) b
  rw [(hasFDerivAt_shellReflectPoint a hy).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, neg_apply, fderiv_pushCoe_dIncl a hy b, hinner, neg_zero, zero_smul,
    add_zero, smul_smul]

private noncomputable def stdBasis : Module.Basis (Fin 3) ℝ csModel :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private theorem det_stdBasis_apply (v : Fin 3 → csModel) :
    (stdBasis).det v = Matrix.det (fun i j : Fin 3 => (v j) i) :=
  Module.Basis.det_apply (e := stdBasis) v

private theorem sphereOutwardDeterminant_ne_zero_aux (x : csSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) :
    sphereOutwardDeterminant 2 x b ≠ 0 := by
  classical
  have hne : (x : csModel) ≠ 0 := by
    intro h
    have hmem := x.2
    rw [h] at hmem
    simp at hmem
  have hnorm : ‖(x : csModel)‖ = 1 := by
    have h := Metric.mem_sphere.mp x.2
    simpa only [dist_zero_right] using h
  let frame : Fin 3 → csModel := fun j =>
    Fin.cases (x : csModel) (fun k => dIncl (n := 2) x (b k)) j
  let Φ : csModel →ₗ[ℝ] csModel := stdBasis.constr ℝ frame
  have hΦ : ∀ j, Φ (stdBasis j) = frame j := fun j => stdBasis.constr_basis ℝ frame j
  have hdet : stdBasis.det frame = LinearMap.det Φ := by
    have h := Module.Basis.det_comp stdBasis Φ stdBasis
    rw [show (Φ ∘ stdBasis) = frame from funext fun j => hΦ j,
      Module.Basis.det_self, mul_one] at h
    exact h
  have hdet2 : sphereOutwardDeterminant 2 x b = LinearMap.det Φ := by
    rw [← hdet, det_stdBasis_apply]
    congr 1
  rw [hdet2]
  intro hzero
  have hker : LinearMap.ker Φ ≠ ⊥ :=
    (LinearMap.det_eq_zero_iff_ker_ne_bot (f := Φ)).mp hzero
  apply hker
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hrepr : u = ∑ i : Fin 3, (stdBasis.repr u) i • stdBasis i :=
    (stdBasis.sum_repr u).symm
  have hΦu : Φ u = (stdBasis.repr u) 0 • (x : csModel) +
      dIncl (n := 2) x
        (∑ k : Fin 2, (stdBasis.repr u) (Fin.succ k) • b k) := by
    calc Φ u = Φ (∑ i : Fin 3, (stdBasis.repr u) i • stdBasis i) := by conv_lhs => rw [hrepr]
      _ = ∑ i : Fin 3, (stdBasis.repr u) i • Φ (stdBasis i) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
      _ = (stdBasis.repr u) 0 • (x : csModel) +
            ∑ k : Fin 2, (stdBasis.repr u) (Fin.succ k) •
              dIncl (n := 2) x (b k) := by
            rw [Fin.sum_univ_succ]
            simp only [hΦ, frame, Fin.cases_zero, Fin.cases_succ]
      _ = (stdBasis.repr u) 0 • (x : csModel) +
            dIncl (n := 2) x
              (∑ k : Fin 2, (stdBasis.repr u) (Fin.succ k) • b k) := by
            rw [map_sum]
            simp only [map_smul]
  have hzero' : (stdBasis.repr u) 0 • (x : csModel) +
      dIncl (n := 2) x
        (∑ k : Fin 2, (stdBasis.repr u) (Fin.succ k) • b k) = 0 := by
    rw [← hΦu, hu]
  have h0 : (stdBasis.repr u) 0 = 0 := by
    have h := congrArg (fun z : csModel => ⟪(x : csModel), z⟫_ℝ) hzero'
    simp only [inner_add_right, inner_smul_right] at h
    rw [real_inner_self_eq_norm_mul_norm, hnorm, mul_one,
      dIncl_orth (n := 2) x, add_zero] at h
    simpa using h
  have htail : ∑ k : Fin 2, (stdBasis.repr u) (Fin.succ k) • b k = 0 := by
    have hz : dIncl (n := 2) x
        (∑ k : Fin 2, (stdBasis.repr u) (Fin.succ k) • b k) = 0 := by
      have h := hzero'
      rw [h0, zero_smul, zero_add] at h
      exact h
    exact injective_mvfderiv_subtypeVal_sphere (n := 2) x (by rw [map_zero]; exact hz)
  have hall : ∀ k : Fin 2, (stdBasis.repr u) (Fin.succ k) = 0 := by
    intro k
    have hmap := congrArg (fun w => b.repr w k) htail
    rw [map_sum, map_zero] at hmap
    simp only [map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul] at hmap
    have hval : (∑ l : Fin 2, (stdBasis.repr u) (Fin.succ l) *
        (Finsupp.single l (1 : ℝ)) k) = (stdBasis.repr u) (Fin.succ k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl
        rw [Finsupp.single_eq_of_ne hl.symm, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [hval] at hmap
    simpa using hmap
  rw [hrepr, Fin.sum_univ_succ, h0, zero_smul, zero_add]
  exact Finset.sum_eq_zero fun k _ => by rw [hall k, zero_smul]

private theorem det_fderiv_shellReflectPoint_pos (a : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere)
    (ha : a.preservesOrientation (sphereOrientation 2 (by decide))
      (sphereOrientation 2 (by decide)).opposite)
    {y : csModel} (hrpos : 0 < ‖y‖) (hy2 : ‖y‖ < 2) :
    0 < LinearMap.det (fderiv ℝ (shellReflectPoint a.toHomeomorph) y : csModel →ₗ[ℝ] csModel) := by
  classical
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hrpos)
  have h2r : 0 < 2 - ‖y‖ := by linarith
  set o : ManifoldOrientation (𝓡 2) csSphere 2 := sphereOrientation 2 (by decide) with ho
  have hfin : Module.Finite ℝ (TangentSpace (𝓡 2) (unitVecFun y)) := by
    change Module.Finite ℝ (EuclideanSpace ℝ (Fin 2))
    infer_instance
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace (𝓡 2) (unitVecFun y)) := by
    change Fintype.card (Fin 2) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))
    simp
  let b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (unitVecFun y)) :=
    Orientation.someBasis (o.orientation (unitVecFun y)) hcard
  have hb : b.orientation = o.orientation (unitVecFun y) := Orientation.someBasis_orientation _ _
  have hpos : 0 < sphereOutwardDeterminant 2 (unitVecFun y) b :=
    (sphereOrientation_characterization 2 (by decide) (unitVecFun y) b).mp hb
  let A : TangentSpace (𝓡 2) (unitVecFun y) ≃ₗ[ℝ] TangentSpace (𝓡 2) (a (unitVecFun y)) :=
    (a.mfderivToContinuousLinearEquiv (by simp) (unitVecFun y)).toLinearEquiv
  let c : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (a (unitVecFun y))) := b.map A
  have hc : ∀ k : Fin 2, c k = mfderiv (𝓡 2) (𝓡 2) a (unitVecFun y) (b k) := by
    intro k
    rw [show c k = A (b k) from Module.Basis.map_apply b A k]
    exact congrArg (fun (L : TangentSpace (𝓡 2) (unitVecFun y) →L[ℝ]
      TangentSpace (𝓡 2) (a (unitVecFun y))) => L (b k))
      (Diffeomorph.mfderivToContinuousLinearEquiv_coe a (by simp))
  have hmapc : Orientation.map (Fin 2) A (o.orientation (unitVecFun y)) = c.orientation := by
    rw [← hb]
    exact (Module.Basis.orientation_map b A).symm
  have hne : c.orientation ≠ o.orientation (a (unitVecFun y)) := by
    rw [← hmapc, ha (unitVecFun y)]
    exact fun h => Module.Ray.ne_neg_self (o.orientation (a (unitVecFun y))) h.symm
  have hneg : sphereOutwardDeterminant 2 (a (unitVecFun y)) c < 0 := by
    have hnot : ¬ 0 < sphereOutwardDeterminant 2 (a (unitVecFun y)) c := fun h =>
      hne ((sphereOrientation_characterization 2 (by decide) (a (unitVecFun y)) c).mpr h)
    exact lt_of_le_of_ne (le_of_not_gt hnot)
      (sphereOutwardDeterminant_ne_zero_aux (a (unitVecFun y)) c)
  let xframe : Fin 3 → csModel := fun j => Fin.cases ((unitVecFun y : csSphere) : csModel)
    (fun k => NormedSpace.fromTangentSpace (((unitVecFun y : csSphere) : csModel))
      (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : csSphere → csModel) (unitVecFun y) (b k))) j
  let rframe : Fin 3 → csModel := fun j => Fin.cases ((a (unitVecFun y) : csSphere) : csModel)
    (fun k => NormedSpace.fromTangentSpace (((a (unitVecFun y) : csSphere) : csModel))
      (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : csSphere → csModel) (a (unitVecFun y)) (c k))) j
  have hxdet : stdBasis.det xframe = sphereOutwardDeterminant 2 (unitVecFun y) b := by
    rw [det_stdBasis_apply]
    rfl
  have hrdet : stdBasis.det rframe = sphereOutwardDeterminant 2 (a (unitVecFun y)) c := by
    rw [det_stdBasis_apply]
    rfl
  let d : Fin 3 → ℝ := Fin.cases (-1) (fun _ => (2 - ‖y‖) * (‖y‖)⁻¹)
  have hframe : ((fderiv ℝ (shellReflectPoint a.toHomeomorph) y : csModel →ₗ[ℝ] csModel)) ∘ xframe =
      fun j => d j • rframe j := by
    funext j
    refine Fin.cases ?_ ?_ j
    · change (fderiv ℝ (shellReflectPoint a.toHomeomorph) y)
          (((unitVecFun y : csSphere) : csModel)) =
        d 0 • ((a (unitVecFun y) : csSphere) : csModel)
      rw [coe_unitVecFun_eq hy, fderiv_shellReflectPoint_self a hy]
      simp [d, pushCoe]
    · intro k
      change (fderiv ℝ (shellReflectPoint a.toHomeomorph) y)
          (dIncl (n := 2) (unitVecFun y) (b k)) =
        d (Fin.succ k) • dIncl (n := 2) (a (unitVecFun y)) (c k)
      rw [fderiv_shellReflectPoint_dIncl a hy (b k), ← hc k]
      simp only [d, Fin.cases_succ]
  have hprod : (∏ j : Fin 3, d j) = -(((2 - ‖y‖) * (‖y‖)⁻¹)) ^ 2 := by
    simp only [d, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  have hkey : LinearMap.det (fderiv ℝ (shellReflectPoint a.toHomeomorph) y : csModel →ₗ[ℝ] csModel) * stdBasis.det xframe =
      -(((2 - ‖y‖) * (‖y‖)⁻¹)) ^ 2 * stdBasis.det rframe := by
    rw [← Module.Basis.det_comp stdBasis
      (fderiv ℝ (shellReflectPoint a.toHomeomorph) y : csModel →ₗ[ℝ] csModel) xframe, hframe,
      AlternatingMap.map_smul_univ, hprod]
    rfl
  have hcpos : 0 < (2 - ‖y‖) * (‖y‖)⁻¹ := mul_pos h2r (inv_pos.mpr hrpos)
  have hP : 0 < stdBasis.det xframe := by rw [hxdet]; exact hpos
  have hR : stdBasis.det rframe < 0 := by rw [hrdet]; exact hneg
  have hrhs : 0 < -(((2 - ‖y‖) * (‖y‖)⁻¹)) ^ 2 * stdBasis.det rframe := by
    have h1 : -(((2 - ‖y‖) * (‖y‖)⁻¹)) ^ 2 < 0 := by
      have h2 : 0 < ((2 - ‖y‖) * (‖y‖)⁻¹) ^ 2 := pow_pos hcpos 2
      linarith
    exact mul_pos_of_neg_of_neg h1 hR
  have := (mul_pos_iff_of_pos_right hP).mp (by rw [hkey]; exact hrhs)
  exact this


theorem det_fderiv_shellReflect_pos
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (ha : a.preservesOrientation (sphereOrientation 2 (by decide))
      (sphereOrientation 2 (by decide)).opposite)
    {y : EuclideanSpace ℝ (Fin 3)} (hrpos : 0 < ‖y‖) (hy2 : ‖y‖ < 2) :
    0 < LinearMap.det
      (fderiv ℝ (shellReflect a.toHomeomorph 2) y :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hrpos)
  have hEq : shellReflectPoint a.toHomeomorph =ᶠ[𝓝 y] shellReflect a.toHomeomorph 2 := by
    filter_upwards [isOpen_ne.mem_nhds hy] with x hx
    rw [shellReflectPoint, shellReflect_of_ne a.toHomeomorph 2 hx, unitVecFun_of_ne hx]
  rw [← hEq.fderiv_eq]
  exact det_fderiv_shellReflectPoint_pos a ha hrpos hy2


end DifferentialGeometry.Geometry
