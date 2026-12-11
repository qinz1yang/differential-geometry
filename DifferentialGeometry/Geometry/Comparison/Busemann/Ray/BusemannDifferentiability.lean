module

public import DifferentialGeometry.Geometry.Comparison.Busemann.Support.SmoothDistanceLaplacian
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.Riemannian
public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Order.Compact
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Embedding
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology NNReal ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem laplacian_exp_mul_sub_one
    (g : SmoothRiemannianMetric I M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (x : M) :
    laplacian (I := I) (leviCivitaConnection (I := I) g) g
        (fun y => Real.exp (a * ρ y) - 1) x =
      a * Real.exp (a * ρ x) *
        (laplacian (I := I) (leviCivitaConnection (I := I) g) g ρ x +
          a * g.inner x (gradientFun (I := I) g ρ x) (gradientFun (I := I) g ρ x)) := by
  let φ : ℝ → ℝ := fun t => Real.exp (a * t) - 1
  have hd (t : ℝ) : HasDerivAt φ (Real.exp (a * t) * a) t := by
    simpa only [mul_one] using! (((hasDerivAt_id t).const_mul a).exp.sub_const 1)
  have hprime : deriv φ = fun t => Real.exp (a * t) * a := funext fun t => (hd t).deriv
  have hsecond : HasDerivAt (deriv φ) (Real.exp (a * ρ x) * a * a) (ρ x) := by
    rw [hprime]
    simpa only [mul_one] using! (((hasDerivAt_id (ρ x)).const_mul a).exp.mul_const a)
  have h := laplacian_comp (I := I) (leviCivitaConnection (I := I) g) g
    (fun t => (hd t).differentiableAt) hsecond.differentiableAt
    (fun y => hρ.contMDiffAt.mdifferentiableAt (by simp))
    (gradientFun_mdiffAt (I := I) g hρ x)
  change laplacian (I := I) (leviCivitaConnection (I := I) g) g
    (fun y => Real.exp (a * ρ y) - 1) x = _ at h
  rw [hsecond.deriv, hprime] at h
  rw [h]
  ring

theorem exists_positive_laplacian_exponential [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) {K : Set M} (hK : IsCompact K)
    (hgrad : ∀ x ∈ K, gradientFun (I := I) g ρ x ≠ 0) :
    ∃ a : ℝ, 0 < a ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.exp (a * ρ y) - 1) ∧
      ∀ x ∈ K, 0 < laplacian (I := I) (leviCivitaConnection (I := I) g) g
        (fun y => Real.exp (a * ρ y) - 1) x := by
  have hsmooth (a : ℝ) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.exp (a * ρ y) - 1) :=
    ((Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hρ)).sub contMDiff_const)
  by_cases hne : K.Nonempty
  · let G : M → ℝ := fun x =>
      g.inner x (gradientFun (I := I) g ρ x) (gradientFun (I := I) g ρ x)
    let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨fun x => gradientFun (I := I) g ρ x, gradientFun_smooth (I := I) g hρ⟩
    have hGcont : Continuous G := TangentBundle.continuous_g_inner_of_smooth_sections g Z Z
    obtain ⟨z, hz, hzmin⟩ := hK.exists_isMinOn hne hGcont.continuousOn
    have hm : 0 < G z := g.pos z _ (hgrad z hz)
    have hLap : Continuous (laplacian (I := I) (leviCivitaConnection (I := I) g) g ρ) := by
      have heq : laplacian (I := I) (leviCivitaConnection (I := I) g) g ρ =
          ΔG (I := I) g ⟨ρ, hρ⟩ :=
        funext fun x => laplacian_levi_eq (I := I) g hρ x
      rw [heq]
      exact (Δ_g_contMDiff (I := I) g ⟨ρ, hρ⟩).continuous
    obtain ⟨A, hA⟩ := hK.bddBelow_image hLap.continuousOn
    let a : ℝ := (max (-A) 0 + 1) / G z
    have ha : 0 < a := div_pos
      (add_pos_of_nonneg_of_pos (le_max_right (-A) 0) zero_lt_one) hm
    have ham : a * G z = max (-A) 0 + 1 := div_mul_cancel₀ _ hm.ne'
    refine ⟨a, ha, hsmooth a, fun x hx => ?_⟩
    rw [laplacian_exp_mul_sub_one (I := I) g hρ a x]
    have hGx : G z ≤ G x := hzmin hx
    have hAx : A ≤ laplacian (I := I) (leviCivitaConnection (I := I) g) g ρ x :=
      hA (mem_image_of_mem _ hx)
    have hsum : 0 < laplacian (I := I) (leviCivitaConnection (I := I) g) g ρ x + a * G x := by
      have hmul := mul_le_mul_of_nonneg_left hGx ha.le
      linarith [le_max_left (-A) 0]
    exact mul_pos (mul_pos ha (Real.exp_pos _)) hsum
  · exact ⟨1, zero_lt_one, hsmooth 1, fun x hx => False.elim (hne ⟨x, hx⟩)⟩

end DifferentialGeometry.Geometry.Comparison.Busemann.Ray

end
end

section

set_option autoImplicit false

noncomputable section

open Set
open scoped Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Ray

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def calabiPhase (v : E) (a : ℝ) (x : E) : ℝ :=
  a * ⟪v, x⟫ - ‖x‖ ^ 2 + ⟪v, x⟫ ^ 2

@[simp] theorem calabiPhase_zero (v : E) (a : ℝ) : calabiPhase v a 0 = 0 := by
  simp [calabiPhase]

theorem calabiPhase_contDiff (v : E) (a : ℝ) : ContDiff ℝ ∞ (calabiPhase v a) := by
  have hlin : ContDiff ℝ ∞ (fun x : E => ⟪v, x⟫) :=
    contDiff_const.inner ℝ contDiff_id
  exact ((contDiff_const.mul hlin).sub (contDiff_id.norm_sq (𝕜 := ℝ))).add (hlin.pow 2)

theorem calabiPhase_fderiv_unit (v : E) (hv : ‖v‖ = 1) (a : ℝ) (x : E) :
    fderiv ℝ (calabiPhase v a) x v = a := by
  have hlin := (innerSL ℝ v).hasFDerivAt (x := x)
  have hderiv := ((hlin.const_mul a).sub
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).add (hlin.pow 2)
  change HasFDerivAt (fun y => a * ⟪v, y⟫ - ‖y‖ ^ 2 + ⟪v, y⟫ ^ 2) _ x at hderiv
  change fderiv ℝ (fun y => a * ⟪v, y⟫ - ‖y‖ ^ 2 + ⟪v, y⟫ ^ 2) x v = a
  rw [hderiv.fderiv]
  simp only [add_apply, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq, hv, one_pow]
  rw [real_inner_comm v x]
  ring

theorem exists_calabiPhase_negative_on_sphere
    (v : E) (hv : ‖v‖ = 1) (r : ℝ) (hr : 0 < r)
    {V : Set E} (hV : IsCompact V)
    (hsphere : V ⊆ Metric.sphere (0 : E) r) (hmissing : r • v ∉ V) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ V, calabiPhase v a x < 0 := by
  have hnorm (x : E) (hx : x ∈ V) : ‖x‖ = r := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hsphere hx
  have hheight (x : E) (hx : x ∈ V) : -r ≤ ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ r := by
    have h := abs_real_inner_le_norm v x
    rw [hv, hnorm x hx, one_mul] at h
    exact abs_le.mp h
  have hstrict (x : E) (hx : x ∈ V) : ⟪v, x⟫ < r := by
    refine lt_of_le_of_ne (hheight x hx).2 ?_
    intro heq
    have hsq : ‖x - r • v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v x, heq,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv, mul_one, hnorm x hx]
      ring
    have hequal : x = r • v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    exact hmissing (hequal ▸ hx)
  by_cases hne : V.Nonempty
  · have hcont : Continuous (fun x : E => ⟪v, x⟫) := continuous_const.inner continuous_id
    obtain ⟨z, hz, hmax⟩ := hV.exists_isMaxOn hne hcont.continuousOn
    let k : ℝ := ⟪v, z⟫
    let a : ℝ := (r - k) / 2
    have ha : 0 < a := div_pos (sub_pos.mpr (hstrict z hz)) (by norm_num)
    refine ⟨a, ha, fun x hx => ?_⟩
    have hxheight := hheight x hx
    have hxmax : ⟪v, x⟫ ≤ k := hmax hx
    have hxnorm := hnorm x hx
    dsimp only [calabiPhase]
    rw [hxnorm]
    by_cases hneg : ⟪v, x⟫ < 0
    · have hmul := mul_neg_of_pos_of_neg ha hneg
      have hsq : ⟪v, x⟫ ^ 2 ≤ r ^ 2 := sq_le_sq' hxheight.1 hxheight.2
      linarith
    · have hnonneg := le_of_not_gt hneg
      have hprod := mul_nonneg (sub_nonneg.mpr hxmax) hr.le
      have hsq := mul_nonneg (sub_nonneg.mpr hxheight.2) hnonneg
      have hsmall := mul_nonneg (sub_nonneg.mpr hxheight.2) ha.le
      have hapos := mul_pos ha hr
      dsimp only [a] at *
      nlinarith
  · exact ⟨1, zero_lt_one, fun x hx => False.elim (hne ⟨x, hx⟩)⟩

end DifferentialGeometry.Geometry.Comparison.Busemann.Ray

end
end

section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

theorem exists_contMDiff_extension_near_compact
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧
      ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  have hdisjoint : Disjoint Uᶜ K := disjoint_left.mpr fun x hx hxK => hx (hKU hxK)
  obtain ⟨χ, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    I hU.isClosed_compl hK.isClosed hdisjoint (n := ⊤)
  have hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ := χ.contMDiff.of_le (by simp)
  refine ⟨fun x => χ x * f x, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact hχ.contMDiffAt.mul ((hf x hx).contMDiffAt (hU.mem_nhds hx))
    · have hz : ∀ᶠ y in 𝓝 x, χ y = 0 := hzero.filter_mono (nhds_le_nhdsSet hx)
      have hconst : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)) x :=
        contMDiffAt_const
      apply hconst.congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      rw [hy, zero_mul]
  · have h1 : ∀ᶠ y in 𝓝 x, χ y = 1 := hone.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [h1] with y hy
    rw [hy, one_mul]

end DifferentialGeometry.Geometry.Comparison.Busemann.Ray

end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem gradient_calabiPhase_chart_ne_zero
    (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    (v : F) (hv : ‖v‖ = 1) (a : ℝ) (ha : a ≠ 0)
    {x : M} (hx : x ∈ Φ.source) :
    gradientFun (I := I) g (fun y => calabiPhase v a (Φ y)) x ≠ 0 := by
  have hlocal : IsLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ Φ x :=
    ⟨Φ, hx, Set.eqOn_refl _ _⟩
  let L := hlocal.mfderivToContinuousLinearEquiv (by simp)
  have hpre : mfderiv I 𝓘(ℝ, F) Φ x (L.symm v) = v := L.apply_symm_apply v
  intro hzero
  have hpair := inner_gradientFun (I := I) g
    (fun y => calabiPhase v a (Φ y)) x (L.symm v)
  have hdiff : mfderiv I 𝓘(ℝ, ℝ) (fun y => calabiPhase v a (Φ y)) x (L.symm v) = 0 := by
    apply (NormedSpace.fromTangentSpace (calabiPhase v a (Φ x))).injective
    rw [map_zero]
    change mvfderiv (I := I) (fun y => calabiPhase v a (Φ y)) x (L.symm v) = 0
    simpa only [hzero, map_zero, zero_apply] using hpair.symm
  have hchain := mfderiv_comp x
    ((calabiPhase_contDiff v a).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (Φ.mdifferentiableAt (by simp) hx)
  change mfderiv I 𝓘(ℝ, ℝ) (fun y => calabiPhase v a (Φ y)) x = _ at hchain
  rw [hchain, mfderiv_eq_fderiv] at hdiff
  change fderiv ℝ (calabiPhase v a) (Φ x)
    (mfderiv I 𝓘(ℝ, F) Φ x (L.symm v)) = 0 at hdiff
  rw [hpre, calabiPhase_fderiv_unit v hv a (Φ x)] at hdiff
  exact ha hdiff

theorem exists_calabi_boundary_perturbation_of_chart
    [I.Boundaryless] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ F]
    (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    (p : M) (hp : p ∈ Φ.source) (hcenter : Φ p = 0)
    (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall (0 : F) r ⊆ Φ.target)
    (v : F) (hv : ‖v‖ = 1) (f : M → ℝ) (hf : Continuous f)
    (hbelow : f (Φ.symm (r • v)) < f p) :
    ∃ K : Set M, IsCompact K ∧ p ∈ interior K ∧
      ∃ h : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ h ∧ h p = 0 ∧
        (∀ x ∈ K \ interior K, f x = f p → h x < 0) ∧
        ∀ x ∈ K, 0 < laplacian (I := I) (leviCivitaConnection (I := I) g) g h x := by
  let K : Set M := Φ.symm '' Metric.closedBall (0 : F) r
  let B : Set M := Φ.symm '' Metric.ball (0 : F) r
  have hK : IsCompact K := (isCompact_closedBall (0 : F) r).image_of_continuousOn
    (Φ.contMDiffOn_invFun.continuousOn.mono hball)
  have hKsource : K ⊆ Φ.source := by
    rintro x ⟨y, hy, rfl⟩
    exact Φ.toPartialEquiv.map_target (hball hy)
  have hcoords (x : M) (hx : x ∈ K) : Φ x ∈ Metric.closedBall (0 : F) r := by
    obtain ⟨y, hy, hxy⟩ := hx
    have hright : Φ (Φ.symm y) = y := Φ.toPartialEquiv.right_inv (hball hy)
    rw [← hxy, hright]
    exact hy
  have hBopen : IsOpen B := Φ.toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target
    Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hball)
  have hBK : B ⊆ K := image_mono Metric.ball_subset_closedBall
  have hBint : B ⊆ interior K := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (hBopen.mem_nhds hx) hBK)
  have hpB : p ∈ B := by
    refine ⟨0, ?_, ?_⟩
    · simpa only [Metric.mem_ball, dist_self] using hr
    · rw [← hcenter]
      exact Φ.toPartialEquiv.left_inv hp
  have hpK : p ∈ K := hBK hpB
  let S : Set M := (K \ interior K) ∩ {x | f x = f p}
  have hS : IsCompact S :=
    (hK.diff isOpen_interior).inter_right (isClosed_eq hf continuous_const)
  have hSsource : S ⊆ Φ.source := fun _ hx => hKsource hx.1.1
  let V : Set F := Φ '' S
  have hV : IsCompact V := hS.image_of_continuousOn
    (Φ.contMDiffOn_toFun.continuousOn.mono hSsource)
  have hsphere : V ⊆ Metric.sphere (0 : F) r := by
    rintro _ ⟨x, hx, rfl⟩
    have hle := hcoords x hx.1.1
    have hnot : Φ x ∉ Metric.ball (0 : F) r := by
      intro hlt
      have hxB : x ∈ B := ⟨Φ x, hlt, Φ.toPartialEquiv.left_inv (hSsource hx)⟩
      exact hx.1.2 (hBint hxB)
    exact Metric.mem_sphere.mpr (le_antisymm hle (not_lt.mp hnot))
  have hmissing : r • v ∉ V := by
    rintro ⟨x, hx, hcoord⟩
    have heq : x = Φ.symm (r • v) := by
      rw [← hcoord]
      exact (Φ.toPartialEquiv.left_inv (hSsource hx)).symm
    have hfx : f x = f p := hx.2
    rw [heq] at hfx
    exact (ne_of_lt hbelow) hfx
  obtain ⟨a, ha, hnegative⟩ := exists_calabiPhase_negative_on_sphere v hv r hr hV hsphere hmissing
  let ρ : M → ℝ := fun x => calabiPhase v a (Φ x)
  have hρ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ρ Φ.source :=
    (calabiPhase_contDiff v a).contMDiff.comp_contMDiffOn Φ.contMDiffOn_toFun
  obtain ⟨R, hR, hgerm⟩ := exists_contMDiff_extension_near_compact
    hK Φ.open_source hKsource hρ
  have hRzero : R p = 0 := by
    rw [(hgerm p hpK).eq_of_nhds]
    change calabiPhase v a (Φ p) = 0
    rw [hcenter, calabiPhase_zero]
  have hRgrad : ∀ x ∈ K, gradientFun (I := I) g R x ≠ 0 := by
    intro x hx
    have heq : gradientFun (I := I) g R x = gradientFun (I := I) g ρ x := by
      unfold gradientFun DifferentialGeometry.Geometry.Metric.metricSharp mvfderiv
      rw [(hgerm x hx).mfderiv_eq, (hgerm x hx).eq_of_nhds]
      simp [tangentSpaceCast]
      rfl
    rw [heq]
    exact gradient_calabiPhase_chart_ne_zero (I := I) g Φ v hv a ha.ne' (hKsource hx)
  obtain ⟨lam, hlam, hsmooth, hlap⟩ := exists_positive_laplacian_exponential (I := I) g hR hK hRgrad
  refine ⟨K, hK, hBint hpB, fun x => Real.exp (lam * R x) - 1, hsmooth, ?_, ?_, hlap⟩
  · change Real.exp (lam * R p) - 1 = 0
    rw [hRzero, mul_zero, Real.exp_zero, sub_self]
  · intro x hx hfx
    have hneg : R x < 0 := by
      rw [(hgerm x hx.1).eq_of_nhds]
      exact hnegative (Φ x) (mem_image_of_mem Φ ⟨hx, hfx⟩)
    exact sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hlam hneg))

end DifferentialGeometry.Geometry.Comparison.Busemann.Ray

end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Ray

section CompactPerturbation

variable {X : Type*} [TopologicalSpace X]

theorem exists_pos_perturbation_lt_on_compact
    {K : Set X} (hK : IsCompact K) {f h : X → ℝ} {m : ℝ}
    (hf : ContinuousOn f K) (hh : ContinuousOn h K)
    (hf_le : ∀ x ∈ K, f x ≤ m)
    (hnegative : ∀ x ∈ K, f x = m → h x < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, f x + δ * h x < m := by
  let S : Set X := {x ∈ K | 0 ≤ h x}
  have hS : IsCompact S := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hclosed : IsClosed {x : K | 0 ≤ h x} :=
      isClosed_le continuous_const hh.domRestrict
    have himage := hclosed.isCompact.image continuous_subtype_val
    convert himage using 1
    ext x
    simp [S, and_comm]
  by_cases hne : S.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hS.exists_isMaxOn hne (hf.mono fun _ hx => hx.1)
    have hgap : 0 < m - f z := by
      apply sub_pos.mpr
      refine lt_of_le_of_ne (hf_le z hz.1) ?_
      intro heq
      exact not_lt_of_ge hz.2 (hnegative z hz.1 heq)
    obtain ⟨B, hB⟩ := hK.bddAbove_image hh
    let C : ℝ := max B 0 + 1
    have hC : 0 < C := add_pos_of_nonneg_of_pos (le_max_right B 0) zero_lt_one
    let δ : ℝ := (m - f z) / C
    have hδ : 0 < δ := div_pos hgap hC
    have hδC : δ * C = m - f z := div_mul_cancel₀ _ hC.ne'
    refine ⟨δ, hδ, fun x hx => ?_⟩
    by_cases hhx : 0 ≤ h x
    · have hfx : f x ≤ f z := hmax ⟨hx, hhx⟩
      have hxB : h x ≤ B := hB (mem_image_of_mem h hx)
      have hxC : h x < C := by
        dsimp only [C]
        linarith [le_max_left B 0]
      have hsmall := mul_lt_mul_of_pos_left hxC hδ
      linarith
    · have hprod : δ * h x < 0 := mul_neg_of_pos_of_neg hδ (lt_of_not_ge hhx)
      linarith [hf_le x hx]
  · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    have hhx : h x < 0 := by
      by_contra hbad
      exact hne ⟨x, hx, le_of_not_gt hbad⟩
    linarith [hf_le x hx]

theorem exists_interior_max_of_boundary_perturbation
    {K : Set X} (hK : IsCompact K) {p : X} (hp : p ∈ interior K)
    {f h : X → ℝ} (hf : ContinuousOn f K) (hh : ContinuousOn h K)
    (hmax : ∀ x ∈ K, f x ≤ f p) (hzero : h p = 0)
    (hnegative : ∀ x ∈ K \ interior K, f x = f p → h x < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ z ∈ interior K,
      IsMaxOn (fun x => f x + δ * h x) K z := by
  obtain ⟨δ, hδ, hboundary⟩ := exists_pos_perturbation_lt_on_compact
    (hK.diff isOpen_interior) (hf.mono sdiff_subset) (hh.mono sdiff_subset)
    (fun x hx => hmax x hx.1) hnegative
  have hpK : p ∈ K := interior_subset hp
  have hcont : ContinuousOn (fun x => f x + δ * h x) K :=
    hf.add (continuousOn_const.mul hh)
  obtain ⟨z, hz, hzmax⟩ := hK.exists_isMaxOn ⟨p, hpK⟩ hcont
  have hzint : z ∈ interior K := by
    by_contra hznot
    have hlt := hboundary z ⟨hz, hznot⟩
    have hge := hzmax hpK
    change f p + δ * h p ≤ f z + δ * h z at hge
    rw [hzero, mul_zero, add_zero] at hge
    exact not_lt_of_ge hge hlt
  exact ⟨δ, hδ, z, hzint, hzmax⟩

end CompactPerturbation

section LocalLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

private theorem laplacian_neg_of_contMDiffAt
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) :
    laplacian (I := I) (leviCivitaConnection (I := I) g) g (fun y => -f y) x =
      -laplacian (I := I) (leviCivitaConnection (I := I) g) g f x := by
  have h := laplacian_smul_at (I := I) (leviCivitaConnection (I := I) g) g (-1 : ℝ)
    (Support.eventually_mdifferentiable_of_smooth hf)
    ((gradientFun_contMDiffAt (I := I) g hf).mdifferentiableAt (by simp))
  have heq : (-1 : ℝ) • f = fun y => -f y := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul]
  rw [heq, neg_one_mul] at h
  exact h

theorem laplacian_add_of_contMDiffAt
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x)
    (hh : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ h x) :
    laplacian (I := I) (leviCivitaConnection (I := I) g) g (fun y => f y + h y) x =
      laplacian (I := I) (leviCivitaConnection (I := I) g) g f x +
        laplacian (I := I) (leviCivitaConnection (I := I) g) g h x := by
  have hsub := laplacian_sub_at_of_contMDiffAt (I := I)
    (leviCivitaConnection (I := I) g) g hf hh.neg
  rw [laplacian_neg_of_contMDiffAt (I := I) g hh] at hsub
  simpa only [sub_neg_eq_add] using hsub

theorem false_of_positive_laplacian_boundary_perturbation [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) {p : M} (hp : p ∈ interior K)
    {f h : M → ℝ} (hf : ContinuousOn f K)
    (hh : ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ h x)
    (hmax : ∀ x ∈ K, f x ≤ f p) (hzero : h p = 0)
    (hnegative : ∀ x ∈ K \ interior K, f x = f p → h x < 0)
    (hlap : ∀ x ∈ interior K,
      0 < laplacian (I := I) (leviCivitaConnection (I := I) g) g h x)
    (hsupport : ∀ x ∈ interior K, ∀ ε : ℝ, 0 < ε → ∃ φ : M → ℝ,
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ x ∧ φ x = f x ∧
        (∀ᶠ y in 𝓝 x, φ y ≤ f y) ∧
        -ε < laplacian (I := I) (leviCivitaConnection (I := I) g) g φ x) : False := by
  have hhcont : ContinuousOn h K := fun x hx => (hh x hx).continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, z, hz, hpertmax⟩ := exists_interior_max_of_boundary_perturbation
    hK hp hf hhcont hmax hzero hnegative
  let L : ℝ := laplacian (I := I) (leviCivitaConnection (I := I) g) g h z
  have hL : 0 < L := hlap z hz
  have hε : 0 < δ * L / 2 := div_pos (mul_pos hδ hL) (by norm_num)
  obtain ⟨φ, hφ, hcontact, hbelow, hφlap⟩ := hsupport z hz (δ * L / 2) hε
  have hhz := hh z (interior_subset hz)
  have hscaled : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => δ * h y) z :=
    contMDiffAt_const.mul hhz
  have hlocal := hpertmax.isLocalMax (mem_interior_iff_mem_nhds.mp hz)
  have hψmax : IsLocalMax (fun y => φ y + δ * h y) z := by
    filter_upwards [hbelow, hlocal] with y hy hmaxy
    change φ y + δ * h y ≤ φ z + δ * h z
    rw [hcontact]
    linarith
  have hnonpos := Support.laplacian_le_of_smooth_upper_support (I := I) g
    (hφ.add hscaled) contMDiffAt_const rfl hψmax
  rw [laplacian_const] at hnonpos
  change laplacian (I := I) (leviCivitaConnection (I := I) g) g
    (fun y => φ y + δ * h y) z ≤ 0 at hnonpos
  rw [laplacian_add_of_contMDiffAt (I := I) g hφ hscaled] at hnonpos
  have hscale := laplacian_smul_at (I := I) (leviCivitaConnection (I := I) g) g δ
    (Support.eventually_mdifferentiable_of_smooth hhz)
    ((gradientFun_contMDiffAt (I := I) g hhz).mdifferentiableAt (by simp))
  change laplacian (I := I) (leviCivitaConnection (I := I) g) g (fun y => δ * h y) z = δ * L at hscale
  rw [hscale] at hnonpos
  linarith

end LocalLaplacian

end DifferentialGeometry.Geometry.Comparison.Busemann.Ray

end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

private theorem exists_centered_euclidean_chart (p : M) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        M (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
      p ∈ Φ.source ∧ Φ p = 0 := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [F])
  let Ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ :=
    { toPartialEquiv := extChartAt I p
      open_source := isOpen_extChartAt_source p
      open_target := isOpen_extChartAt_target p
      contMDiffOn_toFun := by
        simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
      contMDiffOn_invFun := contMDiffOn_extChartAt_symm p }
  let T : E ≃ₘ[ℝ] E :=
    { toEquiv :=
        { toFun := fun z => z - extChartAt I p p
          invFun := fun z => z + extChartAt I p p
          left_inv := fun z => sub_add_cancel z _
          right_inv := fun z => add_sub_cancel_right z _ }
      contMDiff_toFun := contMDiff_id.sub contMDiff_const
      contMDiff_invFun := contMDiff_id.add contMDiff_const }
  refine ⟨Ψ.trans (T.trans L.toDiffeomorph).toPartialDiffeomorph,
    ⟨mem_extChartAt_source p, Set.mem_univ _⟩, ?_⟩
  change L (extChartAt I p p - extChartAt I p p) = 0
  rw [sub_self, map_zero]

theorem eq_of_smooth_lower_support_at_global_max
    [T2Space M] [NormalSpace M] [SigmaCompactSpace M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : Continuous f)
    (hsupport : ∀ x : M, ∀ ε : ℝ, 0 < ε → ∃ φ : M → ℝ,
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ x ∧ φ x = f x ∧
        (∀ᶠ y in 𝓝 x, φ y ≤ f y) ∧
        -ε < laplacian (I := I) (leviCivitaConnection (I := I) g) g φ x)
    (p : M) (hmax : ∀ x : M, f x ≤ f p) : ∀ x : M, f x = f p := by
  let A : Set M := {x | f x = f p}
  have hclosed : IsClosed A := isClosed_eq hf continuous_const
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    by_contra hnot
    obtain ⟨Φ, hqsource, hcenter⟩ := exists_centered_euclidean_chart (I := I) q
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    have hzero : (0 : F) ∈ Φ.target := hcenter ▸ Φ.toPartialEquiv.map_source hqsource
    obtain ⟨d, hd, hdball⟩ := Metric.mem_nhds_iff.mp (Φ.open_target.mem_nhds hzero)
    let U : Set M := Φ.source ∩ Φ ⁻¹' Metric.ball (0 : F) (d / 2)
    have hU : IsOpen U := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage Metric.isOpen_ball
    have hqU : q ∈ U := by
      refine ⟨hqsource, ?_⟩
      change dist (Φ q) 0 < d / 2
      rw [hcenter, dist_self]
      positivity
    have hnotSubset : ¬ U ⊆ A := fun hsub =>
      hnot (Filter.mem_of_superset (hU.mem_nhds hqU) hsub)
    obtain ⟨y, hy, hyA⟩ := Set.not_subset.mp hnotSubset
    have hcoord : Φ y ≠ 0 := by
      intro h0
      have heq : y = q := Φ.toPartialEquiv.injOn hy.1 hqsource (h0.trans hcenter.symm)
      exact hyA (heq ▸ hq)
    let r : ℝ := ‖Φ y‖
    have hr : 0 < r := norm_pos_iff.mpr hcoord
    have hrd : r < d / 2 := by
      have h : dist (Φ y) 0 < d / 2 := hy.2
      simpa only [dist_zero_right] using h
    have hball : Metric.closedBall (0 : F) r ⊆ Φ.target := by
      intro z hz
      apply hdball
      change dist z 0 < d
      have hzle : dist z 0 ≤ r := hz
      linarith
    let v : F := r⁻¹ • Φ y
    have hv : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact inv_mul_cancel₀ hr.ne'
    have hrv : r • v = Φ y := by
      dsimp only [v]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hybelow : f (Φ.symm (r • v)) < f q := by
      rw [hrv]
      have hleft : Φ.symm (Φ y) = y := Φ.toPartialEquiv.left_inv hy.1
      rw [hleft]
      change f q = f p at hq
      rw [hq]
      exact lt_of_le_of_ne (hmax y) hyA
    obtain ⟨K, hK, hqK, h, hh, hzeroH, hboundary, hlap⟩ :=
      exists_calabi_boundary_perturbation_of_chart (I := I) g Φ q hqsource hcenter
        r hr hball v hv f hf hybelow
    exact false_of_positive_laplacian_boundary_perturbation (I := I) g hK hqK
      hf.continuousOn (fun x _ => hh.contMDiffAt) (fun x _ => by
        change f q = f p at hq
        rw [hq]
        exact hmax x) hzeroH hboundary
      (fun x hx => hlap x (interior_subset hx)) (fun x _ => hsupport x)
  have hA : A = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨p, rfl⟩
  intro x
  change x ∈ A
  rw [hA]
  exact Set.mem_univ x

end DifferentialGeometry.Geometry.Comparison.Busemann.Ray

end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology NNReal ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Ray

section MetricLine

variable {X : Type*} [MetricSpace X]

theorem positive_ray_isometry {γ : ℝ → X} (hγ : Isometry γ) :
    Isometry (fun t : ℝ≥0 => γ t) := by
  apply Isometry.of_dist_eq
  intro s t
  exact hγ.dist_eq s t

theorem negative_ray_isometry {γ : ℝ → X} (hγ : Isometry γ) :
    Isometry (fun t : ℝ≥0 => γ (-(t : ℝ))) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [hγ.dist_eq, dist_neg_neg]
  rfl

theorem opposite_busemann_sum_nonpos {γ : ℝ → X} (hγ : Isometry γ) (x : X) :
    busemann (fun t : ℝ≥0 => γ t) x +
      busemann (fun t : ℝ≥0 => γ (-(t : ℝ))) x ≤ 0 := by
  have hp := positive_ray_isometry hγ
  have hn := negative_ray_isometry hγ
  have hlim := (tendsto_busemannApprox hp x).add (tendsto_busemannApprox hn x)
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro t
  have htri := dist_triangle (γ t) x (γ (-(t : ℝ)))
  rw [hγ.dist_eq, Real.dist_eq, sub_neg_eq_add,
    abs_of_nonneg (add_nonneg t.coe_nonneg t.coe_nonneg), dist_comm (γ t) x] at htri
  change (t : ℝ) - dist x (γ t) + ((t : ℝ) - dist x (γ (-(t : ℝ)))) ≤ 0
  linarith

end MetricLine

section LocalCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

end LocalCalculus

section CompleteMetric

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [PreconnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem opposite_busemann_sum_eq_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) (x : M) :
    busemann (fun t : ℝ≥0 => γ t) x +
      busemann (fun t : ℝ≥0 => γ (-(t : ℝ))) x = 0 := by
  let cp : ℝ≥0 → M := fun t => γ t
  let cn : ℝ≥0 → M := fun t => γ (-(t : ℝ))
  have hp : Isometry cp := positive_ray_isometry hγ
  have hn : Isometry cn := negative_ray_isometry hγ
  let w : M → ℝ := fun y => busemann cp y + busemann cn y
  have hw : Continuous w := (lipschitzWith_busemann hp).continuous.add
    (lipschitzWith_busemann hn).continuous
  have hzero : w (γ 0) = 0 := by
    have hp0 := busemann_ray hp 0
    have hn0 := busemann_ray hn 0
    simp only [cp, cn, NNReal.coe_zero, neg_zero] at hp0 hn0
    dsimp only [w]
    rw [hp0, hn0, zero_add]
  have hmax : ∀ y : M, w y ≤ w (γ 0) := by
    intro y
    rw [hzero]
    exact opposite_busemann_sum_nonpos hγ y
  have hsupport (y : M) (ε : ℝ) (hε : 0 < ε) : ∃ φ : M → ℝ,
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ y ∧ φ y = w y ∧
        (∀ᶠ z in 𝓝 y, φ z ≤ w z) ∧
        -ε < laplacian (I := I) (leviCivitaConnection (I := I) g) g φ y := by
    have he : 0 < ε / 2 := div_pos hε (by norm_num)
    obtain ⟨φp, Up, hUp, hyp, hφp, hbp, hcp, hlp⟩ :=
      Support.exists_busemann_support_laplacian_gt (I := I) g hEnorm hRic cp hp y (ε / 2) he
    obtain ⟨φn, Un, hUn, hyn, hφn, hbn, hcn, hln⟩ :=
      Support.exists_busemann_support_laplacian_gt (I := I) g hEnorm hRic cn hn y (ε / 2) he
    have hpa := (hφp y hyp).contMDiffAt (hUp.mem_nhds hyp)
    have hna := (hφn y hyn).contMDiffAt (hUn.mem_nhds hyn)
    refine ⟨fun z => φp z + φn z, hpa.add hna, ?_, ?_, ?_⟩
    · change φp y + φn y = busemann cp y + busemann cn y
      rw [hcp, hcn]
    · exact Eventually.of_forall fun z => add_le_add (hbp z) (hbn z)
    · rw [laplacian_add_of_contMDiffAt (I := I) g hpa hna]
      linarith
  have heq := eq_of_smooth_lower_support_at_global_max (I := I) g w hw hsupport (γ 0) hmax x
  exact heq.trans hzero

end CompleteMetric

end DifferentialGeometry.Geometry.Comparison.Busemann.Ray

end
end

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Ray

section ScalarSandwich

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem hasFDerivAt_of_support_sandwich
    {f l u : F → ℝ} {x : F}
    (hl : DifferentiableAt ℝ l x) (hu : DifferentiableAt ℝ u x)
    (hlx : l x = f x) (hux : u x = f x)
    (hbound : ∀ᶠ y in 𝓝 x, l y ≤ f y ∧ f y ≤ u y) :
    HasFDerivAt f (fderiv ℝ l x) x := by
  have hmin : IsLocalMin (fun y => u y - l y) x := by
    filter_upwards [hbound] with y hy
    rw [hux, hlx, sub_self]
    exact sub_nonneg.mpr (hy.1.trans hy.2)
  have hderiv := hu.hasFDerivAt.sub hl.hasFDerivAt
  have hzero := hmin.hasFDerivAt_eq_zero hderiv
  rw [hzero] at hderiv
  have hgap : (fun y => u y - l y) =o[𝓝 x] (fun y => y - x) := by
    simpa only [Pi.sub_apply, hux, hlx, sub_self, zero_apply, sub_zero] using hderiv.isLittleO
  have hsmall : (fun y => f y - l y) =o[𝓝 x] (fun y => y - x) := by
    apply (Asymptotics.IsBigO.of_bound' ?_).trans_isLittleO hgap
    filter_upwards [hbound] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hy.1),
      abs_of_nonneg (sub_nonneg.mpr (hy.1.trans hy.2))]
    exact sub_le_sub_right hy.2 _
  have hdiff : HasFDerivAt (fun y => f y - l y) (0 : F →L[ℝ] ℝ) x := by
    apply HasFDerivAt.of_isLittleO
    simpa only [hlx, sub_self, zero_apply, sub_zero] using hsmall
  have hadd := hdiff.add hl.hasFDerivAt
  have heq : (fun y => f y - l y) + l = f := by
    funext y
    exact sub_add_cancel (f y) (l y)
  simpa only [heq, zero_add] using hadd

end ScalarSandwich

section ManifoldSandwich

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem mdifferentiableAt_of_support_sandwich
    {f l u : M → ℝ} {x : M}
    (hl : MDifferentiableAt I 𝓘(ℝ, ℝ) l x)
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x)
    (hlx : l x = f x) (hux : u x = f x)
    (hbound : ∀ᶠ y in 𝓝 x, l y ≤ f y ∧ f y ≤ u y) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
  have hchart (k : M → ℝ) : MDifferentiableAt I 𝓘(ℝ, ℝ) k x ↔
      DifferentiableAt ℝ (k ∘ (extChartAt I x).symm) ((extChartAt I x) x) := by
    rw [mdifferentiableAt_iff_source_of_mem_source (mem_chart_source H x),
      I.range_eq_univ, mdifferentiableWithinAt_univ,
      mdifferentiableAt_iff_differentiableAt]
  apply (hchart f).mpr
  apply (hasFDerivAt_of_support_sandwich ((hchart l).mp hl) ((hchart u).mp hu)
    ?_ ?_ ?_).differentiableAt
  · simpa only [Function.comp_apply, extChartAt_to_inv] using hlx
  · simpa only [Function.comp_apply, extChartAt_to_inv] using hux
  · have hlim : Tendsto (extChartAt I x).symm (𝓝 ((extChartAt I x) x)) (𝓝 x) := by
      simpa only [ContinuousAt, extChartAt_to_inv] using
        (continuousAt_extChartAt_symm (I := I) x)
    exact hlim.eventually hbound

end ManifoldSandwich

section SupportGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem gradientFun_eq_of_differentiable_lower_support
    (g : SmoothRiemannianMetric I M) {f φ : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x)
    (hcontact : φ x = f x) (hbelow : ∀ᶠ y in 𝓝 x, φ y ≤ f y) :
    gradientFun (I := I) g f x = gradientFun (I := I) g φ x := by
  have hmin : IsLocalMin (fun y => f y - φ y) x := by
    filter_upwards [hbelow] with y hy
    rw [hcontact, sub_self]
    exact sub_nonneg.mpr hy
  have hz := gradientFun_eq_zero_of_isLocalMin (I := I) g hmin (hf.sub hφ)
  rw [gradientFun_sub (I := I) g hf hφ] at hz
  exact sub_eq_zero.mp hz

end SupportGradient

section OppositeBusemann

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [PreconnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem opposite_busemann_mdifferentiable
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) :
    MDifferentiable I 𝓘(ℝ, ℝ) (busemann (fun t : ℝ≥0 => γ t)) ∧
      MDifferentiable I 𝓘(ℝ, ℝ) (busemann (fun t : ℝ≥0 => γ (-(t : ℝ)))) := by
  let cp : ℝ≥0 → M := fun t => γ t
  let cn : ℝ≥0 → M := fun t => γ (-(t : ℝ))
  have hp : Isometry cp := by
    apply Isometry.of_dist_eq
    intro s t
    exact hγ.dist_eq s t
  have hn : Isometry cn := by
    apply Isometry.of_dist_eq
    intro s t
    rw [hγ.dist_eq, dist_neg_neg]
    rfl
  have hsum (y : M) : busemann cp y + busemann cn y = 0 :=
    opposite_busemann_sum_eq_zero (I := I) g hEnorm hRic hγ y
  have hpos : MDifferentiable I 𝓘(ℝ, ℝ) (busemann cp) := by
    intro p
    obtain ⟨vp, hvp, hip, hcap, hsp⟩ :=
      Support.exists_smooth_intrinsic_coray_support (I := I) g hEnorm cp hp p
    obtain ⟨vn, hvn, hin, hcan, hsn⟩ :=
      Support.exists_smooth_intrinsic_coray_support (I := I) g hEnorm cn hn p
    obtain ⟨Up, hUp, hpUp, hfp, hbp, hep⟩ := hsp 1 zero_lt_one
    obtain ⟨Un, hUn, hpUn, hfn, hbn, hen⟩ := hsn 1 zero_lt_one
    have hpa := ((hfp p hpUp).contMDiffAt (hUp.mem_nhds hpUp)).mdifferentiableAt (by simp)
    have hna := ((hfn p hpUn).contMDiffAt (hUn.mem_nhds hpUn)).mdifferentiableAt (by simp)
    apply mdifferentiableAt_of_support_sandwich (I := I) hpa hna.neg hep
    · rw [Pi.neg_apply, hen]
      linarith [hsum p]
    · apply Eventually.of_forall
      intro y
      refine ⟨hbp y, ?_⟩
      rw [Pi.neg_apply]
      linarith [hbn y, hsum y]
  have hneg : busemann cn = -busemann cp := by
    funext y
    change busemann cn y = -busemann cp y
    linarith [hsum y]
  refine ⟨hpos, ?_⟩
  change MDifferentiable I 𝓘(ℝ, ℝ) (busemann cn)
  rw [hneg]
  exact hpos.neg

theorem opposite_busemann_gradient_neg
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    {γ : ℝ → M} (hγ : Isometry γ) (x : M) :
    gradientFun (I := I) g (busemann (fun t : ℝ≥0 => γ (-(t : ℝ)))) x =
      -gradientFun (I := I) g (busemann (fun t : ℝ≥0 => γ t)) x := by
  have heq : busemann (fun t : ℝ≥0 => γ (-(t : ℝ))) =
      -busemann (fun t : ℝ≥0 => γ t) := by
    funext y
    change busemann (fun t : ℝ≥0 => γ (-(t : ℝ))) y =
      -busemann (fun t : ℝ≥0 => γ t) y
    linarith [opposite_busemann_sum_eq_zero (I := I) g hEnorm hRic hγ y]
  rw [heq]
  exact gradientFun_neg (I := I) g
    ((opposite_busemann_mdifferentiable (I := I) g hEnorm hRic hγ).1 x)

end OppositeBusemann

end DifferentialGeometry.Geometry.Comparison.Busemann.Ray

end
