module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import DifferentialGeometry.Topology.FixedPoint.Brouwer
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Manifold.IsotopyOrientationModel
public import DifferentialGeometry.Topology.Attachment.Defs
public import DifferentialGeometry.Analysis.LinearAlgebra.BoundaryBlockDeterminant
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Module.Torsion.Free
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
public import DifferentialGeometry.Geometry.Thurston.Models.ConeModel
public import DifferentialGeometry.Topology.LoopSpace.RadialLoopExtension
public import Mathlib.RingTheory.SimpleRing.Principal
import all DifferentialGeometry.Geometry.Thurston.Models.ConeModel
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.LinearAlgebra.Complex.FiniteDimensional
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Order.Group
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

section Monodromy


set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.SolidTorus

local instance diskChartsMonodromyModel : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothMonodromyModel : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

attribute [local instance] finrank_real_complex_fact'

theorem preservesOrientation_iff_det_mfderiv_pos_of_apply_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [PreconnectedSpace N] {n : ℕ} (o : ManifoldOrientation I N n)
    {f : N ≃ₘ⟮I, I⟯ N} (x : N) (hx : f x = x) :
    f.preservesOrientation o o ↔
      0 < LinearMap.det (mfderiv I I f x : E →L[ℝ] E).toLinearMap := by
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ E := by
    rw [Fintype.card_fin, o.dimension_eq]
  have key : ∀ (y : N) (_ : y = x) (L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y),
      (L.toLinearMap : E →ₗ[ℝ] E) = (mfderiv I I f x : E →L[ℝ] E).toLinearMap →
      (Orientation.map (Fin n) L (o.orientation x) = o.orientation y ↔
        0 < LinearMap.det (mfderiv I I f x : E →L[ℝ] E).toLinearMap) := by
    intro y hy L hL
    subst hy
    rw [← hL]
    exact Orientation.map_eq_iff_det_pos _ _ hcard
  rw [Diffeomorph.preservesOrientation_iff_eq_at f o o x]
  exact key (f x) hx _ rfl

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

def fibreReturnMap (Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)) (fibre : ClosedCell 2 → M) (s : ℝ)
    (x : ClosedCell 2) : ClosedCell 2 :=
  invFun fibre (Φ s (fibre x))

theorem fibre_fibreReturnMap {p : M → Circle} {Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)}
    (hΦp : ∀ t q, p (Φ t q) = Circle.exp t * p q) {fibre : ClosedCell 2 → M}
    (hrange : range fibre = p ⁻¹' {1}) {s : ℝ} (hs : Circle.exp s = 1) (x : ClosedCell 2) :
    fibre (fibreReturnMap Φ fibre s x) = Φ s (fibre x) := by
  have hp1 : p (fibre x) = 1 := by
    have h : fibre x ∈ p ⁻¹' {1} := hrange ▸ mem_range_self x
    exact h
  have hmem : Φ s (fibre x) ∈ range fibre := by
    rw [hrange]
    change p (Φ s (fibre x)) = 1
    rw [hΦp, hp1, hs, mul_one]
  exact Function.invFun_eq hmem

theorem fibreReturnMap_neg_apply {p : M → Circle} {Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)}
    (hΦadd : ∀ s t q, Φ (s + t) q = Φ s (Φ t q)) (hΦp : ∀ t q, p (Φ t q) = Circle.exp t * p q)
    {fibre : ClosedCell 2 → M} (hinj : Injective fibre) (hrange : range fibre = p ⁻¹' {1}) {s : ℝ}
    (hs : Circle.exp s = 1) (x : ClosedCell 2) :
    fibreReturnMap Φ fibre (-s) (fibreReturnMap Φ fibre s x) = x := by
  have hs' : Circle.exp (-s) = 1 := by rw [Circle.exp_neg, hs, inv_one]
  apply hinj
  rw [fibre_fibreReturnMap hΦp hrange hs', fibre_fibreReturnMap hΦp hrange hs, ← hΦadd,
    neg_add_cancel]
  have h0 : Φ 0 (fibre x) = fibre x := (Φ 0).injective (by
    change Φ 0 (Φ 0 (fibre x)) = Φ 0 (fibre x)
    rw [← hΦadd, add_zero])
  exact h0

theorem contMDiff_fibreReturnMap {p : M → Circle} {Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun x : ℝ × M => Φ x.1 x.2))
    (hΦp : ∀ t q, p (Φ t q) = Circle.exp t * p q) {fibre : ClosedCell 2 → M}
    (hfibre : IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ fibre) (hrange : range fibre = p ⁻¹' {1})
    {s : ℝ} (hs : Circle.exp s = 1) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (fibreReturnMap Φ fibre s) := by
  have hcomp : fibre ∘ fibreReturnMap Φ fibre s = fun x => Φ s (fibre x) := by
    funext x
    exact fibre_fibreReturnMap hΦp hrange hs x
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ (fun x => Φ s (fibre x)) :=
    hΦ.comp (contMDiff_const.prodMk hfibre.isImmersion.contMDiff)
  intro x
  refine (ContMDiffAt.iff_comp_isImmersionAt
    (hfibre.isImmersion.isImmersionAt (fibreReturnMap Φ fibre s x))).mpr ⟨?_, ?_⟩
  · refine hfibre.isEmbedding.isInducing.continuousAt_iff.mpr ?_
    rw [hcomp]
    exact hsm.continuous.continuousAt
  · rw [hcomp]
    exact hsm x

def monodromyDiffeomorph {p : M → Circle} {Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun x : ℝ × M => Φ x.1 x.2))
    (hΦadd : ∀ s t q, Φ (s + t) q = Φ s (Φ t q)) (hΦp : ∀ t q, p (Φ t q) = Circle.exp t * p q)
    {fibre : ClosedCell 2 → M} (hfibre : IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ fibre)
    (hrange : range fibre = p ⁻¹' {1}) :
    ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedCell 2 where
  toFun := fibreReturnMap Φ fibre (2 * Real.pi)
  invFun := fibreReturnMap Φ fibre (-(2 * Real.pi))
  left_inv := fibreReturnMap_neg_apply hΦadd hΦp hfibre.isEmbedding.injective hrange
    Circle.exp_two_pi
  right_inv x := by
    have h := fibreReturnMap_neg_apply hΦadd hΦp hfibre.isEmbedding.injective hrange
      (s := -(2 * Real.pi)) (by rw [Circle.exp_neg, Circle.exp_two_pi, inv_one]) x
    rwa [neg_neg] at h
  contMDiff_toFun := contMDiff_fibreReturnMap hΦ hΦp hfibre hrange Circle.exp_two_pi
  contMDiff_invFun := contMDiff_fibreReturnMap hΦ hΦp hfibre hrange
    (by rw [Circle.exp_neg, Circle.exp_two_pi, inv_one])

theorem fibre_monodromyDiffeomorph {p : M → Circle} {Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun x : ℝ × M => Φ x.1 x.2))
    (hΦadd : ∀ s t q, Φ (s + t) q = Φ s (Φ t q)) (hΦp : ∀ t q, p (Φ t q) = Circle.exp t * p q)
    {fibre : ClosedCell 2 → M} (hfibre : IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ fibre)
    (hrange : range fibre = p ⁻¹' {1}) (x : ClosedCell 2) :
    fibre (monodromyDiffeomorph hΦ hΦadd hΦp hfibre hrange x) = Φ (2 * Real.pi) (fibre x) :=
  fibre_fibreReturnMap hΦp hrange Circle.exp_two_pi x

theorem closedCell_two_preconnectedSpace : PreconnectedSpace (ClosedCell 2) := by
  let e : ClosedCell 2 ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Homeomorph.setCongr (s := {x | ‖x‖ ≤ 1}) (by
      ext x
      change ‖x‖ ≤ 1 ↔ dist x 0 ≤ 1
      rw [dist_zero_right])
  let _ : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.contractibleSpace_closedBall (by norm_num)
  let _ : ContractibleSpace (ClosedCell 2) := e.contractibleSpace
  infer_instance

theorem exists_fixedPoint_closedCell_two {f : ClosedCell 2 → ClosedCell 2} (hf : Continuous f) :
    ∃ x, f x = x := by
  let g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun y =>
    ⟨(f ⟨y.1, mem_closedBall_zero_iff.mp y.2⟩).1,
      mem_closedBall_zero_iff.mpr (f ⟨y.1, mem_closedBall_zero_iff.mp y.2⟩).2⟩
  have hg : Continuous g :=
    (continuous_subtype_val.comp (hf.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  obtain ⟨y, hy⟩ :=
    DifferentialGeometry.Topology.FixedPoint.exists_fixedPoint_closedBall_of_continuous g hg
  refine ⟨⟨y.1, mem_closedBall_zero_iff.mp y.2⟩, Subtype.ext ?_⟩
  have h := congrArg Subtype.val hy
  exact h

theorem mfderiv_circle_rotation_coe_ne_zero (c : Circle) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => ((Circle.exp t * c : Circle) : ℂ)) 0 1 ≠ 0 := by
  have hfun : (fun t : ℝ => ((Circle.exp t * c : Circle) : ℂ)) =
      fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * (c : ℂ) := by
    funext t
    rw [Circle.coe_mul, Circle.coe_exp]
  have hd : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * (c : ℂ))
      (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * ((((1 : ℝ) : ℂ)) * Complex.I) * (c : ℂ)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp).mul_const (c : ℂ)
  rw [hfun, mfderiv_eq_fderiv]
  change fderiv ℝ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * (c : ℂ)) 0 1 ≠ 0
  rw [fderiv_apply_one_eq_deriv, hd.deriv]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.ofReal_one, one_mul, ne_eq,
    mul_eq_zero, Complex.I_ne_zero, false_or]
  exact Circle.coe_ne_zero c

variable [IsManifold (𝓡∂ 3) ∞ M]

end DifferentialGeometry.Topology.ThreeManifold.SolidTorus

namespace DifferentialGeometry.Topology.ThreeManifold


local instance diskChartsMonodromyModel : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothMonodromyModel : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

variable [IsManifold (𝓡∂ 3) ∞ M]

theorem monodromyDiffeomorph_preservesOrientation [ConnectedSpace M]
    (oM : ManifoldOrientation (𝓡∂ 3) M 3) {p : M → Circle} (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p)
    {Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun x : ℝ × M => Φ x.1 x.2))
    (hΦ0 : ∀ q, Φ 0 q = q) (hΦadd : ∀ s t q, Φ (s + t) q = Φ s (Φ t q))
    (hΦp : ∀ t q, p (Φ t q) = Circle.exp t * p q) {fibre : ClosedCell 2 → M}
    (hfibre : IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ fibre) (hrange : range fibre = p ⁻¹' {1})
    (o : ManifoldOrientation (𝓡∂ 2) (ClosedCell 2) 2) :
    (SolidTorus.monodromyDiffeomorph hΦ hΦadd hΦp hfibre hrange).preservesOrientation o o := by
  let _ : PreconnectedSpace (ClosedCell 2) := SolidTorus.closedCell_two_preconnectedSpace
  set μ := SolidTorus.monodromyDiffeomorph hΦ hΦadd hΦp hfibre hrange
  obtain ⟨x₀, hx₀⟩ := SolidTorus.exists_fixedPoint_closedCell_two μ.continuous
  set q₀ := fibre x₀ with hq₀
  have hfμ : ∀ x, fibre (μ x) = Φ (2 * Real.pi) (fibre x) :=
    SolidTorus.fibre_monodromyDiffeomorph hΦ hΦadd hΦp hfibre hrange
  have hq₀fix : Φ (2 * Real.pi) q₀ = q₀ := by
    rw [hq₀, ← hfμ, hx₀]
  have hΦpres : (Φ (2 * Real.pi)).preservesOrientation oM oM :=
    DifferentialGeometry.Topology.Manifold.preservesOrientation_of_contMDiff_flow oM Φ hΦ0 hΦ
      (2 * Real.pi)
  have hdetΦ := (SolidTorus.preservesOrientation_iff_det_mfderiv_pos_of_apply_eq oM q₀
    hq₀fix).mp hΦpres
  rw [SolidTorus.preservesOrientation_iff_det_mfderiv_pos_of_apply_eq o x₀ hx₀]
  have hp1 : ∀ x, p (fibre x) = 1 := by
    intro x
    have h : fibre x ∈ p ⁻¹' {1} := hrange ▸ mem_range_self x
    exact h
  have hfibre_sm : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ fibre := hfibre.isImmersion.contMDiff
  have hcp : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun q => (p q : ℂ)) :=
    contMDiff_coe_sphere.comp hp
  let γ : ℝ → M := fun t => Φ t q₀
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ := hΦ.comp (contMDiff_id.prodMk contMDiff_const)
  have hγ0 : γ 0 = q₀ := hΦ0 q₀
  let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ) (fun q => (p q : ℂ)) q₀
  let X : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) γ 0 1
  let i : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡∂ 2) (𝓡∂ 3) fibre x₀
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (Φ (2 * Real.pi)) q₀
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) μ x₀
  have hmd_cp : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℂ) (fun q => (p q : ℂ)) q₀ :=
    hcp.mdifferentiableAt (by simp)
  have hmd_fibre : ∀ x, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 3) fibre x :=
    fun x => hfibre_sm.mdifferentiableAt (by simp)
  have hmd_Φ : ∀ q, MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (Φ (2 * Real.pi)) q :=
    fun q => (Φ (2 * Real.pi)).contMDiff.mdifferentiableAt (by simp)
  have hmd_μ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) μ x₀ := μ.contMDiff.mdifferentiableAt (by simp)
  have hmd_γ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) γ 0 := hγ.mdifferentiableAt (by simp)
  have hℓi : ∀ w, ℓ (i w) = 0 := by
    intro w
    have hconst : (fun q => (p q : ℂ)) ∘ fibre = fun _ => (1 : ℂ) := by
      funext x
      simp [hp1 x]
    have h := mfderiv_comp_apply_of_eq x₀ hmd_cp (hmd_fibre x₀) rfl w
    rw [hconst, mfderiv_const] at h
    exact h.symm
  have hX : ℓ X ≠ 0 := by
    have hcomp : (fun q => (p q : ℂ)) ∘ γ = fun t : ℝ => ((Circle.exp t * p q₀ : Circle) : ℂ) := by
      funext t
      simp only [Function.comp_apply, γ, hΦp]
    have h := mfderiv_comp_apply_of_eq (0 : ℝ) hmd_cp hmd_γ hγ0 (1 : ℝ)
    rw [hcomp] at h
    change _ = ℓ X at h
    rw [← h]
    exact SolidTorus.mfderiv_circle_rotation_coe_ne_zero (p q₀)
  have hTA : ∀ w, T (i w) = i (A w) := by
    intro w
    have hfun : fibre ∘ μ = (Φ (2 * Real.pi)) ∘ fibre := by
      funext x
      exact hfμ x
    have h1 := mfderiv_comp_apply_of_eq x₀ (hmd_fibre x₀) hmd_μ hx₀ w
    have h2 := mfderiv_comp_apply_of_eq x₀ (hmd_Φ q₀) (hmd_fibre x₀) rfl w
    rw [hfun] at h1
    exact h2.symm.trans h1
  have hTX : T X = X := by
    have hfun : (Φ (2 * Real.pi)) ∘ γ = γ := by
      funext t
      change Φ (2 * Real.pi) (Φ t q₀) = Φ t q₀
      rw [← hΦadd, add_comm, hΦadd, hq₀fix]
    have h := mfderiv_comp_apply_of_eq (0 : ℝ) (hmd_Φ q₀) hmd_γ hγ0 (1 : ℝ)
    rw [hfun] at h
    exact h.symm
  have hi : Injective i := hfibre.isImmersion.mfderiv_injective (by simp) x₀
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 := by
    simp
  have hdet := LinearMap.det_eq_det_of_invariant_of_fixed hdim i.toLinearMap hi ℓ.toLinearMap hℓi X hX
    T.toLinearMap A.toLinearMap hTA hTX
  change 0 < LinearMap.det A.toLinearMap
  rw [← hdet]
  exact hdetΦ

theorem exists_monodromy_preservesOrientation [ConnectedSpace M]
    (oM : ManifoldOrientation (𝓡∂ 3) M 3)
    (p : M → Circle) (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p)
    (Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M))
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun x : ℝ × M => Φ x.1 x.2))
    (hΦ0 : ∀ q, Φ 0 q = q) (hΦadd : ∀ s t q, Φ (s + t) q = Φ s (Φ t q))
    (hΦp : ∀ t q, p (Φ t q) = Circle.exp t * p q)
    (fibre : ClosedCell 2 → M) (hfibre : IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ fibre)
    (hrange : range fibre = p ⁻¹' {1}) (o : ManifoldOrientation (𝓡∂ 2) (ClosedCell 2) 2) :
    ∃ μ : ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedCell 2,
      (∀ x, fibre (μ x) = Φ (2 * Real.pi) (fibre x)) ∧ μ.preservesOrientation o o :=
  ⟨SolidTorus.monodromyDiffeomorph hΦ hΦadd hΦp hfibre hrange,
    SolidTorus.fibre_monodromyDiffeomorph hΦ hΦadd hΦp hfibre hrange,
    monodromyDiffeomorph_preservesOrientation oM hp hΦ hΦ0 hΦadd hΦp hfibre hrange o⟩
end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold.SolidTorus


local instance diskChartsMonodromyApp : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothMonodromyApp : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

theorem exists_inverseMonodromy_preservesOrientation {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M]
    (oM : ManifoldOrientation (𝓡∂ 3) M 3)
    (p : M → Circle) (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p)
    (Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M))
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun x : ℝ × M => Φ x.1 x.2))
    (hΦ0 : ∀ q, Φ 0 q = q) (hΦadd : ∀ s t q, Φ (s + t) q = Φ s (Φ t q))
    (hΦp : ∀ t q, p (Φ t q) = Circle.exp t * p q)
    (fibre : ClosedCell 2 → M) (hfibre : IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ fibre)
    (hrange : range fibre = p ⁻¹' {1}) (o : ManifoldOrientation (𝓡∂ 2) (ClosedCell 2) 2) :
    ∃ ν : ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedCell 2,
      (∀ x, Φ (2 * Real.pi) (fibre (ν x)) = fibre x) ∧ ν.preservesOrientation o o := by
  let μ := monodromyDiffeomorph hΦ hΦadd hΦp hfibre hrange
  have hμ : ∀ x, fibre (μ x) = Φ (2 * Real.pi) (fibre x) :=
    fibre_monodromyDiffeomorph hΦ hΦadd hΦp hfibre hrange
  have hμo : μ.preservesOrientation o o :=
    DifferentialGeometry.Topology.ThreeManifold.monodromyDiffeomorph_preservesOrientation
      oM hp hΦ hΦ0 hΦadd hΦp hfibre hrange o
  refine ⟨μ.symm, fun x => ?_, Diffeomorph.preservesOrientation_symm hμo⟩
  rw [← hμ, Diffeomorph.apply_symm_apply]

end DifferentialGeometry.Topology.ThreeManifold.SolidTorus

end

end Monodromy

section ScrewQuotient


noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry

namespace Topology.ThreeManifold.SolidTorus

attribute [local instance] finrank_real_complex_fact'

def planeOf (x : DifferentialGeometry.Geometry.ModelCoordinates) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

@[simp] theorem planeOf_re (x : DifferentialGeometry.Geometry.ModelCoordinates) : (planeOf x).re = x 0 := by
  simp [planeOf]

@[simp] theorem planeOf_im (x : DifferentialGeometry.Geometry.ModelCoordinates) : (planeOf x).im = x 1 := by
  simp [planeOf]

theorem modelCoordinates_ext {x y : DifferentialGeometry.Geometry.ModelCoordinates} (h : planeOf x = planeOf y)
    (h2 : x 2 = y 2) : x = y := by
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [planeOf_re, planeOf_im] at h0 h1
  ext i
  fin_cases i
  exacts [h0, h1, h2]

def ofPlane (w : ℂ) (t : ℝ) : DifferentialGeometry.Geometry.ModelCoordinates := !₂[w.re, w.im, t]

@[simp] theorem planeOf_ofPlane (w : ℂ) (t : ℝ) : planeOf (ofPlane w t) = w := by
  apply Complex.ext <;> simp [ofPlane]

@[simp] theorem ofPlane_apply_two (w : ℂ) (t : ℝ) : ofPlane w t 2 = t := by
  simp [ofPlane]

theorem planeOf_planeRotation (t : ℝ) (x : DifferentialGeometry.Geometry.ModelCoordinates) :
    planeOf (DifferentialGeometry.Geometry.planeRotation t x) = (Circle.exp t : ℂ) * planeOf x := by
  apply Complex.ext
  · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring

theorem planeOf_add_fibreShift (s : ℝ) (x : DifferentialGeometry.Geometry.ModelCoordinates) :
    planeOf (x + DifferentialGeometry.Geometry.fibreShift s) = planeOf x := by
  apply Complex.ext <;> simp

theorem circleExp_mul_circleExp_neg (a : ℝ) (w : ℂ) :
    (Circle.exp a : ℂ) * ((Circle.exp (-a) : ℂ) * w) = w := by
  rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
    Circle.coe_one, one_mul]

theorem circleExp_neg_mul_circleExp (a : ℝ) (w : ℂ) :
    (Circle.exp (-a) : ℂ) * ((Circle.exp a : ℂ) * w) = w := by
  rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero,
    Circle.coe_one, one_mul]

namespace ScrewGroup

variable {θ ℓ : ℝ}

theorem _root_.DifferentialGeometry.Geometry.ScrewGroup.planeOf_smul (γ : DifferentialGeometry.Geometry.ScrewGroup θ ℓ) (x : DifferentialGeometry.Geometry.ModelCoordinates) :
    planeOf (γ • x) = (Circle.exp (θ * γ.shift) : ℂ) * planeOf x := by
  rw [DifferentialGeometry.Geometry.ScrewGroup.smul_def, DifferentialGeometry.Geometry.ScrewGroup.linearPart, DifferentialGeometry.Geometry.ScrewGroup.translationPart, planeOf_add_fibreShift, planeOf_planeRotation]

def _root_.DifferentialGeometry.Geometry.ScrewGroup.untwist (θ ℓ : ℝ) (x : DifferentialGeometry.Geometry.ModelCoordinates) : ℂ × Circle :=
  ((Circle.exp (-(θ * x 2 / ℓ)) : ℂ) * planeOf x, Circle.exp (2 * Real.pi * x 2 / ℓ))

theorem _root_.DifferentialGeometry.Geometry.ScrewGroup.untwist_smul [Fact (ℓ ≠ 0)] (γ : DifferentialGeometry.Geometry.ScrewGroup θ ℓ) (x : DifferentialGeometry.Geometry.ModelCoordinates) :
    DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ (γ • x) = DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ x := by
  have hℓ : ℓ ≠ 0 := Fact.out
  have h2 := DifferentialGeometry.Geometry.ScrewGroup.smul_apply_two γ x
  simp only [DifferentialGeometry.Geometry.ScrewGroup.untwist, h2, DifferentialGeometry.Geometry.ScrewGroup.planeOf_smul, Prod.mk.injEq]
  constructor
  · rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
    rw [show -(θ * (x 2 + ℓ * γ.shift) / ℓ) + θ * γ.shift = -(θ * x 2 / ℓ) by field_simp; ring]
  · rw [show 2 * Real.pi * (x 2 + ℓ * γ.shift) / ℓ =
        2 * Real.pi * x 2 / ℓ + γ.shift * (2 * Real.pi) by field_simp,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

theorem _root_.DifferentialGeometry.Geometry.ScrewGroup.contDiff_circleExp_coe {f : DifferentialGeometry.Geometry.ModelCoordinates → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => (Circle.exp (f x) : ℂ) := by
  simp only [Circle.coe_exp]
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const)

theorem _root_.DifferentialGeometry.Geometry.ScrewGroup.contDiff_planeOf : ContDiff ℝ ∞ planeOf := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ (fun q : DifferentialGeometry.Geometry.ModelCoordinates => q j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j).contDiff
  unfold planeOf
  exact (Complex.ofRealCLM.contDiff.comp (hc 0)).add
    ((Complex.ofRealCLM.contDiff.comp (hc 1)).mul contDiff_const)

theorem _root_.DifferentialGeometry.Geometry.ScrewGroup.contMDiff_untwist :
    ContMDiff (𝓡 3) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ (DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ) := by
  have h2 : ContDiff ℝ ∞ (fun q : DifferentialGeometry.Geometry.ModelCoordinates => q 2) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).contDiff
  refine ContMDiff.prodMk ?_ ?_
  · exact ((DifferentialGeometry.Geometry.ScrewGroup.contDiff_circleExp_coe ((contDiff_const.mul h2).div_const ℓ).neg).mul
      DifferentialGeometry.Geometry.ScrewGroup.contDiff_planeOf).contMDiff
  · exact contMDiff_circleExp.comp ((contDiff_const.mul h2).div_const ℓ).contMDiff

def _root_.DifferentialGeometry.Geometry.ScrewGroup.screwPhase (ℓ t : ℝ) : Circle := Circle.exp (2 * Real.pi * t / ℓ)

def _root_.DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight (ℓ : ℝ) (x₀ : DifferentialGeometry.Geometry.ModelCoordinates) (c : ℂ) : ℝ :=
  x₀ 2 + ℓ * Complex.arg c / (2 * Real.pi)

def _root_.DifferentialGeometry.Geometry.ScrewGroup.untwistLift (θ ℓ : ℝ) (x₀ : DifferentialGeometry.Geometry.ModelCoordinates) (y : ℂ × Circle) : DifferentialGeometry.Geometry.ModelCoordinates :=
  ofPlane
    ((Circle.exp (θ * DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight ℓ x₀ (y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) / ℓ) : ℂ) *
      y.1)
    (DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight ℓ x₀ (y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle))

theorem _root_.DifferentialGeometry.Geometry.ScrewGroup.contDiffAt_liftChart (x₀ : DifferentialGeometry.Geometry.ModelCoordinates) {z : ℂ × ℂ}
    (hz : z.2 ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => ofPlane
      ((Circle.exp (θ * DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight ℓ x₀ z.2 / ℓ) : ℂ) * z.1)
      (DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight ℓ x₀ z.2)) z := by
  have hh : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight ℓ x₀ z.2) z := by
    unfold DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight
    exact contDiffAt_const.add ((contDiffAt_const.mul
      ((DifferentialGeometry.Topology.contDiffAt_arg_of_mem_slitPlane hz).comp z contDiffAt_snd)).div_const _)
  have he : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ =>
      (Circle.exp (θ * DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight ℓ x₀ z.2 / ℓ) : ℂ) * z.1) z := by
    simp only [Circle.coe_exp]
    exact (Complex.contDiff_exp.contDiffAt.comp z ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((contDiffAt_const.mul hh).div_const ℓ)).mul contDiffAt_const)).mul contDiffAt_fst
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp z he
  · exact Complex.imCLM.contDiff.contDiffAt.comp z he
  · exact hh

theorem _root_.DifferentialGeometry.Geometry.ScrewGroup.contMDiffAt_untwistLift (x₀ : DifferentialGeometry.Geometry.ModelCoordinates) {y : ℂ × Circle}
    (hy : ((y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ (DifferentialGeometry.Geometry.ScrewGroup.untwistLift θ ℓ x₀) y := by
  have hι : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun y : ℂ × Circle => (y.1, ((y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ))) y := by
    refine contMDiffAt_fst.prodMk_space ?_
    simp only [Circle.coe_mul]
    exact ((contDiff_id.mul contDiff_const).contDiffAt).comp_contMDiffAt
      ((contMDiff_coe_sphere.contMDiffAt).comp y contMDiffAt_snd)
  exact ContDiffAt.comp_contMDiffAt (x := y)
    (f := fun y : ℂ × Circle => (y.1, ((y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ)))
    (DifferentialGeometry.Geometry.ScrewGroup.contDiffAt_liftChart (θ := θ) (ℓ := ℓ) x₀ hy) hι

theorem _root_.DifferentialGeometry.Geometry.ScrewGroup.untwist_snd_mul_inv (x₀ x : DifferentialGeometry.Geometry.ModelCoordinates) :
    (DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ x).2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ = Circle.exp (2 * Real.pi * (x 2 - x₀ 2) / ℓ) := by
  simp only [DifferentialGeometry.Geometry.ScrewGroup.untwist, DifferentialGeometry.Geometry.ScrewGroup.screwPhase]
  rw [← Circle.exp_neg, ← Circle.exp_add]
  congr 1
  ring

theorem _root_.DifferentialGeometry.Geometry.ScrewGroup.untwistLift_two (x₀ : DifferentialGeometry.Geometry.ModelCoordinates) (y : ℂ × Circle) :
    DifferentialGeometry.Geometry.ScrewGroup.untwistLift θ ℓ x₀ y 2 = DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight ℓ x₀ (y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) := by
  simp [DifferentialGeometry.Geometry.ScrewGroup.untwistLift]

variable [Fact (ℓ ≠ 0)]

def _root_.DifferentialGeometry.Geometry.ScrewGroup.untwistChart (θ ℓ : ℝ) [Fact (ℓ ≠ 0)] (x₀ : DifferentialGeometry.Geometry.ModelCoordinates) :
    PartialDiffeomorph (𝓡 3) (𝓘(ℝ, ℂ).prod (𝓡 1)) DifferentialGeometry.Geometry.ModelCoordinates (ℂ × Circle) ∞ where
  toFun := DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ
  invFun := DifferentialGeometry.Geometry.ScrewGroup.untwistLift θ ℓ x₀
  source := {x | |2 * Real.pi * (x 2 - x₀ 2) / ℓ| < Real.pi}
  target := {y | ((y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane}
  map_source' x hx := by
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |2 * Real.pi * (x 2 - x₀ 2) / ℓ| < Real.pi from hx)
    change (((DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ x).2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane
    rw [DifferentialGeometry.Geometry.ScrewGroup.untwist_snd_mul_inv, Complex.mem_slitPlane_iff_arg, Circle.arg_exp h1 h2.le]
    exact ⟨h2.ne, Circle.coe_ne_zero _⟩
  map_target' y hy := by
    have hℓ : ℓ ≠ 0 := Fact.out
    have hy' : ((y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane := hy
    change |2 * Real.pi * (DifferentialGeometry.Geometry.ScrewGroup.untwistLift θ ℓ x₀ y 2 - x₀ 2) / ℓ| < Real.pi
    have h1 := Complex.neg_pi_lt_arg ((y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ)
    have h2 := Complex.arg_lt_pi_iff.2 ((Complex.mem_slitPlane_iff.1 hy').imp le_of_lt id)
    rw [DifferentialGeometry.Geometry.ScrewGroup.untwistLift_two, abs_lt]
    have he : 2 * Real.pi *
        (DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight ℓ x₀ (y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) - x₀ 2) / ℓ =
        Complex.arg ((y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ) := by
      unfold DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight
      field_simp
      ring
    rw [he]
    exact ⟨h1, h2⟩
  left_inv' x hx := by
    have hℓ : ℓ ≠ 0 := Fact.out
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |2 * Real.pi * (x 2 - x₀ 2) / ℓ| < Real.pi from hx)
    have hh :
        DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight ℓ x₀ ((DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ x).2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) = x 2 := by
      rw [DifferentialGeometry.Geometry.ScrewGroup.untwist_snd_mul_inv, DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight, Circle.arg_exp h1 h2.le]
      field_simp
      ring
    change DifferentialGeometry.Geometry.ScrewGroup.untwistLift θ ℓ x₀ (DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ x) = x
    apply modelCoordinates_ext
    · rw [DifferentialGeometry.Geometry.ScrewGroup.untwistLift, planeOf_ofPlane, hh]
      exact circleExp_mul_circleExp_neg _ _
    · rw [DifferentialGeometry.Geometry.ScrewGroup.untwistLift_two, hh]
  right_inv' y hy := by
    have hℓ : ℓ ≠ 0 := Fact.out
    change DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ (DifferentialGeometry.Geometry.ScrewGroup.untwistLift θ ℓ x₀ y) = y
    have hh : 2 * Real.pi * DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight ℓ x₀ (y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) / ℓ =
        2 * Real.pi * x₀ 2 / ℓ + Complex.arg ((y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ) := by
      unfold DifferentialGeometry.Geometry.ScrewGroup.screwLiftHeight
      field_simp
    refine Prod.ext ?_ ?_
    · change (Circle.exp (-(θ * DifferentialGeometry.Geometry.ScrewGroup.untwistLift θ ℓ x₀ y 2 / ℓ)) : ℂ) *
        planeOf (DifferentialGeometry.Geometry.ScrewGroup.untwistLift θ ℓ x₀ y) = y.1
      rw [DifferentialGeometry.Geometry.ScrewGroup.untwistLift_two, DifferentialGeometry.Geometry.ScrewGroup.untwistLift, planeOf_ofPlane]
      exact circleExp_neg_mul_circleExp _ _
    · change Circle.exp (2 * Real.pi * DifferentialGeometry.Geometry.ScrewGroup.untwistLift θ ℓ x₀ y 2 / ℓ) = y.2
      rw [DifferentialGeometry.Geometry.ScrewGroup.untwistLift_two, hh, Circle.exp_add, Circle.exp_arg]
      change DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2) * (y.2 * (DifferentialGeometry.Geometry.ScrewGroup.screwPhase ℓ (x₀ 2))⁻¹) = y.2
      rw [mul_comm, mul_assoc, inv_mul_cancel, mul_one]
  open_source := by
    have hc : Continuous fun x : DifferentialGeometry.Geometry.ModelCoordinates => x 2 :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).continuous
    exact isOpen_lt (by fun_prop) continuous_const
  open_target := Complex.isOpen_slitPlane.preimage
    (continuous_subtype_val.comp (continuous_snd.mul continuous_const))
  contMDiffOn_toFun := DifferentialGeometry.Geometry.ScrewGroup.contMDiff_untwist.contMDiffOn
  contMDiffOn_invFun y hy := (DifferentialGeometry.Geometry.ScrewGroup.contMDiffAt_untwistLift x₀ hy).contMDiffWithinAt

theorem _root_.DifferentialGeometry.Geometry.ScrewGroup.mem_untwistChart_source (x₀ : DifferentialGeometry.Geometry.ModelCoordinates) : x₀ ∈ (DifferentialGeometry.Geometry.ScrewGroup.untwistChart θ ℓ x₀).source := by
  change |2 * Real.pi * (x₀ 2 - x₀ 2) / ℓ| < Real.pi
  simp [Real.pi_pos]

end ScrewGroup

abbrev ScrewQuotient (θ ℓ : ℝ) : Type :=
  MulAction.orbitRel.Quotient (DifferentialGeometry.Geometry.ScrewGroup θ ℓ) DifferentialGeometry.Geometry.ModelCoordinates

namespace ScrewGroup

variable {θ ℓ : ℝ} [Fact (ℓ ≠ 0)]

def _root_.DifferentialGeometry.Geometry.ScrewGroup.untwistQuotient (θ ℓ : ℝ) [Fact (ℓ ≠ 0)] : ScrewQuotient θ ℓ → ℂ × Circle :=
  Quotient.lift (DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ) fun a b h => by
    obtain ⟨γ, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    exact DifferentialGeometry.Geometry.ScrewGroup.untwist_smul γ b

@[simp] theorem _root_.DifferentialGeometry.Geometry.ScrewGroup.untwistQuotient_mk (x : DifferentialGeometry.Geometry.ModelCoordinates) :
    DifferentialGeometry.Geometry.ScrewGroup.untwistQuotient θ ℓ (Quotient.mk'' x) = DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ x :=
  rfl

theorem _root_.DifferentialGeometry.Geometry.ScrewGroup.isLocalDiffeomorph_untwistQuotient :
    IsLocalDiffeomorph (𝓡 3) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ (DifferentialGeometry.Geometry.ScrewGroup.untwistQuotient θ ℓ) := by
  intro q
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  obtain ⟨Ψ, hx, heq⟩ := MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (G := DifferentialGeometry.Geometry.ScrewGroup θ ℓ) (M := DifferentialGeometry.Geometry.ModelCoordinates) (n := ∞) (𝓡 3) x
  have hΨx : Ψ x = Quotient.mk'' x := (heq hx).symm
  refine ⟨Ψ.symm.trans (DifferentialGeometry.Geometry.ScrewGroup.untwistChart θ ℓ x), ⟨?_, ?_⟩, fun y hy => ?_⟩
  · rw [← hΨx]
    exact Ψ.toPartialEquiv.map_source hx
  · change Ψ.toPartialEquiv.symm (Quotient.mk'' x) ∈ (DifferentialGeometry.Geometry.ScrewGroup.untwistChart θ ℓ x).source
    rw [← hΨx, Ψ.toPartialEquiv.left_inv hx]
    exact DifferentialGeometry.Geometry.ScrewGroup.mem_untwistChart_source x
  · have hy1 : y ∈ Ψ.toPartialEquiv.target := hy.1
    have hy' : y = Quotient.mk'' (Ψ.toPartialEquiv.symm y) := by
      change y = Quotient.mk (MulAction.orbitRel (DifferentialGeometry.Geometry.ScrewGroup θ ℓ) DifferentialGeometry.Geometry.ModelCoordinates) (Ψ.toPartialEquiv.symm y)
      rw [heq (Ψ.toPartialEquiv.map_target hy1), Ψ.toPartialEquiv.right_inv hy1]
    change DifferentialGeometry.Geometry.ScrewGroup.untwistQuotient θ ℓ y = DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ (Ψ.toPartialEquiv.symm y)
    conv_lhs => rw [hy']
    rfl

theorem _root_.DifferentialGeometry.Geometry.ScrewGroup.bijective_untwistQuotient : Function.Bijective (DifferentialGeometry.Geometry.ScrewGroup.untwistQuotient θ ℓ) := by
  have hℓ : ℓ ≠ 0 := Fact.out
  constructor
  · rintro ⟨x⟩ ⟨y⟩ h
    change DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ x = DifferentialGeometry.Geometry.ScrewGroup.untwist θ ℓ y at h
    simp only [DifferentialGeometry.Geometry.ScrewGroup.untwist, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have hx2 : x 2 = y 2 + ℓ * m := by
      field_simp at hm
      linarith
    apply Quot.sound
    refine MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨⟨m⟩, ?_⟩)
    apply modelCoordinates_ext
    · have h1' := congrArg (fun c => (Circle.exp (θ * x 2 / ℓ) : ℂ) * c) h1
      simp only [circleExp_mul_circleExp_neg] at h1'
      rw [DifferentialGeometry.Geometry.ScrewGroup.planeOf_smul, h1', ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, hx2]
      rw [show θ * (y 2 + ℓ * m) / ℓ + -(θ * y 2 / ℓ) = θ * m by field_simp; ring]
    · rw [DifferentialGeometry.Geometry.ScrewGroup.smul_apply_two, hx2]
  · rintro ⟨w, u⟩
    refine ⟨Quotient.mk'' (ofPlane ((Circle.exp (θ * (ℓ * Complex.arg (u : ℂ) / (2 * Real.pi)) / ℓ)
      : ℂ) * w) (ℓ * Complex.arg (u : ℂ) / (2 * Real.pi))), ?_⟩
    rw [DifferentialGeometry.Geometry.ScrewGroup.untwistQuotient_mk]
    simp only [DifferentialGeometry.Geometry.ScrewGroup.untwist, planeOf_ofPlane, ofPlane_apply_two, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · exact circleExp_neg_mul_circleExp _ _
    · rw [show 2 * Real.pi * (ℓ * Complex.arg (u : ℂ) / (2 * Real.pi)) / ℓ =
        Complex.arg (u : ℂ) by field_simp]
      exact Circle.exp_arg u

end ScrewGroup

end Topology.ThreeManifold.SolidTorus

namespace Topology.ThreeManifold.SolidTorus

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.ScrewGroup

def untwistDiffeo (θ ℓ : ℝ) [Fact (ℓ ≠ 0)] :
    ScrewQuotient θ ℓ ≃ₘ⟮𝓡 3, 𝓘(ℝ, ℂ).prod (𝓡 1)⟯ ℂ × Circle :=
  isLocalDiffeomorph_untwistQuotient.diffeomorphOfBijective bijective_untwistQuotient

end Topology.ThreeManifold.SolidTorus

end DifferentialGeometry

end

end ScrewQuotient
