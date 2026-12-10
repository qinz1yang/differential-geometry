module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Nat.Nth
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Topology.Diffeomorph.IntervalGerm
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ContDiffOn
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.StereographicAntipodal
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Noetherian.Basic
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section
section

set_option autoImplicit false
noncomputable section

open Set Manifold Filter Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphericalTubeSystem

universe u
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "Unit" => Icc (0 : ℝ) 1
local notation "Interval" => Icc (-2 : ℝ) 2
local notation "CI" => ModelWithCorners.prod (𝓡 2) (𝓡∂ 1)
local notation "PI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)

def parameterAffine : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toFun t := (t + 1) / 2
  invFun t := 2 * t - 1
  left_inv t := by dsimp; ring
  right_inv t := by dsimp; ring
  contMDiff_toFun := (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => (t + 1) / 2)).contMDiff
  contMDiff_invFun := (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 2 * t - 1)).contMDiff

def unitTubeParameter (t : ℝ) : Unit := projIcc 0 1 zero_le_one (parameterAffine t)

private theorem unitTubeParameter_eq {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    unitTubeParameter t = (⟨(t + 1) / 2, by constructor <;> linarith [ht.1, ht.2]⟩ : Unit) := by
  apply projIcc_of_mem

private theorem unitTubeParameter_val_eventually {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (Subtype.val : Unit → ℝ) ∘ unitTubeParameter =ᶠ[𝓝 t] parameterAffine := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [Function.comp_apply, unitTubeParameter_eq hs]
  rfl

private theorem unitTubeParameter_contMDiffAt {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ unitTubeParameter t := by
  apply (ContMDiffAt.iff_comp_isImmersionAt
    ((isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).isImmersion.isImmersionAt
      (unitTubeParameter t))).mpr
  refine ⟨continuous_projIcc.continuousAt.comp parameterAffine.continuous.continuousAt, ?_⟩
  exact (unitTubeParameter_val_eventually ht).contMDiffAt_iff.mpr parameterAffine.contMDiff.contMDiffAt

private theorem unitTubeParameter_injective_mfderiv {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) unitTubeParameter t) := by
  have hchain := mfderiv_comp t
    ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiableAt (by simp))
    ((unitTubeParameter_contMDiffAt ht).mdifferentiableAt (by simp))
  rw [(unitTubeParameter_val_eventually ht).mfderiv_eq] at hchain
  replace hchain : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) parameterAffine t =
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Unit → ℝ) (unitTubeParameter t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) unitTubeParameter t) :=
    (ContinuousLinearMap.ext fun _ => rfl).trans hchain
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) parameterAffine t) :=
    (parameterAffine.mfderivToContinuousLinearEquiv (by simp) t).injective
  rw [hchain] at hinj
  change Injective ((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Unit → ℝ) (unitTubeParameter t)) ∘
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) unitTubeParameter t) at hinj
  exact hinj.of_comp

def expandedTubeParameter (t : Unit) : Interval :=
  ⟨2 * t.val - 1, by constructor <;> linarith [t.property.1, t.property.2]⟩

private theorem expandedTubeParameter_contMDiff :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ expandedTubeParameter := by
  apply (contMDiff_iff_comp_subtypeVal_Icc (n := ∞)).mpr
  have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞
      (fun t : Unit => parameterAffine.symm t.val) :=
    parameterAffine.symm.contMDiff.comp contMDiff_subtypeVal_Icc
  exact ⟨h.continuous.subtype_mk _, h⟩

private theorem expandedTubeParameter_injective_mfderiv (t : Unit) :
    Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) expandedTubeParameter t) := by
  have hval := (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiableAt (by simp) (x := t)
  have hf := parameterAffine.symm.contMDiff.mdifferentiableAt (by simp) (x := t.val)
  have hchain := mfderiv_comp t hf hval
  have hi : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
      ((Subtype.val : Interval → ℝ) ∘ expandedTubeParameter) t) := by
    rw [show (Subtype.val : Interval → ℝ) ∘ expandedTubeParameter =
      parameterAffine.symm ∘ (Subtype.val : Unit → ℝ) from rfl, hchain]
    exact (parameterAffine.symm.mfderivToContinuousLinearEquiv (by simp) t.val).injective.comp
      ((isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).isImmersion.isImmersionAt t
        |>.mfderiv_injective (by simp))
  rw [mfderiv_comp t
    ((contMDiff_subtypeVal_Icc (x := (-2 : ℝ)) (y := 2) (n := ∞)).mdifferentiableAt (by simp))
    (expandedTubeParameter_contMDiff.mdifferentiableAt (by simp))] at hi
  change Injective ((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Interval → ℝ) (expandedTubeParameter t)) ∘
    (mfderiv (𝓡∂ 1) (𝓡∂ 1) expandedTubeParameter t)) at hi
  exact hi.of_comp

private theorem expandedTubeParameter_injective : Injective expandedTubeParameter := by
  intro s t h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  change 2 * s.val - 1 = 2 * t.val - 1 at h'
  linarith

variable {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M)

def reparametrizedTube (a : T.Index) (Ψ : Diffeomorph CI CI (S2 × Unit) (S2 × Unit) ∞)
    (p : S2 × ℝ) : M.Carrier :=
  T.tube a ((Ψ (p.1, unitTubeParameter p.2)).1,
    expandedTubeParameter (Ψ (p.1, unitTubeParameter p.2)).2)

private theorem reparametrizedTube_contMDiffAt (a : T.Index)
    (Ψ : Diffeomorph CI CI (S2 × Unit) (S2 × Unit) ∞)
    {p : S2 × ℝ} (hp : p.2 ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt PI (𝓡 3) ∞ (T.reparametrizedTube a Ψ) p := by
  have h1 : ContMDiffAt PI CI ∞ (Prod.map id unitTubeParameter) p :=
    contMDiffAt_id.prodMap (unitTubeParameter_contMDiffAt hp)
  have h2 : ContMDiff CI CI ∞ (Prod.map (id : S2 → S2) expandedTubeParameter) :=
    contMDiff_id.prodMap expandedTubeParameter_contMDiff
  exact (T.smooth a).contMDiff.contMDiffAt.comp p
    (h2.contMDiffAt.comp p (Ψ.contMDiff.contMDiffAt.comp p h1))

private theorem reparametrizedTube_injective_mfderiv (a : T.Index)
    (Ψ : Diffeomorph CI CI (S2 × Unit) (S2 × Unit) ∞)
    {p : S2 × ℝ} (hp : p.2 ∈ Ioo (-1 : ℝ) 1) :
    Injective (mfderiv PI (𝓡 3) (T.reparametrizedTube a Ψ) p) := by
  let j : S2 × ℝ → S2 × Unit := Prod.map id unitTubeParameter
  let k : S2 × Unit → S2 × Interval := Prod.map id expandedTubeParameter
  have hj : ContMDiffAt PI CI ∞ j p := contMDiffAt_id.prodMap (unitTubeParameter_contMDiffAt hp)
  have hk : ContMDiff CI CI ∞ k := contMDiff_id.prodMap expandedTubeParameter_contMDiff
  have hDj : Injective (mfderiv PI CI j p) := by
    rw [mfderiv_prodMap mdifferentiableAt_id
      ((unitTubeParameter_contMDiffAt hp).mdifferentiableAt (by simp)), mfderiv_id]
    exact Function.injective_id.prodMap (unitTubeParameter_injective_mfderiv hp)
  have hDk : Injective (mfderiv CI CI k (Ψ (j p))) := by
    rw [mfderiv_prodMap mdifferentiableAt_id
      (expandedTubeParameter_contMDiff.mdifferentiableAt (by simp)), mfderiv_id]
    exact Function.injective_id.prodMap (expandedTubeParameter_injective_mfderiv _)
  change Injective (mfderiv PI (𝓡 3) ((T.tube a) ∘ k ∘ Ψ ∘ j) p)
  rw [mfderiv_comp p ((T.smooth a).contMDiff.mdifferentiableAt (by simp))
    ((hk.contMDiffAt.comp p (Ψ.contMDiff.contMDiffAt.comp p hj)).mdifferentiableAt (by simp))]
  rw [mfderiv_comp p (hk.mdifferentiableAt (by simp))
    ((Ψ.contMDiff.contMDiffAt.comp p hj).mdifferentiableAt (by simp))]
  rw [mfderiv_comp p (Ψ.contMDiff.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
  exact ((T.smooth a).isImmersion.isImmersionAt _ |>.mfderiv_injective (by simp)).comp
    (hDk.comp ((Ψ.mfderivToContinuousLinearEquiv (by simp) (j p)).injective.comp hDj))

theorem isLocalDiffeomorphAt_reparametrizedTube (a : T.Index)
    (Ψ : Diffeomorph CI CI (S2 × Unit) (S2 × Unit) ∞)
    {p : S2 × ℝ} (hp : p.2 ∈ Ioo (-1 : ℝ) 1) :
    IsLocalDiffeomorphAt PI (𝓡 3) ∞ (T.reparametrizedTube a Ψ) p := by
  let U : Set (S2 × ℝ) := {q | q.2 ∈ Ioo (-1 : ℝ) 1}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_snd
  have hs : ContMDiffOn PI (𝓡 3) ∞ (T.reparametrizedTube a Ψ) U :=
    fun q hq => (reparametrizedTube_contMDiffAt T a Ψ hq).contMDiffWithinAt
  let D : (E2 × ℝ) →L[ℝ] E3 := mfderiv PI (𝓡 3) (T.reparametrizedTube a Ψ) p
  have hD : Injective D := reparametrizedTube_injective_mfderiv T a Ψ hp
  let A : (E2 × ℝ) ≃L[ℝ] E3 :=
    (D.toLinearMap.linearEquivOfInjective hD (by simp)).toContinuousLinearEquiv
  exact Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    (T.reparametrizedTube a Ψ) hs hU p hp A
    ((reparametrizedTube_contMDiffAt T a Ψ hp).mdifferentiableAt (by simp)).hasMFDerivAt

theorem reparametrizedTube_injOn (a : T.Index)
    (Ψ : Diffeomorph CI CI (S2 × Unit) (S2 × Unit) ∞) :
    InjOn (T.reparametrizedTube a Ψ) {p : S2 × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1} := by
  intro p hp q hq heq
  have ht := (T.smooth a).isEmbedding.injective heq
  have hΨ : Ψ (p.1, unitTubeParameter p.2) = Ψ (q.1, unitTubeParameter q.2) :=
    Prod.ext (congrArg (fun z : S2 × Interval => z.1) ht)
      (expandedTubeParameter_injective (congrArg (fun z : S2 × Interval => z.2) ht))
  have hpq := Ψ.injective hΨ
  refine Prod.ext (congrArg (fun z : S2 × Unit => z.1) hpq) ?_
  have htime := congrArg (fun z : S2 × Unit => z.2.val) hpq
  rw [unitTubeParameter_eq hp, unitTubeParameter_eq hq] at htime
  dsimp at htime
  linarith

theorem reparametrizedTube_apply_of_preserves_time (a : T.Index)
    (Ψ : Diffeomorph CI CI (S2 × Unit) (S2 × Unit) ∞)
    (hΨ : ∀ p, (Ψ p).2 = p.2) (p : S2 × ℝ) (hp : p.2 ∈ Ioo (-1 : ℝ) 1) :
    T.reparametrizedTube a Ψ p = T.tube a
      ((Ψ (p.1, ⟨(p.2 + 1) / 2, by constructor <;> linarith [hp.1, hp.2]⟩)).1,
        ⟨p.2, by constructor <;> linarith [hp.1, hp.2]⟩) := by
  unfold reparametrizedTube
  rw [unitTubeParameter_eq hp, hΨ]
  congr 1
  refine Prod.ext rfl ?_
  exact Subtype.ext (by dsimp [expandedTubeParameter]; ring)

private def negateRadius : ℝ ≃ₘ[ℝ] ℝ where
  toFun t := -t
  invFun t := -t
  left_inv t := neg_neg t
  right_inv t := neg_neg t
  contMDiff_toFun := contMDiff_id.neg
  contMDiff_invFun := contMDiff_id.neg

theorem isLocalDiffeomorphAt_reparametrizedTube_comp_radius (a : T.Index)
    (Ψ : Diffeomorph CI CI (S2 × Unit) (S2 × Unit) ∞)
    (ρ : ℝ ≃ₘ[ℝ] ℝ) (side : Bool) {q : S2 × ℝ}
    (hq : ρ q.2 ∈ Ioo (-1 : ℝ) 1) :
    IsLocalDiffeomorphAt PI (𝓡 3) ∞
      (fun p : S2 × ℝ => T.reparametrizedTube a Ψ
        (p.1, if side then ρ p.2 else -ρ p.2)) q := by
  let D : ℝ ≃ₘ[ℝ] ℝ := if side then ρ else ρ.trans negateRadius
  let R : Diffeomorph PI PI (S2 × ℝ) (S2 × ℝ) ∞ :=
    (Diffeomorph.refl (𝓡 2) S2 ∞).prodCongr D
  have hr : (R q).2 ∈ Ioo (-1 : ℝ) 1 := by
    change (if side then ρ else ρ.trans negateRadius) q.2 ∈ Ioo (-1 : ℝ) 1
    cases side with
    | true => exact hq
    | false =>
      change -ρ q.2 ∈ Ioo (-1 : ℝ) 1
      constructor <;> linarith [hq.1,hq.2]
  have h := (R.isLocalDiffeomorph q).comp (𝓡 3) M.Carrier
    (T.isLocalDiffeomorphAt_reparametrizedTube a Ψ hr)
  cases side <;> exact h

theorem isLocalDiffeomorphAt_reparametrizedTube_comp_radius_of_strictMono (a : T.Index)
    (Ψ : Diffeomorph CI CI (S2 × Unit) (S2 × Unit) ∞)
    (ρ : ℝ ≃ₘ[ℝ] ℝ) (hρ : StrictMono (ρ : ℝ → ℝ))
    (hzero : ρ (1 / 4) = 0) (hone : ρ 1 = 1) (side : Bool)
    {q : S2 × ℝ} (hq : q.2 ∈ Ioo (1 / 4 : ℝ) 1) :
    IsLocalDiffeomorphAt PI (𝓡 3) ∞
      (fun p : S2 × ℝ => T.reparametrizedTube a Ψ
        (p.1, if side then ρ p.2 else -ρ p.2)) q := by
  apply T.isLocalDiffeomorphAt_reparametrizedTube_comp_radius a Ψ ρ side
  have hlo := hρ hq.1
  have hhi := hρ hq.2
  rw [hzero] at hlo
  rw [hone] at hhi
  exact ⟨lt_trans (by norm_num) hlo, hhi⟩

theorem reparametrizedTube_apply (a : T.Index)
    (Ψ : Diffeomorph CI CI (S2 × Unit) (S2 × Unit) ∞)
    (p : S2 × ℝ) (hp : p.2 ∈ Ioo (-1 : ℝ) 1) :
    T.reparametrizedTube a Ψ p =
      let q := Ψ (p.1, ⟨(p.2 + 1) / 2, by constructor <;> linarith [hp.1,hp.2]⟩)
      T.tube a (q.1, ⟨2 * q.2.val - 1, by constructor <;> linarith [q.2.property.1,q.2.property.2]⟩) := by
  unfold reparametrizedTube
  rw [unitTubeParameter_eq hp]
  rfl

end DifferentialGeometry.Topology.SphericalTubeSystem
end
end

noncomputable section

open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphericalTubeSystem

private theorem exists_radius_diffeomorph (L : ℝ) (hL : 0 < L) :
    ∃ ρ : ℝ ≃ₘ[ℝ] ℝ,
      ρ (L / 4) = 0 ∧ ρ L = 1 ∧ (∀ r, 0 < deriv ρ r) ∧
      ρ '' Icc (L / 4) L = Icc 0 1 ∧
      ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
        (∀ t, |t| ≤ δ → -ρ (L / 4 * (1 + t)) = -(L / 4) * t ∧
          ρ (L / 4 * (1 - t)) = -(L / 4) * t) ∧
        ∀ r, L - ε ≤ r → ρ r = r - L + 1 := by
  obtain ⟨ρ, hzero, hone, hpos, himage, δ₀, ε, hδ₀, hε, hlo, hhi⟩ :=
    Diffeomorph.exists_interval_diffeomorph_eq_translation_near_endpoints
      (by linarith : L / 4 < L) (by norm_num : (0 : ℝ) < 1)
  refine ⟨ρ, hzero, hone, hpos, himage, δ₀ / (L / 4), ε,
    div_pos hδ₀ (by positivity), hε, ?_, hhi⟩
  intro t ht
  have hprod : L / 4 * |t| ≤ δ₀ := by
    have h := (le_div_iff₀ (by positivity : 0 < L / 4)).mp ht
    nlinarith
  have hleft : |L / 4 * (1 + t) - L / 4| ≤ δ₀ := by
    rw [show L / 4 * (1 + t) - L / 4 = L / 4 * t by ring,
      abs_mul, abs_of_pos (by positivity : 0 < L / 4)]
    exact hprod
  have hright : |L / 4 * (1 - t) - L / 4| ≤ δ₀ := by
    rw [show L / 4 * (1 - t) - L / 4 = -(L / 4 * t) by ring,
      abs_neg, abs_mul, abs_of_pos (by positivity : 0 < L / 4)]
    exact hprod
  rw [hlo _ hleft, hlo _ hright]
  constructor <;> ring

private def annulusSeamCoordinate (ρ : ℝ → ℝ) (L t : ℝ) : ℝ :=
  if 0 ≤ t then -ρ (L / 4 * (1 + t)) else ρ (L / 4 * (1 - t))

private theorem annulusSeamCoordinate_eventuallyEq (ρ : ℝ → ℝ) (L δ : ℝ)
    (hδ : 0 < δ)
    (hρ : ∀ t, |t| ≤ δ → -ρ (L / 4 * (1 + t)) = -(L / 4) * t ∧
      ρ (L / 4 * (1 - t)) = -(L / 4) * t) :
    annulusSeamCoordinate ρ L =ᶠ[𝓝 0] (fun t => -(L / 4) * t) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  have habs : |t| ≤ δ := (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht : |t| < δ).le
  unfold annulusSeamCoordinate
  split_ifs
  · exact (hρ t habs).1
  · exact (hρ t habs).2

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "CI" => ModelWithCorners.prod (𝓡 2) (𝓡∂ 1)
local notation "PI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)

variable {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M)

private def seamReparametrization (L : ℝ) (hL : 0 < L) :
    (S2 × ℝ) ≃ₘ⟮PI, PI⟯ (S2 × ℝ) :=
  (Manifold.sphereAntipodalDiffeomorph (E := E3) (n := 2)).prodCongr
    ((LinearEquiv.smulOfNeZero ℝ ℝ (-(L / 4)) (neg_ne_zero.mpr (div_ne_zero (ne_of_gt hL) (by norm_num)))).toContinuousLinearEquiv.toDiffeomorph)

private def annulusSeamMap (a : T.Index)
    (Ψ : (S2 × unitInterval) ≃ₘ⟮CI, CI⟯ (S2 × unitInterval)) (L : ℝ) (ρ : ℝ → ℝ)
    (p : S2 × ℝ) : M.Carrier :=
  T.reparametrizedTube a Ψ (-p.1, annulusSeamCoordinate ρ L p.2)

private theorem annulusSeamMap_eventuallyEq (a : T.Index)
    (Ψ : (S2 × unitInterval) ≃ₘ⟮CI, CI⟯ (S2 × unitInterval)) (L : ℝ) (hL : 0 < L)
    (ρ : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hρ : ∀ t, |t| ≤ δ → -ρ (L / 4 * (1 + t)) = -(L / 4) * t ∧
      ρ (L / 4 * (1 - t)) = -(L / 4) * t) (z : S2) :
    annulusSeamMap T a Ψ L ρ =ᶠ[𝓝 (z, (0 : ℝ))]
      (T.reparametrizedTube a Ψ) ∘ seamReparametrization L hL := by
  have h := (annulusSeamCoordinate_eventuallyEq ρ L δ hδ hρ).comp_tendsto
    (continuous_snd.tendsto (z, (0 : ℝ)))
  filter_upwards [h] with p hp
  change T.reparametrizedTube a Ψ (-p.1, annulusSeamCoordinate ρ L p.2) = _
  change annulusSeamCoordinate ρ L p.2 = -(L / 4) * p.2 at hp
  rw [hp]
  rfl

private theorem isLocalDiffeomorphAt_annulusSeamMap (a : T.Index)
    (Ψ : (S2 × unitInterval) ≃ₘ⟮CI, CI⟯ (S2 × unitInterval)) (L : ℝ) (hL : 0 < L)
    (ρ : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hρ : ∀ t, |t| ≤ δ → -ρ (L / 4 * (1 + t)) = -(L / 4) * t ∧
      ρ (L / 4 * (1 - t)) = -(L / 4) * t) (z : S2) :
    IsLocalDiffeomorphAt PI (𝓡 3) ∞ (annulusSeamMap T a Ψ L ρ) (z, 0) := by
  have h := (seamReparametrization L hL).isLocalDiffeomorph (z, (0 : ℝ))
  have ht := T.isLocalDiffeomorphAt_reparametrizedTube a Ψ
    (p := seamReparametrization L hL (z, 0)) (by change -(L / 4) * 0 ∈ Ioo (-1 : ℝ) 1; norm_num)
  have hc := h.comp (𝓡 3) M.Carrier ht
  exact DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq
    (annulusSeamMap_eventuallyEq T a Ψ L hL ρ δ hδ hρ z) hc

theorem isLocalDiffeomorphAt_annulus_seam_of_eventuallyEq (a : T.Index)
    (Ψ : (S2 × unitInterval) ≃ₘ⟮CI, CI⟯ (S2 × unitInterval)) (L : ℝ) (hL : 0 < L)
    (ρ : ℝ → ℝ) (hρ : ρ =ᶠ[𝓝 (L / 4)] (fun r => r - L / 4)) (z : S2) :
    IsLocalDiffeomorphAt PI (𝓡 3) ∞
      (fun p : S2 × ℝ => T.reparametrizedTube a Ψ
        (-p.1, if 0 ≤ p.2 then -ρ (L / 4 * (1 + p.2)) else ρ (L / 4 * (1 - p.2))))
      (z, 0) := by
  obtain ⟨ε, hε, heq⟩ := Metric.eventually_nhds_iff.mp hρ
  refine isLocalDiffeomorphAt_annulusSeamMap T a Ψ L hL ρ
    (ε / (2 * (L / 4))) (by positivity) ?_ z
  intro t ht
  have hprod : L / 4 * |t| ≤ ε / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (L / 4))).mp ht
    nlinarith
  have hp : dist (L / 4 * (1 + t)) (L / 4) < ε := by
    rw [Real.dist_eq, show L / 4 * (1 + t) - L / 4 = L / 4 * t by ring,
      abs_mul, abs_of_pos (by positivity : 0 < L / 4)]
    linarith
  have hm : dist (L / 4 * (1 - t)) (L / 4) < ε := by
    rw [Real.dist_eq, show L / 4 * (1 - t) - L / 4 = -(L / 4 * t) by ring,
      abs_neg, abs_mul, abs_of_pos (by positivity : 0 < L / 4)]
    linarith
  rw [heq hp, heq hm]
  constructor <;> ring

theorem exists_annulus_seam_localDiffeomorph (a : T.Index)
    (Ψ : (S2 × unitInterval) ≃ₘ⟮CI, CI⟯ (S2 × unitInterval)) (L : ℝ) (hL : 0 < L) :
    ∃ ρ : ℝ ≃ₘ[ℝ] ℝ,
      ρ (L / 4) = 0 ∧ ρ L = 1 ∧ (∀ r, 0 < deriv ρ r) ∧
      ρ '' Icc (L / 4) L = Icc 0 1 ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ r, L - ε ≤ r → ρ r = r - L + 1) ∧
      ∀ z : S2, IsLocalDiffeomorphAt PI (𝓡 3) ∞
        (fun p : S2 × ℝ => T.reparametrizedTube a Ψ
          (-p.1, if 0 ≤ p.2 then -ρ (L / 4 * (1 + p.2)) else ρ (L / 4 * (1 - p.2))))
        (z, 0) := by
  obtain ⟨ρ, hzero, hone, hpos, himage, δ, ε, hδ, hε, hseam, houter⟩ :=
    exists_radius_diffeomorph L hL
  exact ⟨ρ, hzero, hone, hpos, himage, ⟨ε, hε, houter⟩,
    isLocalDiffeomorphAt_annulusSeamMap T a Ψ L hL ρ δ hδ hseam⟩

end DifferentialGeometry.Topology.SphericalTubeSystem
