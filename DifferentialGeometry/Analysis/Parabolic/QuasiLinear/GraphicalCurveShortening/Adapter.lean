module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.GraphicalCurveShortening.Coefficients
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.TimeInterval
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.ScalarContinuous
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.ContinuousMultiplier
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Hom.ContinuousEval
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.UniformSpace.Uniformizable
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

section

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

theorem continuous_quasilinearSecondOrderMap
    {X T H0 H1 H2 : Type*}
    [TopologicalSpace X] [TopologicalSpace T]
    [NormedAddCommGroup H0]
    [NormedAddCommGroup H1]
    [NormedAddCommGroup H2]
    (c : H1 → C(T, ℝ)) (hc : Continuous c)
    (R : ℝ → H2 → H1 → H0)
    (hR : Continuous fun p : ℝ × H2 × H1 => R p.1 p.2.1 p.2.2)
    (mul : C(T, ℝ) → H0 → H0)
    (hmul : Continuous fun p : C(T, ℝ) × H0 => mul p.1 p.2)
    (D : X → H1) (hD : Continuous D)
    (Q : X → H0) (hQ : Continuous Q)
    (t : X → ℝ) (ht : Continuous t)
    (u : X → H2) (hu : Continuous u) :
    Continuous fun x => mul (c (D x)) (Q x) + R (t x) (u x) (D x) := by
  have hterm : Continuous fun x => mul (c (D x)) (Q x) :=
    hmul.comp ((hc.comp hD).prodMk hQ)
  have hreact : Continuous fun x => R (t x) (u x) (D x) :=
    hR.comp (ht.prodMk (hu.prodMk hD))
  exact hterm.add hreact

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end
end

noncomputable section
open Set
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral

abbrev GraphCircleHs (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (ι : Type*) (σ : ℝ) := PiLp 2 (fun _ : ι => TensorHs g 0 0 σ)

def vectorCoordinateMultiplication
    {ι A X : Type*} [Fintype ι] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : A →L[ℝ] X →L[ℝ] X) :
    A →L[ℝ] PiLp 2 (fun _ : ι => X) →L[ℝ] PiLp 2 (fun _ : ι => X) :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousLinearMap.piLpMap 2 (fun _ : ι => m x)
      map_add' := by
        intro x y
        ext v i
        simp only [ContinuousLinearMap.piLpMap_apply, map_add, add_apply, PiLp.add_apply]
      map_smul' := by
        intro c x
        ext v i
        simp only [ContinuousLinearMap.piLpMap_apply, map_smul, smul_apply, PiLp.smul_apply,
          RingHom.id_apply] }
    ‖m‖ (fun x => (ContinuousLinearMap.norm_piLpMap_le
      (fun _ : ι => m x) (norm_nonneg (m x)) (fun _ => le_rfl)).trans (m.le_opNorm x))

def vectorHsCongr
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {σ τ : ℝ} (h : σ = τ) : GraphCircleHs g ι σ →L[ℝ] GraphCircleHs g ι τ :=
by
  let _ : Fintype ι := inferInstance
  exact ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsCongrL g 0 0 h)

noncomputable def graphDiffusionCoefficientContinuous
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (v : GraphCircleHs g (Fin n) 1) : C(AddCircle (1 : ℝ), ℝ) :=
  ⟨fun x => graphDiffusionCoefficient
      (WithLp.toLp 2 (fun i : Fin n =>
        DifferentialGeometry.Analysis.Spectral.scalarH1ToContinuous g (v i) x)) - 1, by
    have hvlp : Continuous (fun x : AddCircle (1 : ℝ) =>
        WithLp.toLp 2 (fun i : Fin n => DifferentialGeometry.Analysis.Spectral.scalarH1ToContinuous g (v i) x)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
        (continuous_pi (fun i =>
          (DifferentialGeometry.Analysis.Spectral.scalarH1ToContinuous g (v i)).continuous))
    exact (contDiff_graphDiffusionCoefficient (E := EuclideanSpace ℝ (Fin n))).continuous.comp hvlp |>.sub
      continuous_const⟩

def graphCurveShorteningN
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (reaction : ℝ → GraphCircleHs g (Fin n) 2 → GraphCircleHs g (Fin n) 1 → GraphCircleHs g (Fin n) 0)
    {R : ℝ} (t : ℝ)
    (u : {u : GraphCircleHs g (Fin n) 2 |
      ‖(ContinuousLinearMap.piLpMap 2 (fun _ : Fin n =>
        tensorHsInclusion (r := 0) (s := 0) (show (1 : ℝ) ≤ 2 by norm_num))) u‖ ≤ R}) :
    GraphCircleHs g (Fin n) 0 :=
  let u12 := vectorHsCongr g (ι := Fin n) (by norm_num : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1) u.1
  let d1raw := AddCircle.parameterDerivativeHsPi g 1 u12
  let d1 := vectorHsCongr g (ι := Fin n) (by norm_num : ((1 : ℕ) : ℝ) = 1) d1raw
  let u02 := vectorHsCongr g (ι := Fin n) (by norm_num : (2 : ℝ) = ((0 : ℕ) : ℝ) + 2) u.1
  let qraw := AddCircle.parameterSecondDerivativeHsPi g 0 u02
  let q := vectorHsCongr g (ι := Fin n) (by norm_num : ((0 : ℕ) : ℝ) = 0) qraw
  vectorCoordinateMultiplication (ι := Fin n)
      (DifferentialGeometry.Analysis.Spectral.scalarH0ContinuousMul g)
      (graphDiffusionCoefficientContinuous g d1) q + reaction t u.1 d1

theorem graphCurveShorteningN_zero_eq
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (reaction : ℝ → GraphCircleHs g (Fin n) 2 → GraphCircleHs g (Fin n) 1 → GraphCircleHs g (Fin n) 0)
    {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    graphCurveShorteningN g reaction (R := R) t
      ⟨0, by simpa using hR⟩ = reaction t 0 0 := by
  simp only [graphCurveShorteningN, ContinuousLinearMap.map_zero, zero_add]

theorem graphCurveShorteningN_zero_norm_le
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (reaction : ℝ → GraphCircleHs g (Fin n) 2 → GraphCircleHs g (Fin n) 1 → GraphCircleHs g (Fin n) 0)
    {R D : ℝ} (hR : 0 ≤ R) (t : ℝ)
    (hzero : ‖reaction t 0 0‖ ≤ D) :
    ‖graphCurveShorteningN g reaction (R := R) t
      ⟨0, by simpa using hR⟩‖ ≤ D := by
  rw [graphCurveShorteningN_zero_eq g reaction hR t]
  exact hzero

theorem graphCurveShorteningN_zero
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (reaction : ℝ → GraphCircleHs g (Fin n) 2 → GraphCircleHs g (Fin n) 1 → GraphCircleHs g (Fin n) 0)
    {R : ℝ} (hR : 0 ≤ R) (t : ℝ) (hreaction : reaction t 0 = 0) :
    ‖graphCurveShorteningN g reaction (R := R) t
      ⟨0, by simpa using hR⟩‖ ≤ 0 := by
  rw [graphCurveShorteningN_zero_eq g reaction hR t, hreaction]
  exact norm_zero.le

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral

abbrev GraphState
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (R : ℝ) :=
  {u : GraphCircleHs g (Fin n) 2 |
    ‖(ContinuousLinearMap.piLpMap 2 (fun _ : Fin n =>
      tensorHsInclusion (r := 0) (s := 0) (show (1 : ℝ) ≤ 2 by norm_num))) u‖ ≤ R}

theorem graphDiffusionCoefficientContinuous_continuous
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    Continuous (graphDiffusionCoefficientContinuous g :
      GraphCircleHs g (Fin n) 1 → C(AddCircle (1 : ℝ), ℝ)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hpi : Continuous (fun p : GraphCircleHs g (Fin n) 1 × AddCircle (1 : ℝ) =>
      fun i : Fin n => DifferentialGeometry.Analysis.Spectral.scalarH1ToContinuous g
        (p.1 i) p.2) := by
    apply continuous_pi
    intro i
    exact continuous_eval.comp
      (((DifferentialGeometry.Analysis.Spectral.scalarH1ToContinuous g).continuous.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin n => TensorHs g 0 0 1) i).comp continuous_fst)).prodMk
          continuous_snd)
  have hto : Continuous (fun p : GraphCircleHs g (Fin n) 1 × AddCircle (1 : ℝ) =>
      WithLp.toLp 2 (fun i : Fin n => DifferentialGeometry.Analysis.Spectral.scalarH1ToContinuous g
        (p.1 i) p.2)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp hpi
  exact (contDiff_graphDiffusionCoefficient (E := EuclideanSpace ℝ (Fin n))).continuous.comp hto |>.sub
    continuous_const

theorem graphCurveShorteningN_continuous
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (reaction : ℝ → GraphCircleHs g (Fin n) 2 → GraphCircleHs g (Fin n) 1 → GraphCircleHs g (Fin n) 0)
    {R τ : ℝ}
    (hreaction : Continuous (fun p : ℝ × GraphCircleHs g (Fin n) 2 × GraphCircleHs g (Fin n) 1 =>
      reaction p.1 p.2.1 p.2.2)) :
    Continuous (fun p : Icc (0 : ℝ) τ × GraphState (n := n) g R =>
      graphCurveShorteningN g reaction p.1 p.2) := by
  let P := Icc (0 : ℝ) τ × GraphState (n := n) g R
  let d1 : P → GraphCircleHs g (Fin n) 1 := fun p =>
    vectorHsCongr g (ι := Fin n) (by norm_num : ((1 : ℕ) : ℝ) = 1)
      (AddCircle.parameterDerivativeHsPi g 1
        (vectorHsCongr g (ι := Fin n)
          (by norm_num : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1) p.2.1))
  let q : P → GraphCircleHs g (Fin n) 0 := fun p =>
    vectorHsCongr g (ι := Fin n) (by norm_num : ((0 : ℕ) : ℝ) = 0)
      (AddCircle.parameterSecondDerivativeHsPi g 0
        (vectorHsCongr g (ι := Fin n)
          (by norm_num : (2 : ℝ) = ((0 : ℕ) : ℝ) + 2) p.2.1))
  have hd1 : Continuous d1 := by
    exact (vectorHsCongr g (ι := Fin n)
      (by norm_num : ((1 : ℕ) : ℝ) = 1)).continuous.comp
      ((AddCircle.parameterDerivativeHsPi g 1).continuous.comp
        ((vectorHsCongr g (ι := Fin n)
          (by norm_num : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))
  have hq : Continuous q := by
    exact (vectorHsCongr g (ι := Fin n)
      (by norm_num : ((0 : ℕ) : ℝ) = 0)).continuous.comp
      ((AddCircle.parameterSecondDerivativeHsPi g 0).continuous.comp
        ((vectorHsCongr g (ι := Fin n)
          (by norm_num : (2 : ℝ) = ((0 : ℕ) : ℝ) + 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))
  let mul : C(AddCircle (1 : ℝ), ℝ) →
      GraphCircleHs g (Fin n) 0 → GraphCircleHs g (Fin n) 0 :=
    fun coef q => WithLp.toLp 2 (fun i : Fin n =>
      DifferentialGeometry.Analysis.Spectral.scalarH0ContinuousMul g coef (q i))
  have hmul : Continuous fun p : C(AddCircle (1 : ℝ), ℝ) ×
      GraphCircleHs g (Fin n) 0 => mul p.1 p.2 := by
    dsimp only [mul]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n => TensorHs g 0 0 0)).comp
      (by
        apply continuous_pi
        intro i
        exact (((DifferentialGeometry.Analysis.Spectral.scalarH0ContinuousMul g).continuous.comp
            continuous_fst).clm_apply
          ((PiLp.continuous_apply 2 (fun _ : Fin n => TensorHs g 0 0 0) i).comp
            continuous_snd)))
  have hmul_apply : ∀ (coef : C(AddCircle (1 : ℝ), ℝ))
      (q : GraphCircleHs g (Fin n) 0),
      vectorCoordinateMultiplication (ι := Fin n)
        (DifferentialGeometry.Analysis.Spectral.scalarH0ContinuousMul g) coef q =
      mul coef q := by
    intro coef q
    rfl
  have hcont := continuous_quasilinearSecondOrderMap
    (X := P) (T := AddCircle (1 : ℝ))
    (H0 := GraphCircleHs g (Fin n) 0)
    (H1 := GraphCircleHs g (Fin n) 1)
    (H2 := GraphCircleHs g (Fin n) 2)
    (c := graphDiffusionCoefficientContinuous g)
    (graphDiffusionCoefficientContinuous_continuous g)
    (R := reaction) hreaction (mul := mul) hmul
    (D := d1) hd1 (Q := q) hq (t := fun p : P => (p.1 : ℝ))
      (continuous_subtype_val.comp continuous_fst)
    (u := fun p : P => p.2.1) (continuous_subtype_val.comp continuous_snd)
  change Continuous (fun p : P =>
    mul (graphDiffusionCoefficientContinuous g (d1 p)) (q p) + reaction p.1 p.2.1 (d1 p))
  exact hcont

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral

theorem graphCurveShorteningN_timeNemyMeas
    {n : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (reaction : ℝ → GraphCircleHs g (Fin n) 2 → GraphCircleHs g (Fin n) 1 → GraphCircleHs g (Fin n) 0)
    {R τ : ℝ} (hR : 0 ≤ R)
    (hreaction : Continuous (fun p : ℝ × GraphCircleHs g (Fin n) 2 × GraphCircleHs g (Fin n) 1 =>
      reaction p.1 p.2.1 p.2.2)) :
    TimeNemyMeas
      (show (0 : GraphCircleHs g (Fin n) 2) ∈ GraphState (n := n) g R by
        simpa [GraphState] using hR)
      (fun t u => graphCurveShorteningN g reaction t u) τ := by
  apply timeNemy_of_contOn_Icc
  exact graphCurveShorteningN_continuous g reaction hreaction

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end
