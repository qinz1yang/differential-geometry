module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.Measurability
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.LaplacianDifferenceCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Potential.Basic
public import DifferentialGeometry.Analysis.ODE.Existence.ForwardVariationalFromZero
public import DifferentialGeometry.Analysis.ODE.Existence.GlobalLipschitzAffine
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.RicciFlow.Entropy

open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Classical in
def scalarGalerkinVec
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real) (σ : Real) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 σ where
  coeff i := if i ∈ F then c i else 0
  weighted_summable := by
    refine summable_of_ne_finset_zero (s := F) ?_
    intro i hi
    rw [ite_eq_right hi]
    ring

open Classical in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem scalarGalerkinVec_coeff
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real) (σ : Real)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) :
    (scalarGalerkinVec (I := I) (M := M) q F c σ).coeff i =
      (if i ∈ F then c i else 0) :=
  rfl

open Classical in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalarGalerkinVec_support
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real) (σ : Real) :
    Function.support
        (scalarGalerkinVec (I := I) (M := M) q F c σ).coeff ⊆
      (F : Set (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0)) := by
  intro i hi
  by_contra hiF
  have hiF' : i ∉ F := by
    simpa only [Finset.mem_coe] using hiF
  have hzero : (scalarGalerkinVec (I := I) (M := M) q F c σ).coeff i = 0 := by
    rw [scalarGalerkinVec_coeff, ite_eq_right hiF']
  exact hi hzero

open Classical in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalarGalerkinVec_finite
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real) (σ : Real) :
    (Function.support
      (scalarGalerkinVec (I := I) (M := M) q F c σ).coeff).Finite :=
  F.finite_toSet.subset (scalarGalerkinVec_support (I := I) (M := M) q F c σ)

open Classical in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalarGalerkinVec_inc
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real)
    {τ σ : Real} (hτσ : τ ≤ σ) :
    Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0) hτσ
        (scalarGalerkinVec (I := I) (M := M) q F c σ) =
      scalarGalerkinVec (I := I) (M := M) q F c τ := by
  apply Tensor.SobolevScale.TensorHs.ext
  funext i
  simp only [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, scalarGalerkinVec_coeff]

omit [BoundarylessManifold I M] in
theorem scalarGalerkinRepr_eq
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real)
    (σ τ : Real) :
    DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
      (I := I) (M := M)
        (scalarGalerkinVec (I := I) (M := M) q F c σ)
        (scalarGalerkinVec_finite (I := I) (M := M) q F c σ) =
      DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
        (I := I) (M := M)
        (scalarGalerkinVec (I := I) (M := M) q F c τ)
        (scalarGalerkinVec_finite (I := I) (M := M) q F c τ) := by
  rfl

open Classical in
noncomputable def scalarGalerkinEmbedLinearMap
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0)) :
    EuclideanSpace Real {i // i ∈ F} →ₗ[Real]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2 where
  toFun w := scalarGalerkinVec (I := I) (M := M) q F
    (fun i => if h : i ∈ F then w.ofLp ⟨i, h⟩ else 0) 2
  map_add' w w' := by
    apply Tensor.SobolevScale.TensorHs.ext
    funext i
    simp only [Tensor.SobolevScale.TensorHs.add_coeff, scalarGalerkinVec_coeff]
    by_cases hi : i ∈ F
    · simp only [ite_eq_left hi, dite_eq_left hi, WithLp.ofLp_add, Pi.add_apply]
    · simp only [ite_eq_right hi, add_zero]
  map_smul' c w := by
    apply Tensor.SobolevScale.TensorHs.ext
    funext i
    simp only [Tensor.SobolevScale.TensorHs.smul_coeff, RingHom.id_apply, scalarGalerkinVec_coeff]
    by_cases hi : i ∈ F
    · simp only [ite_eq_left hi, dite_eq_left hi, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
    · simp only [ite_eq_right hi, mul_zero]

noncomputable def scalarGalerkinEmbed
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0)) :
    EuclideanSpace Real {i // i ∈ F} →L[Real]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2 :=
  (scalarGalerkinEmbedLinearMap (I := I) (M := M) q F).toContinuousLinearMap

open Classical in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem scalarGalerkinEmbed_apply
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (w : EuclideanSpace Real {i // i ∈ F}) :
    scalarGalerkinEmbed (I := I) (M := M) q F w =
      scalarGalerkinVec (I := I) (M := M) q F
        (fun i => if h : i ∈ F then w.ofLp ⟨i, h⟩ else 0) 2 :=
  rfl

open Classical in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalarGalerkinVec_cont
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (c : Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real)
    {A : Set Real}
    (hc : ∀ i ∈ F, ContinuousOn (fun t => c t i) A) :
    ContinuousOn
      (fun t => scalarGalerkinVec (I := I) (M := M) q F (c t) 2) A := by
  let e := EuclideanSpace.equiv {i // i ∈ F} Real
  let w : Real → EuclideanSpace Real {i // i ∈ F} :=
    fun t => e.symm (fun j => c t j.1)
  have hw : ContinuousOn w A :=
    e.symm.continuous.comp_continuousOn
      (continuousOn_pi.2 fun j => hc j.1 j.2)
  have hemb :=
    (scalarGalerkinEmbed (I := I) (M := M) q F).continuous.comp_continuousOn hw
  refine hemb.congr (fun t _ => ?_)
  change scalarGalerkinVec (I := I) (M := M) q F (c t) 2 =
    scalarGalerkinEmbed (I := I) (M := M) q F (w t)
  rw [scalarGalerkinEmbed_apply]
  apply Tensor.SobolevScale.TensorHs.ext
  funext i
  simp only [scalarGalerkinVec_coeff]
  by_cases hi : i ∈ F
  · simp only [ite_eq_left hi, dite_eq_left hi]
    have hwt : (w t).ofLp ⟨i, hi⟩ = c t i := by
      dsimp only [w]
      change e (e.symm (fun j => c t j.1)) ⟨i, hi⟩ = c t i
      rw [e.apply_symm_apply]
    exact hwt.symm
  · simp only [ite_eq_right hi, dite_eq_right hi]

noncomputable def scalarGalerkinRestrict
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0)) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0 →L[Real]
      EuclideanSpace Real {i // i ∈ F} :=
  (EuclideanSpace.equiv {i // i ∈ F} Real).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j : {i // i ∈ F} =>
      DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.tensorHsCoeffL
        (I := I) (M := M) (a := (0 : Real)) j.1))

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem scalarGalerkinRest_apply
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0) (j : {i // i ∈ F}) :
    scalarGalerkinRestrict (I := I) (M := M) q F v j = v.coeff j.1 :=
  rfl

noncomputable def scalarGalerkinDiagLinearMap
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0)) :
    EuclideanSpace Real {i // i ∈ F} →ₗ[Real]
      EuclideanSpace Real {i // i ∈ F} where
  toFun w := WithLp.toLp 2
    (fun j => -(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) j.1) * w.ofLp j)
  map_add' w w' := by
    apply WithLp.ofLp_injective 2
    funext j
    simp only [WithLp.ofLp_add, Pi.add_apply]
    ring
  map_smul' c w := by
    apply WithLp.ofLp_injective 2
    funext j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

noncomputable def scalarGalerkinDiag
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0)) :
    EuclideanSpace Real {i // i ∈ F} →L[Real]
      EuclideanSpace Real {i // i ∈ F} :=
  (scalarGalerkinDiagLinearMap (I := I) (M := M) q F).toContinuousLinearMap

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem scalarGalerkinDiag_apply
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (w : EuclideanSpace Real {i // i ∈ F}) (j : {i // i ∈ F}) :
    scalarGalerkinDiag (I := I) (M := M) q F w j =
      -(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) j.1) * w j :=
  rfl

noncomputable def scalarGalerkinPert
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) (t : Real) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real)) 0 0 2 →L[Real]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real)) 0 0 0 :=
  lapDiff (I := I) (M := M) S.metric T t +
    (conjugateHeatPotentialOperator (I := I) (M := M) S T t).comp
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := S.metric (T : Real)) (r := 0) (s := 0)
        (show (1 : Real) ≤ 2 by norm_num))

theorem galerkinPert_fin_of
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) (s : Real)
    (hs : ∀ v : ScalarH2Core (I := I) (M := M)
        (S.metric (T : Real)),
      Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
          (tensorResolventL2_isCompactOperator
            (I := I) (M := M) (S.metric (T : Real)) 0 0)
          (lapDiff (I := I) (M := M) S.metric T s v.1) =
        lapDiffCore (I := I) (M := M) (S.metric (T : Real))
          (S.metric ((T : Real) - s)) v) :
    let q := S.metric (T : Real)
    ∀ (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
      (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real)
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0),
      let v := scalarGalerkinVec (I := I) (M := M) q F c 0
      let hv := scalarGalerkinVec_finite (I := I) (M := M) q F c 0
      let U :=
        DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
          (I := I) (M := M) v hv
      (scalarGalerkinPert (I := I) (M := M) S T s
          (scalarGalerkinVec (I := I) (M := M) q F c 2)).coeff i =
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator
            (I := I) (M := M) q 0 0)
          (SmoothCcTensor.toL2
            (scalarLapDiffCc (I := I) q
                (S.metric ((T : Real) - s)) U +
              DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.scalarSmul
                (I := I) (M := M) q 0 0
                (conjCoeff (I := I) (M := M) S
                  ((T : Real) - s)) U)) i := by
  dsimp
  intro F c i
  let q : SmoothRiemannianMetric I M := S.metric (T : Real)
  let hc := tensorResolventL2_isCompactOperator
    (I := I) (M := M) q 0 0
  let v2 := scalarGalerkinVec (I := I) (M := M) q F c 2
  let hv2 := scalarGalerkinVec_finite (I := I) (M := M) q F c 2
  let v1 := scalarGalerkinVec (I := I) (M := M) q F c 1
  let hv1 := scalarGalerkinVec_finite (I := I) (M := M) q F c 1
  let v0 := scalarGalerkinVec (I := I) (M := M) q F c 0
  let hv0 := scalarGalerkinVec_finite (I := I) (M := M) q F c 0
  let U :=
    DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
      (I := I) (M := M) v0 hv0
  have hA2 :
      (lapDiff (I := I) (M := M) S.metric T s v2).coeff i =
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) hc
          (SmoothCcTensor.toL2
            (scalarLapDiffCc (I := I) q
              (S.metric ((T : Real) - s)) U)) i := by
    rw [← Tensor.SobolevScale.tensorHsZeroEquivL2_tensorL2Coeff (I := I) (M := M) hc]
    rw [hs ⟨v2, hv2⟩, lapDiffCore_eq_cc]
    rw [scalarGalerkinRepr_eq (I := I) (M := M) q F c 2 0]
  have hinc :
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0)
          (show (1 : Real) ≤ 2 by norm_num) v2 = v1 := by
    exact scalarGalerkinVec_inc (I := I) (M := M) q F c
      (show (1 : Real) ≤ 2 by norm_num)
  have hA1 :
      ((conjugateHeatPotentialOperator (I := I) (M := M) S T s).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0)
            (show (1 : Real) ≤ 2 by norm_num)) v2).coeff i =
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) hc
          (SmoothCcTensor.toL2
            (DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.scalarSmul
              (I := I) (M := M) q 0 0
              (conjCoeff (I := I) (M := M) S ((T : Real) - s)) U)) i := by
    rw [ContinuousLinearMap.comp_apply, hinc, conjugateHeatPotentialOperator, scalarPotH0_apply]
    rw [Tensor.SobolevScale.tensorHsZeroEquivL2_symm_coeff]
    rw [scalarPotOp_apply_scalarH1Core (I := I) (M := M) q
      (conjCoeff (I := I) (M := M) S ((T : Real) - s)) ⟨v1, hv1⟩]
    rw [scalarPotCore_apply]
    rw [scalarGalerkinRepr_eq (I := I) (M := M) q F c 1 0]
  change
    (lapDiff (I := I) (M := M) S.metric T s v2).coeff i +
      ((conjugateHeatPotentialOperator (I := I) (M := M) S T s).comp
        (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0)
          (show (1 : Real) ≤ 2 by norm_num)) v2).coeff i = _
  rw [hA2, hA1, map_add, Tensor.SobolevScale.tensorL2Coeff_add]

theorem scalarGalerkinPert_fin
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : D.RegularTime) :
    let q := S.metric (T : Real)
    ∀ᶠ s in 𝓝 (0 : Real),
      ∀ (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
        (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real)
        (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0),
        let v := scalarGalerkinVec (I := I) (M := M) q F c 0
        let hv := scalarGalerkinVec_finite (I := I) (M := M) q F c 0
        let U :=
          DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
            (I := I) (M := M) v hv
        (scalarGalerkinPert (I := I) (M := M) S T s
            (scalarGalerkinVec (I := I) (M := M) q F c 2)).coeff i =
          Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) q 0 0)
            (SmoothCcTensor.toL2
              (scalarLapDiffCc (I := I) q
                  (S.metric ((T : Real) - s)) U +
                DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.scalarSmul
                  (I := I) (M := M) q 0 0
                  (conjCoeff (I := I) (M := M) S
                    ((T : Real) - s)) U)) i := by
  filter_upwards [eventually_lapDiff_apply_scalarH2Core (I := I) (M := M)
    S.metric hS.smoothMetric T] with s hs
  exact galerkinPert_fin_of (I := I) (M := M) S T s hs

noncomputable def scalarGalerkinField
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0)) (t : Real) :
    EuclideanSpace Real {i // i ∈ F} →L[Real]
      EuclideanSpace Real {i // i ∈ F} :=
  scalarGalerkinDiag (I := I) (M := M) (S.metric (T : Real)) F +
    (scalarGalerkinRestrict (I := I) (M := M)
      (S.metric (T : Real)) F).comp
      ((scalarGalerkinPert (I := I) (M := M) S T t).comp
        (scalarGalerkinEmbed (I := I) (M := M)
          (S.metric (T : Real)) F))

omit [BoundarylessManifold I M] in
@[simp] theorem scalarGalerkinField_app
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0))
    (t : Real) (w : EuclideanSpace Real {i // i ∈ F})
    (j : {i // i ∈ F}) :
    scalarGalerkinField (I := I) (M := M) S T F t w j =
      -(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) j.1) * w j +
        (scalarGalerkinPert (I := I) (M := M) S T t
          (scalarGalerkinEmbed (I := I) (M := M)
            (S.metric (T : Real)) F w)).coeff j.1 := by
  change scalarGalerkinDiag (I := I) (M := M)
      (S.metric (T : Real)) F w j +
    scalarGalerkinRestrict (I := I) (M := M)
      (S.metric (T : Real)) F
        (scalarGalerkinPert (I := I) (M := M) S T t
          (scalarGalerkinEmbed (I := I) (M := M)
            (S.metric (T : Real)) F w)) j = _
  rw [scalarGalerkinDiag_apply, scalarGalerkinRest_apply]

noncomputable def scalarGalerkinRhs
    (q : SmoothRiemannianMetric I M)
    (A : Real → Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2 →L[Real]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (V : Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real)
    (t : Real) (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) : Real :=
  -(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * V t i +
    (A t (scalarGalerkinVec (I := I) (M := M) q F (V t) 2)).coeff i

open Classical in
noncomputable def scalarGalerkinCoefficients
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (γ : Real → EuclideanSpace Real {i // i ∈ F}) :
    Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real :=
  fun t i => if h : i ∈ F then (γ t).ofLp ⟨i, h⟩ else 0

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem scalarGalerkinCoefficients_of_mem
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (γ : Real → EuclideanSpace Real {i // i ∈ F})
    (t : Real) (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) (hi : i ∈ F) :
    scalarGalerkinCoefficients (I := I) (M := M) q F γ t i = (γ t).ofLp ⟨i, hi⟩ := by
  classical
  simp only [scalarGalerkinCoefficients, dite_eq_left hi]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem scalarGalerkinCoefficients_of_not_mem
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (γ : Real → EuclideanSpace Real {i // i ∈ F})
    (t : Real) (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) (hi : i ∉ F) :
    scalarGalerkinCoefficients (I := I) (M := M) q F γ t i = 0 := by
  classical
  simp only [scalarGalerkinCoefficients, dite_eq_right hi]

open Classical in
structure IsConjGalerkinSolution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) (tau : Real)
    (u0 : Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (S.metric (T : Real)) 0 0 0)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0))
    (V : Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0 → Real) : Prop where
  cont : ∀ i ∈ F, ContinuousOn (fun t => V t i) (Set.Icc (0 : Real) tau)
  deriv : ∀ t ∈ Set.Ico (0 : Real) tau, ∀ i ∈ F,
    HasDerivWithinAt (fun r => V r i) (scalarGalerkinRhs (I := I) (M := M)
      (S.metric (T : Real))
      (scalarGalerkinPert (I := I) (M := M) S T) F V t i) (Set.Ici t) t
  initial : ∀ i ∈ F, V 0 i = u0.coeff i
  support : ∀ t i, i ∉ F → V t i = 0

structure ConjGalerkinTime where
  tau : Real

structure IsConjGalerkinTime
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) (G : ConjGalerkinTime) : Prop where
  pos : 0 < G.tau
  le_one : G.tau ≤ 1
  exists_solution :
    ∀ (u0 : Tensor.SobolevScale.TensorHs (I := I) (M := M)
        (S.metric (T : Real)) 0 0 0)
      (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
        (S.metric (T : Real)) 0 0)),
      ∃ V : Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
          (S.metric (T : Real)) 0 0 → Real,
        IsConjGalerkinSolution (I := I) (M := M) S T G.tau u0 F V

noncomputable def scalarGalerkinFieldBound
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0)) (C : Real) : Real :=
  let q := S.metric (T : Real)
  let Inc := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0) (show (1 : Real) ≤ 2 by norm_num)
  ‖scalarGalerkinDiag (I := I) (M := M) q F‖ +
    ‖scalarGalerkinRestrict (I := I) (M := M) q F‖ *
      (1 + C * ‖Inc‖) *
        ‖scalarGalerkinEmbed (I := I) (M := M) q F‖

omit [BoundarylessManifold I M] in
theorem scalarGalerkinField_norm_le
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0)) (t : Real) (C : NNReal)
    (hLap : ‖lapDiff (I := I) (M := M) S.metric T t‖ ≤ 1)
    (hPot : ‖conjugateHeatPotentialOperator (I := I) (M := M) S T t‖ ≤ (C : Real))
    (w : EuclideanSpace Real {i // i ∈ F}) :
    ‖scalarGalerkinField (I := I) (M := M) S T F t w‖ ≤
      scalarGalerkinFieldBound (I := I) (M := M) S T F C * ‖w‖ := by
  let q : SmoothRiemannianMetric I M := S.metric (T : Real)
  let Inc :
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2 →L[Real]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 1 :=
    Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
      (g := q) (r := 0) (s := 0)
      (show (1 : Real) ≤ 2 by norm_num)
  let Emb :
      EuclideanSpace Real {i // i ∈ F} →L[Real]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2 :=
    scalarGalerkinEmbed (I := I) (M := M) q F
  let Rst :
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0 →L[Real]
        EuclideanSpace Real {i // i ∈ F} :=
    scalarGalerkinRestrict (I := I) (M := M) q F
  let Diag :
      EuclideanSpace Real {i // i ∈ F} →L[Real]
        EuclideanSpace Real {i // i ∈ F} :=
    scalarGalerkinDiag (I := I) (M := M) q F
  let Lap :
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2 →L[Real]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0 :=
    lapDiff (I := I) (M := M) S.metric T t
  let Pot :
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 1 →L[Real]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0 :=
    conjugateHeatPotentialOperator (I := I) (M := M) S T t
  let Pert :
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2 →L[Real]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0 :=
    scalarGalerkinPert (I := I) (M := M) S T t
  have hPert_apply
      (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2) :
      ‖Pert v‖ ≤ (1 + (C : Real) * ‖Inc‖) * ‖v‖ := by
    calc
      ‖Pert v‖ = ‖Lap v + Pot (Inc v)‖ := by
        simp only [Pert, scalarGalerkinPert, Lap, Pot, Inc, q,
          add_apply, ContinuousLinearMap.comp_apply]
      _ ≤ ‖Lap v‖ + ‖Pot (Inc v)‖ := norm_add_le _ _
      _ ≤ ‖Lap‖ * ‖v‖ + ‖Pot‖ * ‖Inc v‖ :=
        add_le_add (Lap.le_opNorm v) (Pot.le_opNorm (Inc v))
      _ ≤ ‖Lap‖ * ‖v‖ + ‖Pot‖ * (‖Inc‖ * ‖v‖) := by
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Inc.le_opNorm v) (norm_nonneg Pot))
      _ ≤ 1 * ‖v‖ + (C : Real) * (‖Inc‖ * ‖v‖) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hLap (norm_nonneg v))
          (mul_le_mul_of_nonneg_right hPot
            (mul_nonneg (norm_nonneg Inc) (norm_nonneg v)))
      _ = (1 + (C : Real) * ‖Inc‖) * ‖v‖ := by ring
  have hfac : 0 ≤ 1 + (C : Real) * ‖Inc‖ := by
    positivity
  calc
    ‖scalarGalerkinField (I := I) (M := M) S T F t w‖ =
        ‖Diag w + Rst (Pert (Emb w))‖ := by
      simp only [scalarGalerkinField, q, Diag, Rst, Pert, Emb,
        add_apply, ContinuousLinearMap.comp_apply]
    _ ≤ ‖Diag w‖ + ‖Rst (Pert (Emb w))‖ := norm_add_le _ _
    _ ≤ ‖Diag‖ * ‖w‖ + ‖Rst‖ * ‖Pert (Emb w)‖ :=
      add_le_add (Diag.le_opNorm w) (Rst.le_opNorm (Pert (Emb w)))
    _ ≤ ‖Diag‖ * ‖w‖ +
        ‖Rst‖ * ((1 + (C : Real) * ‖Inc‖) * ‖Emb w‖) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hPert_apply (Emb w)) (norm_nonneg Rst))
    _ ≤ ‖Diag‖ * ‖w‖ +
        ‖Rst‖ * ((1 + (C : Real) * ‖Inc‖) * (‖Emb‖ * ‖w‖)) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Emb.le_opNorm w) hfac)
          (norm_nonneg Rst))
    _ = scalarGalerkinFieldBound (I := I) (M := M) S T F C * ‖w‖ := by
      dsimp only [scalarGalerkinFieldBound, q, Inc, Emb, Rst, Diag]
      ring

omit [BoundarylessManifold I M] in
theorem scalarGalerkinCoefficients_isConjGalerkinSolution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) (tau : Real)
    (u0 : Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (S.metric (T : Real)) 0 0 0)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0))
    (γ : Real → EuclideanSpace Real {i // i ∈ F})
    (hγ0 : γ 0 = WithLp.toLp 2
      (fun j : {i // i ∈ F} => u0.coeff j.1))
    (hγcont : ContinuousOn γ (Set.Icc (0 : Real) tau))
    (hγderiv : ∀ t ∈ Set.Ico (0 : Real) tau,
      HasDerivWithinAt γ
        (scalarGalerkinField (I := I) (M := M) S T F t (γ t))
        (Set.Ici (0 : Real)) t) :
    IsConjGalerkinSolution (I := I) (M := M) S T tau u0 F
      (scalarGalerkinCoefficients (I := I) (M := M)
        (S.metric (T : Real)) F γ) := by
  let q : SmoothRiemannianMetric I M := S.metric (T : Real)
  let V : Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real :=
    scalarGalerkinCoefficients (I := I) (M := M) q F γ
  have hV_mem : ∀ t i (hi : i ∈ F), V t i = (γ t).ofLp ⟨i, hi⟩ :=
    fun t i hi => scalarGalerkinCoefficients_of_mem (I := I) (M := M) q F γ t i hi
  have hV_not_mem : ∀ t i (hi : i ∉ F), V t i = 0 :=
    fun t i hi => scalarGalerkinCoefficients_of_not_mem (I := I) (M := M) q F γ t i hi
  change IsConjGalerkinSolution (I := I) (M := M) S T tau u0 F V
  refine { cont := ?_, deriv := ?_, initial := ?_, support := ?_ }
  · intro i hi
    have hcoord : ContinuousOn (fun t => (γ t).ofLp ⟨i, hi⟩)
        (Set.Icc (0 : Real) tau) := by
      have hproj : Continuous (fun y : EuclideanSpace Real {i // i ∈ F} =>
          y.ofLp (⟨i, hi⟩ : {i // i ∈ F})) :=
        (EuclideanSpace.proj (𝕜 := Real)
          (⟨i, hi⟩ : {i // i ∈ F})).continuous
      exact hproj.comp_continuousOn hγcont
    refine hcoord.congr (fun t _ => ?_)
    exact hV_mem t i hi
  · intro t ht i hi
    have hderiv_proj :=
      ((EuclideanSpace.proj (𝕜 := Real)
        (⟨i, hi⟩ : {i // i ∈ F})).hasFDerivAt
          (x := γ t)).comp_hasDerivWithinAt t (hγderiv t ht)
    have hderiv_proj' :
        HasDerivWithinAt (fun s => (γ s).ofLp ⟨i, hi⟩)
          ((EuclideanSpace.proj (𝕜 := Real) ⟨i, hi⟩)
            (scalarGalerkinField (I := I) (M := M) S T F t (γ t)))
          (Set.Ici (0 : Real)) t :=
      hderiv_proj
    have hembed : scalarGalerkinEmbed (I := I) (M := M) q F (γ t) =
        scalarGalerkinVec (I := I) (M := M) q F (V t) 2 := by
      apply Tensor.SobolevScale.TensorHs.ext
      funext j
      rw [scalarGalerkinEmbed_apply, scalarGalerkinVec_coeff, scalarGalerkinVec_coeff]
      by_cases hj : j ∈ F
      · simp only [dite_eq_left hj, ite_eq_left hj, hV_mem t j hj]
      · simp only [dite_eq_right hj, ite_eq_right hj]
    have hRHS :
        (EuclideanSpace.proj (𝕜 := Real) ⟨i, hi⟩)
            (scalarGalerkinField (I := I) (M := M) S T F t (γ t)) =
          scalarGalerkinRhs (I := I) (M := M) q
            (scalarGalerkinPert (I := I) (M := M) S T) F V t i := by
      change scalarGalerkinField (I := I) (M := M) S T F t (γ t) ⟨i, hi⟩ = _
      change scalarGalerkinField (I := I) (M := M) S T F t (γ t) ⟨i, hi⟩ =
        -(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * V t i +
          (scalarGalerkinPert (I := I) (M := M) S T t
            (scalarGalerkinVec (I := I) (M := M) q F (V t) 2)).coeff i
      rw [scalarGalerkinField_app, hembed]
      rw [hV_mem t i hi]
    have hfinal : HasDerivWithinAt (fun s => (γ s).ofLp ⟨i, hi⟩)
        (scalarGalerkinRhs (I := I) (M := M) q
          (scalarGalerkinPert (I := I) (M := M) S T) F V t i)
        (Set.Ici (0 : Real)) t :=
      hRHS ▸ hderiv_proj'
    have hIci :
        HasDerivWithinAt (fun s => (γ s).ofLp ⟨i, hi⟩)
          (scalarGalerkinRhs (I := I) (M := M) q
            (scalarGalerkinPert (I := I) (M := M) S T) F V t i)
          (Set.Ici t) t :=
      DifferentialGeometry.Analysis.ODE.hasDerivWithinAt_Ici_of_Ici_zero
        hfinal ht.1
    have hcongr : (fun r => V r i) = (fun r => (γ r).ofLp ⟨i, hi⟩) := by
      funext r
      exact hV_mem r i hi
    rw [hcongr]
    exact hIci
  · intro i hi
    rw [hV_mem 0 i hi]
    rw [hγ0]
  · intro t i hi
    exact hV_not_mem t i hi

omit [BoundarylessManifold I M] in
theorem scalar_galerkin_perturbation_uniform_bound_on
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) {tau : Real}
    (hpert : ContinuousOn
      (fun t : Real ↦ scalarGalerkinPert (I := I) (M := M) S T t)
      (Set.Icc (0 : Real) tau)) :
    ∃ C : NNReal, ∀ t ∈ Set.Icc (0 : Real) tau,
      ‖scalarGalerkinPert (I := I) (M := M) S T t‖ ≤ (C : Real) := by
  let _ : SeminormedAddCommGroup
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real)) 0 0 2 →L[Real]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real)) 0 0 0) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  have hnorm : ContinuousOn
      (fun t : Real ↦ ‖scalarGalerkinPert (I := I) (M := M) S T t‖)
      (Set.Icc (0 : Real) tau) :=
    continuous_norm.comp_continuousOn hpert
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hnorm
  let C' : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨C', ?_⟩
  intro t ht
  change ‖scalarGalerkinPert (I := I) (M := M) S T t‖ ≤ max C 0
  exact (hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)

private theorem norm_add_comp_apply_le_of_opNorm_le
    {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace Real X]
    [NormedAddCommGroup Y] [NormedSpace Real Y]
    [NormedAddCommGroup Z] [NormedSpace Real Z]
    (A : X →L[Real] X) (Emb : X →L[Real] Y)
    (Rst : Z →L[Real] X) (Pert : Y →L[Real] Z)
    (C : NNReal) (hPert : ‖Pert‖ ≤ (C : Real)) (w : X) :
    ‖(A + Rst.comp (Pert.comp Emb)) w‖ ≤
      (‖A‖ + ‖Rst‖ * (C : Real) * ‖Emb‖) * ‖w‖ := by
  have hPert_apply (v : Y) : ‖Pert v‖ ≤ (C : Real) * ‖v‖ :=
    (Pert.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hPert (norm_nonneg v))
  calc
    ‖(A + Rst.comp (Pert.comp Emb)) w‖ = ‖A w + Rst (Pert (Emb w))‖ := rfl
    _ ≤ ‖A w‖ + ‖Rst (Pert (Emb w))‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖w‖ + ‖Rst‖ * ‖Pert (Emb w)‖ :=
      add_le_add (A.le_opNorm w) (Rst.le_opNorm (Pert (Emb w)))
    _ ≤ ‖A‖ * ‖w‖ + ‖Rst‖ * ((C : Real) * ‖Emb w‖) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hPert_apply (Emb w)) (norm_nonneg Rst))
    _ ≤ ‖A‖ * ‖w‖ + ‖Rst‖ * ((C : Real) * (‖Emb‖ * ‖w‖)) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Emb.le_opNorm w) C.property)
          (norm_nonneg Rst))
    _ = (‖A‖ + ‖Rst‖ * (C : Real) * ‖Emb‖) * ‖w‖ := by
      simp only [add_mul, mul_assoc]

omit [BoundarylessManifold I M] in
theorem exists_galerkin_solution_on
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) {tau : Real} (htau : 0 < tau) (htau_one : tau ≤ 1)
    (hpert : ContinuousOn
      (fun t : Real ↦ scalarGalerkinPert (I := I) (M := M) S T t)
      (Set.Icc (0 : Real) tau)) :
    IsConjGalerkinTime (I := I) (M := M) S T ⟨tau⟩ := by
  classical
  obtain ⟨Cp, hCp⟩ := scalar_galerkin_perturbation_uniform_bound_on (I := I) (M := M) S T hpert
  refine { pos := htau, le_one := htau_one, exists_solution := ?_ }
  intro u0 F
  let q : SmoothRiemannianMetric I M := S.metric (T : Real)
  let Emb :
      EuclideanSpace Real {i // i ∈ F} →L[Real]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2 :=
    scalarGalerkinEmbed (I := I) (M := M) q F
  let Rst :
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0 →L[Real]
        EuclideanSpace Real {i // i ∈ F} :=
    scalarGalerkinRestrict (I := I) (M := M) q F
  let Diag :
      EuclideanSpace Real {i // i ∈ F} →L[Real]
        EuclideanSpace Real {i // i ∈ F} :=
    scalarGalerkinDiag (I := I) (M := M) q F
  let Field : Real → EuclideanSpace Real {i // i ∈ F} →L[Real]
      EuclideanSpace Real {i // i ∈ F} :=
    scalarGalerkinField (I := I) (M := M) S T F
  let B : Real :=
    ‖Diag‖ + ‖Rst‖ * (Cp : Real) * ‖Emb‖
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact add_nonneg (norm_nonneg Diag)
      (mul_nonneg (mul_nonneg (norm_nonneg Rst) Cp.property) (norm_nonneg Emb))
  let K : NNReal := ⟨B, hB⟩
  have hfield_apply
      (t : Real) (ht : t ∈ Set.Icc (0 : Real) tau)
      (w : EuclideanSpace Real {i // i ∈ F}) :
      ‖Field t w‖ ≤
        B * ‖w‖ := by
    exact norm_add_comp_apply_le_of_opNorm_le Diag Emb Rst
      (scalarGalerkinPert (I := I) (M := M) S T t) Cp (hCp t ht) w
  have hlip_t : ∀ t ∈ Set.Icc (0 : Real) tau,
      LipschitzWith K (Field t) := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul (fun w w' => ?_)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    change ‖Field t (w - w')‖ ≤
      B * ‖w - w'‖
    exact hfield_apply t ht (w - w')
  have hcont_t : ∀ w : EuclideanSpace Real {i // i ∈ F},
      ContinuousOn (fun t => Field t w)
        (Set.Icc (0 : Real) tau) := by
    intro w
    have hPert := hpert.clm_apply
      (continuousOn_const : ContinuousOn
        (fun _ : Real => Emb w) (Set.Icc (0 : Real) tau))
    have hRst : ContinuousOn
        (fun t => Rst (scalarGalerkinPert (I := I) (M := M) S T t (Emb w)))
        (Set.Icc (0 : Real) tau) :=
      Rst.continuous.comp_continuousOn hPert
    change ContinuousOn
      ((fun _ : Real => Diag w) +
        fun t => Rst (scalarGalerkinPert (I := I) (M := M) S T t (Emb w)))
      (Set.Icc (0 : Real) tau)
    exact continuousOn_const.add hRst
  have haff_t : ∀ t ∈ Set.Icc (0 : Real) tau,
      ∀ w : EuclideanSpace Real {i // i ∈ F},
        ‖Field t w‖ ≤
          0 + (K : Real) * ‖w‖ := by
    intro t ht w
    change ‖Field t w‖ ≤ 0 + B * ‖w‖
    simpa only [zero_add] using hfield_apply t ht w
  let w0 : EuclideanSpace Real {i // i ∈ F} :=
    WithLp.toLp 2 (fun j : {i // i ∈ F} => u0.coeff j.1)
  obtain ⟨γ, hγ0, hγcont, hγderiv⟩ :=
    forward_solution_of_lipschitzWith_affine_bound
      (E := EuclideanSpace Real {i // i ∈ F})
      (f := fun t => Field t)
      htau (show (0 : Real) ≤ 0 by rfl) hlip_t hcont_t haff_t w0
  refine ⟨scalarGalerkinCoefficients (I := I) (M := M) q F γ, ?_⟩
  exact scalarGalerkinCoefficients_isConjGalerkinSolution (I := I) (M := M)
    S T tau u0 F γ (by simpa only [w0] using hγ0) hγcont hγderiv

omit [BoundarylessManifold I M] in
theorem galerkin_time_mono
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {T : D.RegularTime} {G : ConjGalerkinTime}
    (hG : IsConjGalerkinTime (I := I) (M := M) S T G)
    {tau : Real} (htau : 0 < tau) (hle : tau ≤ G.tau) :
    IsConjGalerkinTime (I := I) (M := M) S T ⟨tau⟩ := by
  refine { pos := htau, le_one := hle.trans hG.le_one, exists_solution := ?_ }
  intro u0 F
  obtain ⟨V, hV⟩ := hG.exists_solution u0 F
  refine ⟨V, ?_⟩
  refine
    { cont := ?_
      deriv := ?_
      initial := hV.initial
      support := hV.support }
  · intro i hi
    exact (hV.cont i hi).mono (fun _ ht => ⟨ht.1, ht.2.trans hle⟩)
  · intro t ht i hi
    exact hV.deriv t ⟨ht.1, ht.2.trans_le hle⟩ i hi

theorem exists_scalar_galerkin_solution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : D.RegularTime) :
    ∃ G : ConjGalerkinTime, IsConjGalerkinTime (I := I) (M := M) S T G := by
  classical
  obtain ⟨tau2, htau2, htau2one, hcont2, _hmeas2, _hbound2, _hboundAE2⟩ :=
    lapDiff_short_time_continuous_bound (I := I) (M := M) S.metric hS.smoothMetric T
      (epsilon := (1 : Real)) zero_lt_one
  obtain ⟨tau1, htau1, _htau1one, _C1, hcont1, _hmeas1, _hbound1,
      _hboundAE1⟩ :=
    exists_conjugateHeatPotentialOperator_bound_on_small_interval (I := I) (M := M) S hS T
  let tau : Real := min tau2 tau1
  have htau : 0 < tau := lt_min htau2 htau1
  have htau_one : tau ≤ 1 := (min_le_left tau2 tau1).trans htau2one
  have hIcc2 : Set.Icc (0 : Real) tau ⊆ Set.Icc (0 : Real) tau2 :=
    fun _ ht => ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hIcc1 : Set.Icc (0 : Real) tau ⊆ Set.Icc (0 : Real) tau1 :=
    fun _ ht => ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  let q : SmoothRiemannianMetric I M := S.metric (T : Real)
  let Inc : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2 →L[Real]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 1 :=
    Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
      (g := q) (r := 0) (s := 0) (show (1 : Real) ≤ 2 by norm_num)
  have hPot := (hcont1.mono hIcc1).clm_comp
    (continuousOn_const : ContinuousOn (fun _ : Real => Inc) (Set.Icc 0 tau))
  have hpert : ContinuousOn
      (fun t : Real ↦ scalarGalerkinPert (I := I) (M := M) S T t)
      (Set.Icc (0 : Real) tau) := by
    change ContinuousOn
      ((fun t : Real => lapDiff (I := I) (M := M) S.metric T t) +
        fun t => conjugateHeatPotentialOperator (I := I) (M := M) S T t |>.comp Inc)
      (Set.Icc (0 : Real) tau)
    exact (hcont2.mono hIcc2).add hPot
  exact ⟨⟨tau⟩, exists_galerkin_solution_on (I := I) (M := M) S T htau htau_one hpert⟩

end DifferentialGeometry.RicciFlow.Entropy

end
