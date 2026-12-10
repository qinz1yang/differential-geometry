module

public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.FiberNorm
public import DifferentialGeometry.Geometry.Metric.Contraction.InteriorProduct
public import DifferentialGeometry.Geometry.Operator.Tensor.CometricRaise
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg riemannianFiberNormSq_zero)

noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Connection.CovariantGradient (covGrad covGrad_zero)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel (unitTensor unitModel)
open DifferentialGeometry.Geometry.Operator.Tensor (cometricRaiseSlot0Field cometricRaiseSlot0Field_toSection cometricRaiseSlot0Fib_clm_apply reindexCoefficientInputSlots reindexCoefficientInputSlots_toSection reindexCoefficientInputSlotsFiber reindexCoefficientInputSlotsFiber_apply)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck (smoothCcTensor_ext_of_unitModel)
open DifferentialGeometry.Geometry.Metric.Contraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

noncomputable def ipLowCoeff (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 3 1 :=
  reindexCoefficientInputSlots (I := I) (M := M) g 3 1
    (cometricDoubleTraceField (I := I) g 1) DifferentialGeometry.Geometry.Metric.Contraction.interiorProductTracePerm

noncomputable def ipLowCc (g : SmoothRiemannianMetric I M) (om : SmoothCcTensor g 0 1) :
    SmoothCcTensor g 2 1 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 1
    (ipLowCoeff (I := I) (M := M) g)
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem ipLowCc_eq_ccOperatorFieldComp
    (g : SmoothRiemannianMetric I M) (om : SmoothCcTensor g 0 1) :
    ipLowCc (I := I) (M := M) g om =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 1 (ipLowCoeff (I := I) (M := M) g)
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om)) := rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem ipLowCc_sub
    (g : SmoothRiemannianMetric I M) (a b : SmoothCcTensor g 0 1) :
    ipLowCc (I := I) (M := M) g (a - b) =
      ipLowCc (I := I) (M := M) g a - ipLowCc (I := I) (M := M) g b := by
  rw [ipLowCc_eq_ccOperatorFieldComp, ipLowCc_eq_ccOperatorFieldComp, ipLowCc_eq_ccOperatorFieldComp,
    OperatorField.Basic.Spectral.slotExtend_sub, OperatorField.Basic.Spectral.slotExtend_sub,
    show OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 1 =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 1 from rfl,
    OperatorField.ccOperatorFieldComp_sub_right]

section Eval

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma ipjb_rank0_smul_unit (x : M) (c : Tensor0SSpace 0 I x) :
    c = Tensor0SSpace.toModel c (fun i : Fin 0 => i.elim0) •
      unitTensor (I := I) (M := M) x := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  have h1 : Tensor0SSpace.toModel (unitTensor (I := I) (M := M) x) v = (1 : ℝ) := rfl
  rw [h1, mul_one]
  congr 1
  funext i
  exact i.elim0

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem ipjb_orthoFrame_basis (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
      ∀ i, bse i = smoothOrthoFrame (I := I) g x i x := by
  classical
  have horth : ∀ a b : Fin (Module.finrank ℝ E),
      g.inner x (smoothOrthoFrame (I := I) g x a x)
        (smoothOrthoFrame (I := I) g x b x) = if a = b then 1 else 0 :=
    fun a b => smoothOrthoFrame_orthonormal_at_center (I := I) g x a b
  have he_li : LinearIndependent ℝ
      (fun i => smoothOrthoFrame (I := I) g x i x) := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g.inner x (smoothOrthoFrame (I := I) g x k x)
        (∑ j ∈ fs, c j • smoothOrthoFrame (I := I) g x j x) = 0 := by
      rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs, g.inner x (smoothOrthoFrame (I := I) g x k x)
        (c j • smoothOrthoFrame (I := I) g x j x) =
        c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [(g.inner x (smoothOrthoFrame (I := I) g x k x)).map_smul (c j),
        smul_eq_mul, horth k j]
    rw [Finset.sum_congr rfl h_pull, Finset.sum_eq_single_of_mem k hk_mem] at h_zero
    · rwa [ite_eq_left rfl, mul_one] at h_zero
    · intro j _ hjk
      rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ E :=
    Fintype.card_fin _
  exact ⟨basisOfLinearIndependentOfCardEqFinrank he_li hcard,
    fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank he_li hcard) i⟩

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem eq_sum_inner_smoothOrthoFrame_smul (g : SmoothRiemannianMetric I M) (x : M)
    (u : TangentSpace I x) :
    u = ∑ i : Fin (Module.finrank ℝ E),
      g.inner x u (smoothOrthoFrame (I := I) g x i x) •
        smoothOrthoFrame (I := I) g x i x := by
  classical
  obtain ⟨bse, hbse⟩ := ipjb_orthoFrame_basis (I := I) (M := M) g x
  have horth : ∀ a b : Fin (Module.finrank ℝ E),
      g.inner x (smoothOrthoFrame (I := I) g x a x)
        (smoothOrthoFrame (I := I) g x b x) = if a = b then 1 else 0 :=
    fun a b => smoothOrthoFrame_orthonormal_at_center (I := I) g x a b
  have hcoeff : ∀ j : Fin (Module.finrank ℝ E),
      g.inner x u (smoothOrthoFrame (I := I) g x j x) = bse.repr u j := by
    intro j
    rw [g.symm x u (smoothOrthoFrame (I := I) g x j x)]
    conv_lhs => rw [← bse.sum_repr u]
    rw [map_sum]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => by
      rw [(g.inner x (smoothOrthoFrame (I := I) g x j x)).map_smul (bse.repr u i),
        smul_eq_mul, hbse i, horth j i])]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [ite_eq_left rfl, mul_one]
    · intro i _ hij
      rw [ite_eq_right (fun h => hij h.symm), mul_zero]
  calc u = ∑ i : Fin (Module.finrank ℝ E), bse.repr u i • bse i := (bse.sum_repr u).symm
    _ = ∑ i : Fin (Module.finrank ℝ E),
        g.inner x u (smoothOrthoFrame (I := I) g x i x) •
          smoothOrthoFrame (I := I) g x i x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoeff i, hbse i]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma ipjb_trace_center (g : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 1 → E) :
    Tensor0SSpace.toModel (CometricDoubleTrace.cometricDoubleTraceFib (I := I) g 1 x D) m =
      ∑ c : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x c x))
            (Fin.cons
              (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g x c x)) m)) := by
  rw [show Tensor0SSpace.toModel (CometricDoubleTrace.cometricDoubleTraceFib (I := I) g 1 x D) m =
      CometricDoubleTrace.modelDoubleTrace (E := E) 1 (CometricDoubleTrace.cometricLmodel (I := I) g x)
        (Tensor0SSpace.toModel D) m from by
    rw [cometricDoubleTraceFib_toModel (I := I) g 1 x D]]
  rw [modelDoubleTrace_apply (E := E) 1 (CometricDoubleTrace.cometricLmodel (I := I) g x)
    (Tensor0SSpace.toModel D) m]
  exact cometric_dualTrace_eq_orthoFrame_diag (I := I) g (s := 1) x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel D) m

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma ipjb_slotExt2_toModel (g : SmoothRiemannianMetric I M)
    (om : SmoothCcTensor g 0 1) (x : M) (A : Tensor0SSpace 2 I x) (u0 u1 u2 : E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om)).toSection x) A)
        ![u0, u1, u2] =
      Tensor0SSpace.toModel A ![u0, u1] *
        unitModel (I := I) (M := M) g 1 om x ![u2] := by
  have h0 : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om)).toSection x) A) ![u0, u1, u2] =
      Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.OperatorField.Defs.Connection.slotExtendFib (I := I) (M := M) 1 2 x
          (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om).toSection x) A)
        (Fin.cons u0 ![u1, u2]) := rfl
  rw [h0]
  rw [DifferentialGeometry.Geometry.OperatorField.Basic.Connection.slotExtendFib_apply_eval (I := I) (M := M) 1 2 x
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om).toSection x) A u0 ![u1, u2]]
  have h1 : Tensor0SSpace.toModel
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om).toSection x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x A
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u0))) ![u1, u2] =
      Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.OperatorField.Defs.Connection.slotExtendFib (I := I) (M := M) 0 1 x
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from om.toSection x)
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x A
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u0)))
        (Fin.cons u1 ![u2]) := rfl
  rw [h1]
  rw [DifferentialGeometry.Geometry.OperatorField.Basic.Connection.slotExtendFib_apply_eval (I := I) (M := M) 0 1 x
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from om.toSection x)
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x A
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u0)) u1 ![u2]]
  have hc : tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x A
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u0))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u1) =
      Tensor0SSpace.toModel A ![u0, u1] • unitTensor (I := I) (M := M) x := by
    have h2 := ipjb_rank0_smul_unit (I := I) (M := M) x
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x A
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u1))
    rw [h2]
    congr 1
  rw [hc, ContinuousLinearMap.map_smul, Tensor0SSpace.toModel_smul,
    smul_apply, smul_eq_mul]
  rw [unitModel]

omit [NeZero (Module.finrank ℝ E)] in
lemma continuousMultilinearMap_cons_sum_smul {n : ℕ}
    (Zm : Tensor0SModel (n + 1) ℝ E) (d : ℕ) (t : Fin d → ℝ)
    (u : Fin d → E) (rest : Fin n → E) :
    Zm (Fin.cons (∑ c, t c • u c) rest) =
      ∑ c, t c * Zm (Fin.cons (u c) rest) := by
  classical
  have h1 : ∀ v : E, (Fin.cons v rest : Fin (n + 1) → E) =
      Function.update (Fin.cons (0 : E) rest) 0 v := by
    intro v
    rw [Fin.update_cons_zero]
  have hgen : ∀ ss : Finset (Fin d),
      Zm (Function.update (Fin.cons (0 : E) rest) 0 (∑ c ∈ ss, t c • u c)) =
        ∑ c ∈ ss, t c * Zm (Function.update (Fin.cons (0 : E) rest) 0 (u c)) := by
    intro ss
    induction ss using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        rw [show (0 : E) = ((0 : ℝ) • (0 : E)) from (zero_smul ℝ (0 : E)).symm]
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [zero_smul]
    | @insert a ss ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        rw [ContinuousMultilinearMap.map_update_add]
        rw [ih]
        congr 1
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [smul_eq_mul]
  have h2 := hgen Finset.univ
  rw [h1, h2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← h1 (u c)]

end Eval

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ipLowCc_toSec_ip (g : SmoothRiemannianMetric I M) (om : SmoothCcTensor g 0 1)
    (x : M) (V : TangentSpace I x)
    (hflat : ∀ z : TangentSpace I x,
      unitModel (I := I) (M := M) g 1 om x
          (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z) =
        g.inner x V z) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 1 I x from
        (ipLowCc (I := I) (M := M) g om).toSection x) =
      DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 x V := by
  exact DifferentialGeometry.Geometry.Metric.Contraction.interiorProduct_eq_cometricDoubleTrace_slotExtend
    (I := I) (M := M) g om x V hflat

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
lemma ipjb_iteratedCovGrad_zero (g : SmoothRiemannianMetric I M) (r s j : ℕ) :
    CovariantGradient.iteratedCovGrad (I := I) g r s j (0 : SmoothCcTensor g r s) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [CovariantGradient.iteratedCovGrad_succ, ih]
      exact covGrad_zero (I := I) (M := M) (g := g) (r := r) (s := s + j)

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma ipjb_riemannianFiberNormSq_trace_succ (g : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 3 (1 + (i + 1)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 3 1 (i + 1)
          (cometricDoubleTraceField (I := I) g 1)).toSection x) = 0 := by
  rw [← Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M) g 3 1 i
    (cometricDoubleTraceField (I := I) g 1) x]
  rw [show covGrad (I := I) (M := M) g 3 1 (cometricDoubleTraceField (I := I) g 1) =
      (0 : SmoothCcTensor g 3 2) from
    cometricDoubleTraceField_covGrad_eq_zero (I := I) g 1]
  rw [ipjb_iteratedCovGrad_zero (I := I) (M := M) g 3 2 i]
  rw [show ((0 : SmoothCcTensor g 3 (2 + i)).toSection x) =
      (0 : TensorRSSpace 3 (2 + i) I x) from rfl]
  exact riemannianFiberNormSq_zero (I := I) (M := M) g 3 (1 + 1 + i) x

omit [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_ipLow_le (g : SmoothRiemannianMetric I M) :
    ∃ c : ℕ → ℝ, (∀ l, 0 ≤ c l) ∧
      ∀ (om : SmoothCcTensor g 0 1) (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 2 (1 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g 2 1 l
              (ipLowCc (I := I) (M := M) g om)).toSection x) ≤
          c l * ∑ m ∈ Finset.range (l + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 (1 + m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g 0 1 m om).toSection x) := by
  classical
  obtain ⟨NC, hNC_nn, hNC⟩ := Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor
    (I := I) (M := M) g 3 1 (cometricDoubleTraceField (I := I) g 1)
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn_nn : 0 ≤ n := by rw [hn_def]; positivity
  refine ⟨fun l => operatorFieldApplicationGdiag (E := E) l * NC * (n * n), fun l =>
    mul_nonneg (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l) hNC_nn)
      (mul_nonneg hn_nn hn_nn), ?_⟩
  intro om l x
  set Carm : SmoothCcTensor g 3 1 :=
    reindexCoefficientInputSlots (I := I) (M := M) g 3 1
      (cometricDoubleTraceField (I := I) g 1) DifferentialGeometry.Geometry.Metric.Contraction.interiorProductTracePerm with hCarm_def
  set P : SmoothCcTensor g 2 3 :=
    OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om) with hP_def
  have hgrid := riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g l 2 3 1 Carm P x
  have hCarm_jets : ∀ i : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g 3 (1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 3 1 i Carm).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 3 (1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 3 1 i
            (cometricDoubleTraceField (I := I) g 1)).toSection x) := by
    intro i
    rw [hCarm_def]
    exact DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g 3 1
      (cometricDoubleTraceField (I := I) g 1) DifferentialGeometry.Geometry.Metric.Contraction.interiorProductTracePerm i x
  have hP_jets : ∀ m : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g 2 (3 + m) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 2 3 m P).toSection x) ≤
        n * (n * riemannianFiberNormSq (I := I) (M := M) g 0 (1 + m) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 1 m om).toSection x)) := by
    intro m
    rw [hP_def]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g 1 2
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om) m x) ?_
    refine mul_le_mul_of_nonneg_left ?_ hn_nn
    exact riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g 0 1 om m x
  set Pj : ℕ → ℝ := fun m => riemannianFiberNormSq (I := I) (M := M) g 2 (3 + m) x
    ((CovariantGradient.iteratedCovGrad (I := I) g 2 3 m P).toSection x) with hPj_def
  set Wj : ℕ → ℝ := fun m => riemannianFiberNormSq (I := I) (M := M) g 0 (1 + m) x
    ((CovariantGradient.iteratedCovGrad (I := I) g 0 1 m om).toSection x) with hWj_def
  have hPj_nn : ∀ m, 0 ≤ Pj m := fun m =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g 2 (3 + m) x _
  have hWj_nn : ∀ m, 0 ≤ Wj m := fun m =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (1 + m) x _
  have hsingle : (∑ i ∈ Finset.range (l + 1),
        riemannianFiberNormSq (I := I) (M := M) g 3 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g 3 1 i Carm).toSection x) *
          ∑ m ∈ Finset.range (l + 1 - i), Pj m) ≤
      NC * ∑ m ∈ Finset.range (l + 1), Pj m := by
    rw [Finset.sum_eq_single 0]
    · rw [hCarm_jets 0]
      have h0 : riemannianFiberNormSq (I := I) (M := M) g 3 (1 + 0) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 3 1 0
            (cometricDoubleTraceField (I := I) g 1)).toSection x) ≤ NC := hNC x
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (l + 1 - 0), Pj m :=
        Finset.sum_nonneg (fun m _ => hPj_nn m)
      refine le_trans (mul_le_mul_of_nonneg_right h0 hsum_nn) ?_
      exact mul_le_mul_of_nonneg_left (le_refl _) hNC_nn
    · intro i hi hi0
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [hCarm_jets (i' + 1), ipjb_riemannianFiberNormSq_trace_succ (I := I) (M := M) g i' x, zero_mul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (by omega)) h0
  have hPsum : ∑ m ∈ Finset.range (l + 1), Pj m ≤
      (n * n) * ∑ m ∈ Finset.range (l + 1), Wj m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun m _ => ?_)
    calc Pj m ≤ n * (n * Wj m) := hP_jets m
      _ = (n * n) * Wj m := by ring
  calc riemannianFiberNormSq (I := I) (M := M) g 2 (1 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 2 1 l
          (ipLowCc (I := I) (M := M) g om)).toSection x)
      ≤ operatorFieldApplicationGdiag (E := E) l * ∑ i ∈ Finset.range (l + 1),
          riemannianFiberNormSq (I := I) (M := M) g 3 (1 + i) x
              ((CovariantGradient.iteratedCovGrad (I := I) g 3 1 i Carm).toSection x) *
            ∑ m ∈ Finset.range (l + 1 - i), Pj m := hgrid
    _ ≤ operatorFieldApplicationGdiag (E := E) l * (NC * ∑ m ∈ Finset.range (l + 1), Pj m) :=
        mul_le_mul_of_nonneg_left hsingle (operatorFieldApplicationGdiag_nonneg (E := E) l)
    _ ≤ operatorFieldApplicationGdiag (E := E) l * (NC * ((n * n) * ∑ m ∈ Finset.range (l + 1), Wj m)) := by
        refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) l)
        exact mul_le_mul_of_nonneg_left hPsum hNC_nn
    _ = operatorFieldApplicationGdiag (E := E) l * NC * (n * n) * ∑ m ∈ Finset.range (l + 1), Wj m := by
        ring

omit [I.Boundaryless] in
theorem norm_iteratedCovGrad_ipLow_le (g : SmoothRiemannianMetric I M) :
    ∃ c : ℕ → ℝ, (∀ l, 0 ≤ c l) ∧
      ∀ (om : SmoothCcTensor g 0 1) (l : ℕ),
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 1 l (ipLowCc (I := I) (M := M) g om)‖ ^ 2 ≤
          c l * ∑ m ∈ Finset.range (l + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 1 m om‖ ^ 2 := by
  classical
  obtain ⟨c, hc_nn, hc⟩ := riemannianFiberNormSq_iteratedCovGrad_ipLow_le (I := I) (M := M) g
  refine ⟨c, hc_nn, ?_⟩
  intro om l
  have hint : MeasureTheory.Integrable
      (fun x => c l * ∑ m ∈ Finset.range (l + 1),
        riemannianFiberNormSq (I := I) (M := M) g 0 (1 + m) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 1 m om).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine MeasureTheory.Integrable.const_mul ?_ _
    exact MeasureTheory.integrable_finsetSum _ (fun m _ =>
      Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g 0 (1 + m)
        (CovariantGradient.iteratedCovGrad (I := I) g 0 1 m om))
  have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g 2 (1 + l)
    (CovariantGradient.iteratedCovGrad (I := I) g 2 1 l (ipLowCc (I := I) (M := M) g om)) _ hint
    (fun x => hc om l x)
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (hc_nn l)
  rw [MeasureTheory.integral_finsetSum _ (fun m _ =>
    Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g 0 (1 + m)
      (CovariantGradient.iteratedCovGrad (I := I) g 0 1 m om))]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g 0 (1 + m)
      (CovariantGradient.iteratedCovGrad (I := I) g 0 1 m om),
    ← SmoothCcTensor.norm_def]

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem operatorFieldApplication_ipLowCc_eq_cometricRaiseSlot0Field
    (g : SmoothRiemannianMetric I M) (om : SmoothCcTensor g 0 1)
    (W : SmoothCcTensor g 0 2) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 1
        (ipLowCc (I := I) (M := M) g om) W =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 1 1
        (cometricRaiseSlot0Field (I := I) (M := M) g 0 W) om := by
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  let alpha : Tensor0SSpace 1 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from om.toSection x)
      (unitTensor (I := I) (M := M) x)
  have hflat : ∀ z : TangentSpace I x,
      unitModel (I := I) (M := M) g 1 om x (fun _ : Fin 1 => z) =
        g.inner x (inverseMetricSharpFib (I := I) g x alpha) z := by
    intro z
    rw [inverseMetricSharpFib_inner]
    change Tensor0SSpace.toModel alpha (fun _ : Fin 1 => (z : E)) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x) alpha z
    rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x) alpha z =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) alpha z from rfl]
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
    rfl
  apply ContinuousMultilinearMap.ext
  intro m
  rw [unitModel, unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection, OperatorField.Defs.Spectral.operatorFieldApplication_toSection,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [ipLowCc_toSec_ip (I := I) (M := M) g om x
    (inverseMetricSharpFib (I := I) g x alpha) hflat]
  rw [cometricRaiseSlot0Field_toSection,
    cometricRaiseSlot0Fib_clm_apply]

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField
