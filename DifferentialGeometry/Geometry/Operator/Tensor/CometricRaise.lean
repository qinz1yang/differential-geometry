module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Geometry.Operator.Tensor




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def cometricRaiseSlot0FieldFun (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 (s + 2)) (x : M) : TensorField.TensorRSSpace 1 (s + 1) I x :=
  cometricRaiseSlot0Fib g₀ s x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from S.toSection x)
      (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))

noncomputable def cometricRaiseSlot0FieldSection (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 (s + 2)) :=
  letI : NormedAddCommGroup (TensorRSModel 1 (s + 1) ℝ E) :=
    TensorField.tensorRSModelNormedAddCommGroup 1 (s + 1)
  letI : NormedSpace ℝ (TensorRSModel 1 (s + 1) ℝ E) :=
    TensorField.tensorRSModelNormedSpace 1 (s + 1)
  letI : TopologicalSpace (TotalSpace (TensorRSModel 1 (s + 1) ℝ E)
      (fun y : M => TensorRSSpace 1 (s + 1) I y)) :=
    TensorField.tensorRSBundleTopology 1 (s + 1)
  letI : FiberBundle (TensorRSModel 1 (s + 1) ℝ E)
      (fun y : M => TensorRSSpace 1 (s + 1) I y) :=
    TensorField.tensorRSBundleFiber 1 (s + 1)
  (⟨cometricRaiseSlot0FieldFun (I := I) (M := M) g₀ s S,
      DifferentialGeometry.Geometry.Metric.Contraction.cometricRaiseSlot0Fib_section_contMDiff (I := I) g₀ s
        (fun x : M =>
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from S.toSection x)
            (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
        (contMDiff_unitEvalSection (I := I) (M := M) g₀ (s + 2) S)⟩ :
    ContMDiffSection I (TensorRSModel 1 (s + 1) ℝ E) ∞ (fun y : M => TensorRSSpace 1 (s + 1) I y))

def cometricRaiseSlot0Field (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 (s + 2)) : SmoothCcTensor g₀ 1 (s + 1) where
  toSection := cometricRaiseSlot0FieldSection (I := I) (M := M) g₀ s S
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] lemma cometricRaiseSlot0Field_toSection (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 (s + 2)) (x : M) :
    (cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x =
      cometricRaiseSlot0Fib g₀ s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from S.toSection x)
          (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma cometricRaiseSlot0Fib_clm_apply (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (D : Tensor0SSpace (s + 2) I x) (om : Tensor0SSpace 1 I x) :
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        cometricRaiseSlot0Fib g₀ s x D) om =
      TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) (s + 1) x
        (inverseMetricSharpFib (I := I) g₀ x om) D := by
  rfl

noncomputable def koszulCovecCc (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) : SmoothCcTensor g₀ 0 3 :=
  (1 / 2 : ℝ) •
    (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 2)
          (Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3 (I := I) g₀ T)
        + Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3) (Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3 (I := I) g₀ T)
        - Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
          (Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3 (I := I) g₀ T))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
lemma koszulCovecCc_unitModel (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (x : M) (a b c : TangentSpace I x) :
    Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
          tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b] =
      (1 / 2 : ℝ) *
        (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3 (I := I) g₀ T) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x b,
              tangentSpaceModelContinuousLinearEquiv (I := I) x a,
              tangentSpaceModelContinuousLinearEquiv (I := I) x c]
          + Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3 (I := I) g₀ T) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
              tangentSpaceModelContinuousLinearEquiv (I := I) x b,
              tangentSpaceModelContinuousLinearEquiv (I := I) x c]
          - Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3 (I := I) g₀ T) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
              tangentSpaceModelContinuousLinearEquiv (I := I) x b,
              tangentSpaceModelContinuousLinearEquiv (I := I) x a]) := by
  classical
  set W : SmoothCcTensor g₀ 0 3 := Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3 (I := I) g₀ T with hW
  have hperm : ∀ (σ : Equiv.Perm (Fin 3)) (m : Fin 3 → E),
      Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ W) x m =
        Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 W x (fun i => m (σ i)) := by
    intro σ m
    rw [Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel (I := I) g₀ σ W x,
      ContinuousMultilinearMap.domDomCongr_apply]
  have hlin : Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
          tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b] =
      (1 / 2 : ℝ) *
        (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
              (Equiv.swap (0 : Fin 3) 2) W) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
              tangentSpaceModelContinuousLinearEquiv (I := I) x a,
              tangentSpaceModelContinuousLinearEquiv (I := I) x b]
          + Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3) W) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
              tangentSpaceModelContinuousLinearEquiv (I := I) x a,
              tangentSpaceModelContinuousLinearEquiv (I := I) x b]
          - Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
              (Equiv.swap (1 : Fin 3) 2) W) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
              tangentSpaceModelContinuousLinearEquiv (I := I) x a,
              tangentSpaceModelContinuousLinearEquiv (I := I) x b]) := by
    simp only [koszulCovecCc, Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel, SmoothCcTensor.toSection_smul,
      SmoothCcTensor.toSection_add,
      SmoothCcTensor.toSection_sub, ContMDiffSection.coe_smul, ContMDiffSection.coe_add,
      ContMDiffSection.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
]
    rfl
  rw [hlin, hperm, hperm, hperm]
  have e1 : (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
      tangentSpaceModelContinuousLinearEquiv (I := I) x a,
      tangentSpaceModelContinuousLinearEquiv (I := I) x b] : Fin 3 → E)
      ((Equiv.swap (0 : Fin 3) 2) i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x b,
        tangentSpaceModelContinuousLinearEquiv (I := I) x a,
        tangentSpaceModelContinuousLinearEquiv (I := I) x c] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have e2 : (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
      tangentSpaceModelContinuousLinearEquiv (I := I) x a,
      tangentSpaceModelContinuousLinearEquiv (I := I) x b] : Fin 3 → E)
      ((finRotate 3) i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
        tangentSpaceModelContinuousLinearEquiv (I := I) x b,
        tangentSpaceModelContinuousLinearEquiv (I := I) x c] := by
    funext i; fin_cases i <;> simp [finRotate_apply]
  have e3 : (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
      tangentSpaceModelContinuousLinearEquiv (I := I) x a,
      tangentSpaceModelContinuousLinearEquiv (I := I) x b] : Fin 3 → E)
      ((Equiv.swap (1 : Fin 3) 2) i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
        tangentSpaceModelContinuousLinearEquiv (I := I) x b,
        tangentSpaceModelContinuousLinearEquiv (I := I) x a] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e1, e2, e3]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricRaiseSlot0Field_smul
    (g : SmoothRiemannianMetric I M) (s : ℕ) (a : ℝ)
    (W : SmoothCcTensor g 0 (s + 2)) :
    cometricRaiseSlot0Field (I := I) (M := M) g s (a • W) =
      a • cometricRaiseSlot0Field (I := I) (M := M) g s W := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((a • cometricRaiseSlot0Field (I := I) (M := M) g s W).toSection x) =
      a • (cometricRaiseSlot0Field (I := I) (M := M) g s W).toSection x from by
    rw [SmoothCcTensor.toSection_smul]
    rfl]
  rw [cometricRaiseSlot0Field_toSection, cometricRaiseSlot0Field_toSection]
  rw [show ((a • W).toSection x : TensorRSSpace 0 (s + 2) I x) =
      a • W.toSection x from by
    rw [SmoothCcTensor.toSection_smul]
    rfl]
  rw [smul_apply]
  apply ContinuousLinearMap.ext
  intro om
  rw [smul_apply,
    cometricRaiseSlot0Fib_clm_apply, cometricRaiseSlot0Fib_clm_apply]
  rw [map_smul]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricRaiseSlot0Field_zero_sub
    (g : SmoothRiemannianMetric I M)
    (W W' : SmoothCcTensor g 0 2) :
    cometricRaiseSlot0Field (I := I) (M := M) g 0 (W - W') =
      cometricRaiseSlot0Field (I := I) (M := M) g 0 W -
        cometricRaiseSlot0Field (I := I) (M := M) g 0 W' := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [SmoothCcTensor.toSection_sub,
    cometricRaiseSlot0Field_toSection]
  rfl




end DifferentialGeometry.Geometry.Operator.Tensor

end
