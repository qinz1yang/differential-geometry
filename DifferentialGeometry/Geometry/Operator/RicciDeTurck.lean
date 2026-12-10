module

public import DifferentialGeometry.Geometry.Operator.Tensor.SlotPassZero
public import DifferentialGeometry.Geometry.Operator.Tensor.CoefficientReindexing
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] in
private lemma ricciPrincipalCoefficientDoubleTraceModel_apply_symbolic
    (L : TensorField.Tensor0SModel 1 ℝ E →L[ℝ] E)
    (D : TensorField.Tensor0SModel 4 ℝ E) (m : Fin 2 → E) :
    ricciPrincipalCoefficientDoubleTraceModel (E := E) L D m =
      (1 / 2 : ℝ) *
        (CometricDoubleTrace.modelDoubleTrace (E := E) 2 L
            (ContinuousMultilinearMap.domDomCongr koszulSlotPerm D) m
          + CometricDoubleTrace.modelDoubleTrace (E := E) 2 L
              (ContinuousMultilinearMap.domDomCongr koszulSlotPerm D)
              (fun j : Fin 2 => m ((Equiv.swap (0 : Fin 2) 1) j))
          - CometricDoubleTrace.modelDoubleTrace (E := E) 2 L D m) := by
  classical
  have hpermApply :
      koszulSlotPerm 0 = 0 ∧ koszulSlotPerm 1 = 2 ∧
        koszulSlotPerm 2 = 3 ∧ koszulSlotPerm 3 = 1 := by
    unfold koszulSlotPerm
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  obtain ⟨hp0, hp1, hp2, hp3⟩ := hpermApply
  have hT03 : ∀ (mm : Fin 2 → E),
      CometricDoubleTrace.modelDoubleTrace (E := E) 2 L
          (ContinuousMultilinearMap.domDomCongr koszulSlotPerm D) mm =
        ∑ k : Fin (Module.finrank ℝ E),
          D (Fin.cons (L (TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
              ![mm 0, mm 1, (Module.finBasis ℝ E) k]) := by
    intro mm
    rw [modelDoubleTrace_apply (E := E) 2 L _ mm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    congr 1
    funext j
    have hperm : koszulSlotPerm j = ![(0 : Fin 4), 2, 3, 1] j := by
      fin_cases j
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
    rw [hperm]
    fin_cases j <;> rfl
  rw [ricciPrincipalCoefficientDoubleTraceModel_apply (E := E) L D m, hT03 m,
    hT03 (fun i => m (Equiv.swap (0 : Fin 2) 1 i)),
    modelDoubleTrace_apply (E := E) 2 L D m]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ricciSelf_twice_eq
    (g : SmoothRiemannianMetric I M) :
    ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g +
        ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g =
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
          (cometricDoubleTraceField (I := I) g 2) koszulSlotPerm
        + Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
            (Tensor.rsDomDomCongrSection (I := I) (M := M) g 4 2
              (Equiv.swap (0 : Fin 2) 1)
              (cometricDoubleTraceField (I := I) g 2)) koszulSlotPerm
        - cometricDoubleTraceField (I := I) g 2 := by
  classical
  apply DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.ext
  apply DFunLike.ext _ _
  intro x
  refine ContinuousLinearMap.ext (fun w => ?_)
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  beta_reduce
  change
    Tensor0SSpace.toModel
        (ricciDeTurckPrincipalCoefficientFiber (I := I) g x w +
          ricciDeTurckPrincipalCoefficientFiber (I := I) g x w) m =
      Tensor0SSpace.toModel
        (((Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
              (cometricDoubleTraceField (I := I) g 2) koszulSlotPerm).toSection x) w +
          ((Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
              (Tensor.rsDomDomCongrSection (I := I) (M := M) g 4 2
                (Equiv.swap (0 : Fin 2) 1)
                (cometricDoubleTraceField (I := I) g 2)) koszulSlotPerm).toSection x) w -
          ((cometricDoubleTraceField (I := I) g 2).toSection x) w) m
  rw [Tensor0SSpace.toModel_add, add_apply,
    ricciDeTurckPrincipalCoefficientFiber_toModel, ricciPrincipalCoefficientDoubleTraceModel_apply_symbolic,
    Tensor0SSpace.toModel_sub, Tensor0SSpace.toModel_add,
    sub_apply, add_apply]
  simp_rw [Tensor.reindexCoefficientInputSlots_toSection, Tensor.rsDomDomCongrSection_toSection,
    cometricDoubleTraceField_toSection]
  rw [Tensor.reindexCoefficientInputSlotsFiber_apply (I := I) 4 2 koszulSlotPerm x
    (CometricDoubleTrace.cometricDoubleTraceFib (I := I) g 2 x) w]
  rw [Tensor.reindexCoefficientInputSlotsFiber_apply (I := I) 4 2 koszulSlotPerm x
    (rsDomDomCongr (I := I) (Equiv.swap (0 : Fin 2) 1)
      (CometricDoubleTrace.cometricDoubleTraceFib (I := I) g 2 x)) w]
  rw [toModel_rsDomDomCongr_apply (I := I) (M := M)
    (Equiv.swap (0 : Fin 2) 1) (CometricDoubleTrace.cometricDoubleTraceFib (I := I) g 2 x)]
  rw [cometricDoubleTraceFib_toModel, cometricDoubleTraceFib_toModel]
  rw [Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  ring

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ricciDeTurckPrincipalCoefficient_self_eq_cometricTrace
    (g : SmoothRiemannianMetric I M) :
    ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g =
      (1 / 2 : ℝ) •
        (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
            (cometricDoubleTraceField (I := I) g 2) koszulSlotPerm
          + Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
              (Tensor.rsDomDomCongrSection (I := I) (M := M) g 4 2
                (Equiv.swap (0 : Fin 2) 1)
                (cometricDoubleTraceField (I := I) g 2)) koszulSlotPerm
          - cometricDoubleTraceField (I := I) g 2) := by
  have htwice := ricciSelf_twice_eq (I := I) (M := M) g
  calc
    ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g =
        (1 : ℝ) • ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g := by simp
    _ = ((1 / 2 : ℝ) + 1 / 2) •
        ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g := by norm_num
    _ = (1 / 2 : ℝ) • ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g +
        (1 / 2 : ℝ) • ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g := by
          rw [add_smul]
    _ = (1 / 2 : ℝ) •
        (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g +
          ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g) := by
          rw [smul_add]
    _ = (1 / 2 : ℝ) •
        (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
            (cometricDoubleTraceField (I := I) g 2) koszulSlotPerm
          + Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
              (Tensor.rsDomDomCongrSection (I := I) (M := M) g 4 2
                (Equiv.swap (0 : Fin 2) 1)
                (cometricDoubleTraceField (I := I) g 2)) koszulSlotPerm
          - cometricDoubleTraceField (I := I) g 2) := by rw [htwice]

end DifferentialGeometry.Geometry.Operator

end
