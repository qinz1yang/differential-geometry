module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphismJetBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.CometricTraceFrame
public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.CurvatureTraceSmoothness
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold DifferentialGeometry.Geometry.TensorField
open scoped BigOperators Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Metric.Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] in
theorem pairTrace_decomposition (g gm : SmoothRiemannianMetric I M) (s : Nat) :
    secondMetricCometricDoubleTraceField (I := I) (M := M) g gm s =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g (s + 2) (s + 2) s
        (cometricDoubleTraceField (I := I) g s)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (s + 1)
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro Z
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro mm
  have hLHS : Tensor0SSpace.toModel
      ((show Tensor0SSpace (s + 2) I x →L[Real] Tensor0SSpace s I x from
        (secondMetricCometricDoubleTraceField (I := I) (M := M) g gm s).toSection x) Z) mm =
      ∑ c : Fin (Module.finrank Real E),
        Tensor0SSpace.toModel Z
          (Fin.cons ((smoothOrthoFrame (I := I) gm x c x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) gm x c x : TangentSpace I x) : E) mm)) := by
    rw [show ((show Tensor0SSpace (s + 2) I x →L[Real] Tensor0SSpace s I x from
        (secondMetricCometricDoubleTraceField (I := I) (M := M) g gm s).toSection x) Z) =
        CometricDoubleTrace.cometricDoubleTraceFib (I := I) gm s x Z from rfl]
    rw [cometricDoubleTraceFib_toModel (I := I) gm s x Z]
    rw [modelDoubleTrace_apply (E := E) s (CometricDoubleTrace.cometricLmodel (I := I) gm x)]
    rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) gm x
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
      (Tensor0SSpace.toModel Z) mm]
    simp only [tangentSpaceModelContinuousLinearEquiv_apply]
  rw [hLHS]
  have hRHS : Tensor0SSpace.toModel
      ((show Tensor0SSpace (s + 2) I x →L[Real] Tensor0SSpace s I x from
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g (s + 2) (s + 2) s
          (cometricDoubleTraceField (I := I) g s)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (s + 1)
            (metricComparisonEndomorphismField (I := I) (M := M) g gm))).toSection x) Z) mm =
      ∑ a : Fin (Module.finrank Real E),
        Tensor0SSpace.toModel Z
          (Fin.cons (show E from metricComparisonEndomorphism (I := I) g gm x
              (smoothOrthoFrame (I := I) g x a x))
            (Fin.cons ((smoothOrthoFrame (I := I) g x a x : TangentSpace I x) : E) mm)) := by
    rw [show ((show Tensor0SSpace (s + 2) I x →L[Real] Tensor0SSpace s I x from
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g (s + 2) (s + 2) s
          (cometricDoubleTraceField (I := I) g s)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (s + 1)
            (metricComparisonEndomorphismField (I := I) (M := M) g gm))).toSection x) Z) =
        CometricDoubleTrace.cometricDoubleTraceFib (I := I) g s x
          (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 2) 0 x
            (metricComparisonEndomorphismField (I := I) (M := M) g gm x) Z) from by
      rw [OperatorField.operatorFieldComposition_toSection]
      rfl]
    rw [cometricDoubleTraceFib_toModel (I := I) g s x]
    rw [modelDoubleTrace_apply (E := E) s (CometricDoubleTrace.cometricLmodel (I := I) g x)]
    rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g x
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
      (Tensor0SSpace.toModel
        (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 2) 0 x
          (metricComparisonEndomorphismField (I := I) (M := M) g gm x) Z)) mm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [slotInsertEndoFib_apply_eval]
    rw [Fin.update_cons_zero]
    rfl
  rw [hRHS]
  have hGrep : ∀ a : Fin (Module.finrank Real E),
      (show E from metricComparisonEndomorphism (I := I) g gm x
        (smoothOrthoFrame (I := I) g x a x)) =
        ∑ c : Fin (Module.finrank Real E),
          g.inner x (smoothOrthoFrame (I := I) g x a x)
              (smoothOrthoFrame (I := I) gm x c x) •
            (smoothOrthoFrame (I := I) gm x c x : E) := by
    intro a
    have h1 := smoothOrthoFrame_parseval_expand (I := I) (M := M) gm x
      (metricComparisonEndomorphism (I := I) g gm x (smoothOrthoFrame (I := I) g x a x))
    rw [show (show E from metricComparisonEndomorphism (I := I) g gm x
        (smoothOrthoFrame (I := I) g x a x)) =
        metricComparisonEndomorphism (I := I) g gm x
          (smoothOrthoFrame (I := I) g x a x) from rfl]
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    rw [gm.symm x (smoothOrthoFrame (I := I) gm x c x)
      (metricComparisonEndomorphism (I := I) g gm x (smoothOrthoFrame (I := I) g x a x))]
    rw [show gm.inner x
        (metricComparisonEndomorphism (I := I) g gm x (smoothOrthoFrame (I := I) g x a x))
        (smoothOrthoFrame (I := I) gm x c x) =
        g.inner x (smoothOrthoFrame (I := I) g x a x)
          (smoothOrthoFrame (I := I) gm x c x) from by
      rw [metricComparisonEndomorphism_apply]
      rw [inverseMetricSharpFib_inner (I := I) gm x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x (smoothOrthoFrame (I := I) g x a x))
        (smoothOrthoFrame (I := I) gm x c x)]
      rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x)
          (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x (smoothOrthoFrame (I := I) g x a x))
          (smoothOrthoFrame (I := I) gm x c x) =
          DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x)
            (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x (smoothOrthoFrame (I := I) g x a x))
            (smoothOrthoFrame (I := I) gm x c x) from rfl]
      rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]]
  symm
  calc (∑ a : Fin (Module.finrank Real E),
        Tensor0SSpace.toModel Z
          (Fin.cons (show E from metricComparisonEndomorphism (I := I) g gm x
              (smoothOrthoFrame (I := I) g x a x))
            (Fin.cons ((smoothOrthoFrame (I := I) g x a x : TangentSpace I x) : E) mm))) =
      ∑ a : Fin (Module.finrank Real E), ∑ c : Fin (Module.finrank Real E),
        g.inner x (smoothOrthoFrame (I := I) g x a x)
            (smoothOrthoFrame (I := I) gm x c x) *
          Tensor0SSpace.toModel Z
            (Fin.cons ((smoothOrthoFrame (I := I) gm x c x : TangentSpace I x) : E)
              (Fin.cons ((smoothOrthoFrame (I := I) g x a x : TangentSpace I x) : E) mm)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hGrep a]
        exact Sobolev.toModel_cons_sum_smul_deTurckLieConnectionDifferenceDerivative (E := E) (Tensor0SSpace.toModel Z)
          (Module.finrank Real E)
          (fun c => g.inner x (smoothOrthoFrame (I := I) g x a x)
            (smoothOrthoFrame (I := I) gm x c x))
          (fun c => (smoothOrthoFrame (I := I) gm x c x : E))
          (Fin.cons ((smoothOrthoFrame (I := I) g x a x : TangentSpace I x) : E) mm)
    _ = ∑ c : Fin (Module.finrank Real E), ∑ a : Fin (Module.finrank Real E),
        g.inner x (smoothOrthoFrame (I := I) g x a x)
            (smoothOrthoFrame (I := I) gm x c x) *
          Tensor0SSpace.toModel Z
            (Fin.cons ((smoothOrthoFrame (I := I) gm x c x : TangentSpace I x) : E)
              (Fin.cons ((smoothOrthoFrame (I := I) g x a x : TangentSpace I x) : E) mm)) :=
        Finset.sum_comm
    _ = ∑ c : Fin (Module.finrank Real E),
        Tensor0SSpace.toModel Z
          (Fin.cons ((smoothOrthoFrame (I := I) gm x c x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) gm x c x : TangentSpace I x) : E) mm)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hsum := Tensor0SModel.apply_cons_cons_sum_smul (E := E) (Tensor0SSpace.toModel Z)
          ((smoothOrthoFrame (I := I) gm x c x : TangentSpace I x) : E)
          (Module.finrank Real E)
          (fun a => g.inner x (smoothOrthoFrame (I := I) g x a x)
            (smoothOrthoFrame (I := I) gm x c x))
          (fun a => (smoothOrthoFrame (I := I) g x a x : E)) mm
        rw [← hsum]
        have hrep0 := smoothOrthoFrame_parseval_expand (I := I) (M := M) g x
          (smoothOrthoFrame (I := I) gm x c x)
        have hrepModel :
            (∑ a : Fin (Module.finrank Real E),
              g.inner x (smoothOrthoFrame (I := I) g x a x)
                  (smoothOrthoFrame (I := I) gm x c x) •
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g x a x)) =
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) gm x c x) := by
          simpa only [map_sum, map_smul] using congrArg
              (tangentSpaceModelContinuousLinearEquiv (I := I) x) hrep0 |>.symm
        simpa only [tangentSpaceModelContinuousLinearEquiv_apply] using congrArg
            (fun q : E => Tensor0SSpace.toModel Z
              (Fin.cons (smoothOrthoFrame (I := I) gm x c x : E)
                (Fin.cons q mm))) hrepModel

def pairSlot2 (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I (E →L[Real] E) ∞
      (fun x : M => TangentSpace I x →L[Real] TangentSpace I x))
    (j : Fin 2) (S : SmoothCcTensor g 0 2) : SmoothCcTensor g 0 2 :=
  Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) j)
    (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ)
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) j) S))

def pairProd4 (g : SmoothRiemannianMetric I M)
    (A B : SmoothCcTensor g 0 2) : SmoothCcTensor g 0 4 :=
  OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 4
    (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 2 B) A

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
theorem pairSlot2_eval (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I (E →L[Real] E) ∞
      (fun x : M => TangentSpace I x →L[Real] TangentSpace I x))
    (j : Fin 2) (S : SmoothCcTensor g 0 2) (x : M) (v : Fin 2 → E) :
      unitModel (I := I) (M := M) g 2
        (pairSlot2 (I := I) (M := M) g Λ j S) x v =
      unitModel (I := I) (M := M) g 2 S x
        (Function.update v j (tangentLinearMapToModel (Λ x) (v j))) := by
  classical
  rw [pairSlot2, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  rw [unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
    Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection, slotInsertEndoFib_apply_eval]
  rw [show Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 2 I x from
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) j) S).toSection x)
        (unitTensor (I := I) (M := M) x)) =
      unitModel (I := I) (M := M) g 2
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) j) S) x from rfl]
  rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext k
  fin_cases j <;> fin_cases k <;> simp [Equiv.swap_apply_def]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma pair_extend_cons
    (g : SmoothRiemannianMetric I M) (r s : Nat)
    (Φ : SmoothCcTensor g r s) (x : M)
    (D : Tensor0SSpace (r + 1) I x) (v0 : TangentSpace I x)
    (vs : Fin s → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace (r + 1) I x →L[Real]
            Tensor0SSpace (s + 1) I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s Φ).toSection x) D)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v0) vs) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[Real] Tensor0SSpace s I x from
          Φ.toSection x)
          (tensor0SCurry (I := I) (M := M) (𝕜 := Real) r x D v0)) vs := by
  rw [show ((show Tensor0SSpace (r + 1) I x →L[Real]
      Tensor0SSpace (s + 1) I x from
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s Φ).toSection x) D) =
      OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) r s x
        (show Tensor0SSpace r I x →L[Real] Tensor0SSpace s I x from
          Φ.toSection x) D from rfl]
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    OperatorField.Basic.Spectral.slotExtendFib_apply_eval (I := I) (M := M) r s x
      (show Tensor0SSpace r I x →L[Real] Tensor0SSpace s I x from
        Φ.toSection x) D
      (tangentSpaceModelContinuousLinearEquiv (I := I) x v0) vs

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
private lemma pair_extend2_eval (g : SmoothRiemannianMetric I M)
    (B : SmoothCcTensor g 0 2) (x : M) (D : Tensor0SSpace 2 I x)
    (u : Fin 4 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[Real] Tensor0SSpace 4 I x from
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 2 B).toSection x) D)
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (u k)) =
      Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (u 0),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (u 1)] *
        unitModel (I := I) (M := M) g 2 B x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (u 2),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (u 3)] := by
  have hu : (fun k : Fin 4 =>
      tangentSpaceModelContinuousLinearEquiv (I := I) x (u k)) =
      Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (u 0))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (u 1))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (u 2),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (u 3)]) := by
    funext k
    fin_cases k <;> rfl
  rw [show Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[Real] Tensor0SSpace 4 I x from
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 2 B).toSection x) D)
        (fun k : Fin 4 =>
          tangentSpaceModelContinuousLinearEquiv (I := I) x (u k)) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[Real] Tensor0SSpace 4 I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 1 B)).toSection x) D)
        (fun k : Fin 4 =>
          tangentSpaceModelContinuousLinearEquiv (I := I) x (u k)) from rfl]
  rw [hu]
  rw [pair_extend_cons (I := I) (M := M) g 1 3
    (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 1 B) x D (u 0)]
  rw [show ((show Tensor0SSpace 1 I x →L[Real] Tensor0SSpace 3 I x from
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 1 B).toSection x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := Real) 1 x D (u 0))) =
      ((show Tensor0SSpace 1 I x →L[Real] Tensor0SSpace 3 I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 B).toSection x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := Real) 1 x D (u 0))) from rfl]
  rw [pair_extend_cons (I := I) (M := M) g 0 2 B x
    (tensor0SCurry (I := I) (M := M) (𝕜 := Real) 1 x D (u 0)) (u 1)]
  set t : Tensor0SSpace 0 I x :=
    tensor0SCurry (I := I) (M := M) (𝕜 := Real) 0 x
      (tensor0SCurry (I := I) (M := M) (𝕜 := Real) 1 x D (u 0)) (u 1)
      with ht_def
  have htval : Tensor0SSpace.toModel t (fun i : Fin 0 => i.elim0) =
      Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (u 0),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (u 1)] := by
    rw [ht_def]
    have hfirst := Multilinear.Bundle.tensor0S_curry_toModel_apply
      (I := I) (M := M)
      (T := tensor0SCurry (I := I) (M := M) (𝕜 := Real) 1 x D (u 0))
      (v0 := tangentSpaceModelContinuousLinearEquiv (I := I) x (u 1))
      (vs := fun i : Fin 0 => i.elim0)
    have hsecond := Multilinear.Bundle.tensor0S_curry_toModel_apply
      (I := I) (M := M) (T := D)
      (v0 := tangentSpaceModelContinuousLinearEquiv (I := I) x (u 0))
      (vs := Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (u 1))
        (fun i : Fin 0 => i.elim0))
    rw [ContinuousLinearEquiv.symm_apply_apply] at hfirst hsecond
    rw [hfirst, hsecond]
    congr 1
  have hdecomp := Sobolev.tensor0S_zero_rank_decomp_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) x t
  rw [htval] at hdecomp
  rw [hdecomp, map_smul]
  rw [Tensor0SSpace.toModel_smul, smul_apply,
    smul_eq_mul]
  rfl

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem pairProd4_eval (g : SmoothRiemannianMetric I M)
    (A B : SmoothCcTensor g 0 2) (x : M) (v : Fin 4 → E) :
    unitModel (I := I) (M := M) g 4
        (pairProd4 (I := I) (M := M) g A B) x v =
      unitModel (I := I) (M := M) g 2 A x ![v 0, v 1] *
        unitModel (I := I) (M := M) g 2 B x ![v 2, v 3] := by
  rw [unitModel, pairProd4, OperatorField.Defs.Spectral.operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply]
  have hpair := pair_extend2_eval (I := I) (M := M) g B x
    ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 2 I x from
      A.toSection x) (unitTensor (I := I) (M := M) x))
    (fun k => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v k))
  simpa only [ContinuousLinearEquiv.apply_symm_apply, unitModel] using hpair

end Spectral
end Analysis
end DifferentialGeometry
