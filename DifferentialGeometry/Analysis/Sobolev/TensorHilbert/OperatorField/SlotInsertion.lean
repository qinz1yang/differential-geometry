module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Operator.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma bilinearSlotInsertionCoefficient_one_eq_reindex_slotExtend (g₀ : SmoothRiemannianMetric I M)
    (Term : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M => TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))) :
    bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 3 (finRotate 3).symm
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)))
        (Equiv.swap (0 : Fin 2) 1) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply tensor0SSpace_ext (I := I) 3 x
  intro w
  have hτ0 : (finRotate 3).symm (0 : Fin 3) = (2 : Fin 3) := by decide
  have hτ1 : (finRotate 3).symm (1 : Fin 3) = (0 : Fin 3) := by decide
  have hτ2 : (finRotate 3).symm (2 : Fin 3) = (1 : Fin 3) := by decide
  set D' : Tensor0SSpace 2 I x := Tensor0SSpace.ofModel
    (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
      (Tensor0SSpace.toModel D)) with hD'_def
  have hLHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term).toSection x) D) w =
      Tensor0SSpace.eval D
        (Function.update (Matrix.vecTail w) 0 (Term x (w 0) (Matrix.vecTail w 0))) := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term).toSection x) D) =
        bilinearSlotInsertCLM (I := I) (M := M) 1 x (Term x) D from rfl]
    rw [termSlotFib_apply_eval (I := I) (M := M) 1 x (Term x) D w]
    rw [slotInsertEndoFib_apply_natural]
  have e1 : Tensor0SSpace.eval
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 3 (finRotate 3).symm
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)))
          (Equiv.swap (0 : Fin 2) 1)).toSection x) D) w =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          rsDomDomCongr (finRotate 3).symm
            ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x)) D') w := by
    have h1 : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 3 (finRotate 3).symm
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)))
          (Equiv.swap (0 : Fin 2) 1)).toSection x) D) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          rsDomDomCongr (finRotate 3).symm
            ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x)) D') := by
      rw [reindexCoefficientInputSlots_toSection]
      rw [reindexCoefficientInputSlotsFiber_apply (I := I) 2 3 (Equiv.swap (0 : Fin 2) 1) x
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 3 (finRotate 3).symm
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term))).toSection x) D]
      rw [← hD'_def]
      rw [rsDomDomCongrSection_toSection]
    exact congrArg (fun t : Tensor0SSpace 3 I x => Tensor0SSpace.eval t w) h1
  have e2 : Tensor0SSpace.eval
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        rsDomDomCongr (finRotate 3).symm
          ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x)) D') w =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x) D')
        (fun i => w ((finRotate 3).symm i)) := by
    rw [rsDomDomCongr_apply_eval (I := I) (M := M) (finRotate 3).symm
      ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x) D' w]
  have e3 : Tensor0SSpace.eval
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x) D')
      (fun i => w ((finRotate 3).symm i)) =
      Tensor0SSpace.eval
        (bilinearSlotInsertCLM (I := I) (M := M) 0 x (Term x)
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0))))
        (Matrix.vecTail (fun i => w ((finRotate 3).symm i))) := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x) D') =
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x).symm
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term).toSection x).comp
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D')) from rfl]
    rw [show (fun i => w ((finRotate 3).symm i)) =
        Fin.cons (w ((finRotate 3).symm 0))
          (Matrix.vecTail (fun i => w ((finRotate 3).symm i))) from by
      funext k
      refine Fin.cases rfl (fun j => rfl) k]
    have hkey := Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M) (n := 2)
      (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x).symm
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term).toSection x).comp
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D')))
      (v0 := w ((finRotate 3).symm 0))
      (vs := Matrix.vecTail (fun i => w ((finRotate 3).symm i)))
    rw [ContinuousLinearEquiv.apply_symm_apply] at hkey
    rw [← hkey]
    rfl
  have e4 : Tensor0SSpace.eval
      (bilinearSlotInsertCLM (I := I) (M := M) 0 x (Term x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0))))
      (Matrix.vecTail (fun i => w ((finRotate 3).symm i))) =
      Tensor0SSpace.eval
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0)))
        (fun _ : Fin 1 =>
          Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2))) := by
    rw [termSlotFib_apply_eval (I := I) (M := M) 0 x (Term x)
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0)))
      (Matrix.vecTail (fun i => w ((finRotate 3).symm i)))]
    rw [slotInsertEndoFib_apply_natural]
    congr 1
    funext k
    refine Fin.cases ?_ (fun j => j.elim0) k
    rw [Function.update_self]
    rfl
  have e5 : Tensor0SSpace.eval
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0)))
      (fun _ : Fin 1 =>
        Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2))) =
      Tensor0SSpace.eval D'
        (Fin.cons (w ((finRotate 3).symm 0))
          (fun _ : Fin 1 =>
            Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2)))) :=
    Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M) (n := 1)
      (T := D') (v0 := w ((finRotate 3).symm 0))
      (vs := fun _ : Fin 1 =>
        Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2)))
  have e6 : Tensor0SSpace.eval D'
      (Fin.cons (w ((finRotate 3).symm 0))
        (fun _ : Fin 1 =>
          Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2)))) =
      Tensor0SSpace.eval D
        (Function.update (Matrix.vecTail w) 0 (Term x (w 0) (Matrix.vecTail w 0))) := by
    rw [hD'_def, Tensor0SSpace.eval_ofModel, ContinuousMultilinearMap.domDomCongr_apply,
      ← Tensor0SSpace.toModel_apply_tangent]
    rw [hτ0, hτ1, hτ2]
    congr 1
    funext k
    refine Fin.cases ?_ ?_ k
    · rw [show (Function.update (Matrix.vecTail w) 0
            (Term x (w 0) (Matrix.vecTail w 0)) (0 : Fin 2)) =
          Term x (w 0) (Matrix.vecTail w 0) from Function.update_self _ _ _]
      rfl
    · intro j
      refine Fin.cases ?_ (fun j2 => j2.elim0) j
      rw [show (Fin.succ (0 : Fin 1)) = (1 : Fin 2) from rfl]
      rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rfl
  rw [← Tensor0SSpace.eval_eq, ← Tensor0SSpace.eval_eq]
  rw [hLHS, e1, e2, e3, e4, e5, e6]

private def bilinearSlotInsertionCoefficientReindexPermFour : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![2, 0, 1, 3] : Fin 4 → Fin 4) i,
   fun i => (![1, 2, 0, 3] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma bilinearSlotInsertionCoefficient_two_eq_reindex_slotExtend (g₀ : SmoothRiemannianMetric I M)
    (Term : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M => TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))) :
    bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 Term =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
        (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 bilinearSlotInsertionCoefficientReindexPermFour
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)))
        (Equiv.swap (0 : Fin 3) 1) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply tensor0SSpace_ext (I := I) 4 x
  intro w
  have hτ0 : bilinearSlotInsertionCoefficientReindexPermFour (0 : Fin 4) = (2 : Fin 4) := by decide
  have hτ1 : bilinearSlotInsertionCoefficientReindexPermFour (1 : Fin 4) = (0 : Fin 4) := by decide
  have hτ2 : bilinearSlotInsertionCoefficientReindexPermFour (2 : Fin 4) = (1 : Fin 4) := by decide
  have hτ3 : bilinearSlotInsertionCoefficientReindexPermFour (3 : Fin 4) = (3 : Fin 4) := by decide
  set D' : Tensor0SSpace 3 I x := Tensor0SSpace.ofModel
    (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 3) 1)
      (Tensor0SSpace.toModel D)) with hD'_def
  have hLHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 Term).toSection x) D) w =
      Tensor0SSpace.eval D
        (Function.update (Matrix.vecTail w) 0 (Term x (w 0) (Matrix.vecTail w 0))) := by
    rw [show ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 Term).toSection x) D) =
        bilinearSlotInsertCLM (I := I) (M := M) 2 x (Term x) D from rfl]
    rw [termSlotFib_apply_eval (I := I) (M := M) 2 x (Term x) D w]
    rw [slotInsertEndoFib_apply_natural]
  have e1 : Tensor0SSpace.eval
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 bilinearSlotInsertionCoefficientReindexPermFour
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)))
          (Equiv.swap (0 : Fin 3) 1)).toSection x) D) w =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          rsDomDomCongr bilinearSlotInsertionCoefficientReindexPermFour
            ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x)) D') w := by
    have h1 : ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 bilinearSlotInsertionCoefficientReindexPermFour
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)))
          (Equiv.swap (0 : Fin 3) 1)).toSection x) D) =
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          rsDomDomCongr bilinearSlotInsertionCoefficientReindexPermFour
            ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x)) D') := by
      rw [reindexCoefficientInputSlots_toSection]
      rw [reindexCoefficientInputSlotsFiber_apply (I := I) 3 4 (Equiv.swap (0 : Fin 3) 1) x
        (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 bilinearSlotInsertionCoefficientReindexPermFour
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term))).toSection x) D]
      rw [← hD'_def]
      rw [rsDomDomCongrSection_toSection]
    exact congrArg (fun t : Tensor0SSpace 4 I x => Tensor0SSpace.eval t w) h1
  have e2 : Tensor0SSpace.eval
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        rsDomDomCongr bilinearSlotInsertionCoefficientReindexPermFour
          ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x)) D') w =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x) D')
        (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)) := by
    rw [rsDomDomCongr_apply_eval (I := I) (M := M)
      bilinearSlotInsertionCoefficientReindexPermFour
      ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x) D' w]
  have e3 : Tensor0SSpace.eval
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x) D')
      (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)) =
      Tensor0SSpace.eval
        (bilinearSlotInsertCLM (I := I) (M := M) 1 x (Term x)
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0))))
        (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i))) := by
    rw [show ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x) D') =
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 3 x).symm
          ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term).toSection x).comp
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D')) from rfl]
    rw [show (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)) =
        Fin.cons (w (bilinearSlotInsertionCoefficientReindexPermFour 0))
          (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i))) from by
      funext k
      refine Fin.cases rfl (fun j => rfl) k]
    have hkey := Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M) (n := 3)
      (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 3 x).symm
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term).toSection x).comp
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D')))
      (v0 := w (bilinearSlotInsertionCoefficientReindexPermFour 0))
      (vs := Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))
    rw [ContinuousLinearEquiv.apply_symm_apply] at hkey
    rw [← hkey]
    rfl
  have e4 : Tensor0SSpace.eval
      (bilinearSlotInsertCLM (I := I) (M := M) 1 x (Term x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0))))
      (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i))) =
      Tensor0SSpace.eval
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0)))
        (Function.update (Matrix.vecTail
          (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))) 0
          (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2)))) := by
    rw [termSlotFib_apply_eval (I := I) (M := M) 1 x (Term x)
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0)))
      (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))]
    rw [slotInsertEndoFib_apply_natural]
    rfl
  have e5 : Tensor0SSpace.eval
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0)))
      (Function.update (Matrix.vecTail (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i))))
        0
        (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2)))) =
      Tensor0SSpace.eval D'
        (Fin.cons (w (bilinearSlotInsertionCoefficientReindexPermFour 0))
          (Function.update (Matrix.vecTail
            (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))) 0
            (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2))))) :=
    Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M) (n := 2)
      (T := D') (v0 := w (bilinearSlotInsertionCoefficientReindexPermFour 0))
      (vs := Function.update (Matrix.vecTail
        (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))) 0
        (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2))))
  have e6 : Tensor0SSpace.eval D'
      (Fin.cons (w (bilinearSlotInsertionCoefficientReindexPermFour 0))
        (Function.update (Matrix.vecTail
          (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))) 0
          (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2))))) =
      Tensor0SSpace.eval D
        (Function.update (Matrix.vecTail w) 0 (Term x (w 0) (Matrix.vecTail w 0))) := by
    rw [hD'_def, Tensor0SSpace.eval_ofModel, ContinuousMultilinearMap.domDomCongr_apply,
      ← Tensor0SSpace.toModel_apply_tangent]
    congr 1
    funext k
    fin_cases k
    · change ((Term x) (w (bilinearSlotInsertionCoefficientReindexPermFour 1))) (w (bilinearSlotInsertionCoefficientReindexPermFour 2)) =
        Function.update (Matrix.vecTail w) 0
          (((Term x) (w 0)) (Matrix.vecTail w 0)) (0 : Fin 3)
      rw [Function.update_self, hτ1, hτ2]
      rfl
    · change w (bilinearSlotInsertionCoefficientReindexPermFour 0) =
        Function.update (Matrix.vecTail w) 0
          (((Term x) (w 0)) (Matrix.vecTail w 0)) (1 : Fin 3)
      rw [hτ0, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      rfl
    · change w (bilinearSlotInsertionCoefficientReindexPermFour 3) =
        Function.update (Matrix.vecTail w) 0
          (((Term x) (w 0)) (Matrix.vecTail w 0)) (2 : Fin 3)
      rw [hτ3, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      rfl
  rw [← Tensor0SSpace.eval_eq, ← Tensor0SSpace.eval_eq]
  rw [hLHS, e1, e2, e3, e4, e5, e6]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_bilinearSlotInsertionCoefficient_two_le
    (g₀ : SmoothRiemannianMetric I M)
    (A : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M =>
        TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)))
    (S : SmoothCcTensor g₀ 1 2)
    (hAS : bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 A = S)
    (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 j
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 A)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j S).toSection x) := by
  rw [bilinearSlotInsertionCoefficient_two_eq_reindex_slotExtend (I := I) (M := M) g₀ A]
  rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq
    (I := I) (M := M) g₀ 3 4
    (Equiv.swap (0 : Fin 3) 1) bilinearSlotInsertionCoefficientReindexPermFour
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 A)) j x]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
    (I := I) (M := M) g₀ 2 3
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 A) j x) ?_
  rw [pow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [bilinearSlotInsertionCoefficient_one_eq_reindex_slotExtend (I := I) (M := M) g₀ A]
  rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq
    (I := I) (M := M) g₀ 2 3
    (Equiv.swap (0 : Fin 2) 1) (finRotate 3).symm
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 A)) j x]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
    (I := I) (M := M) g₀ 1 2
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 A) j x) ?_
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg _)
  rw [hAS]

end Sobolev
end Analysis
end DifferentialGeometry

end
