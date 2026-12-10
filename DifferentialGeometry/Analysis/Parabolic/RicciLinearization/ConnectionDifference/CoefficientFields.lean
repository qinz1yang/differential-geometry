module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.FibreOperators
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem slotPermCLM_field_contMDiff {d : ℕ} (ρ : Equiv.Perm (Fin d))
    (Z : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x (Z x))) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x
        (slotPermCLM (I := I) ρ x (Z x))) := by
  let Zsec : MultilinearSection ℝ E I (TangentSpace I) ∞ d := ⟨Z, hZ⟩
  refine (MultilinearSection.domDomCongr (IB := I) ∞ ρ Zsec).contMDiff.congr
    (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x t) ?_
  ext v
  rw [MultilinearSection.domDomCongr_apply, slotPermCLM_apply]
  change (Z x) (fun i => v (ρ i)) =
    Tensor0SSpace.eval
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr ρ
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Z x)))) v
  rw [Tensor0SSpace.eval_ofModel, ContinuousMultilinearMap.domDomCongr_apply,
    Tensor0SSpace.toModel_apply]
  simp only [tangentSpaceModelContinuousLinearEquiv_apply]

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem tensorProdWithCLM_field_contMDiff (m k : ℕ)
    (P : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace m I x)
    (Q : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace k I x)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel m ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel m ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace m I z) x (P x)))
    (hQ : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel k ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel k ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace k I z) x (Q x))) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + k) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + k) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + k) I z) x
        (tensorProdWithCLM (I := I) m k x (P x) (Q x))) := by
  intro x₀
  rw [Bundle.contMDiffAt_section_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + k) ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + k) I z)]
  have hP' := (Bundle.contMDiffAt_section_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel m ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace m I z) x₀).mp (hP x₀)
  have hQ' := (Bundle.contMDiffAt_section_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel k ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace k I z) x₀).mp (hQ x₀)
  have h_combine : ContMDiffAt I 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + k) ℝ E) ∞
      (fun x => Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) m k
        ((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel m ℝ E)
          (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace m I z) x₀ ⟨x, P x⟩).2)
        ((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel k ℝ E)
          (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace k I z) x₀ ⟨x, Q x⟩).2)) x₀ :=
    ((contMDiffAt_const (c := Bundle.continuousMultilinearMap.modelProductL
        (𝕜 := ℝ) (F := E) m k)).clm_apply hP').clm_apply hQ'
  refine h_combine.congr_of_eventuallyEq ?_
  have hbase := (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ x₀)
  filter_upwards [hbase] with x hx
  apply ContinuousMultilinearMap.ext
  intro v
  rw [Bundle.continuousMultilinearMap.modelProductL_apply,
    Bundle.continuousMultilinearMap.modelProduct_apply]
  set symmL := (trivializationAt E (TangentSpace I) x₀).symmL ℝ x with hsymmL
  change (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (P x))
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Q x)))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (symmL (v i))) = _
  rw [Bundle.continuousMultilinearMap.modelProduct_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem connContrCLM_field_contMDiff (m k : ℕ)
    (Bf : ∀ x : M, DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (k + 1) I x)
    (hBf : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 (k + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 (k + 1) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (k + 1) I z) x (Bf x)))
    (Df : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1) I x)
    (hDf : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1) I z) x (Df x))) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1 + k) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1 + k) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1 + k) I z) x
        (connContrCLM (I := I) m k x (Bf x) (Df x))) := by
  have hΨ : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 (m + 1 + k + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 (m + 1 + k + 1) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (m + 1 + k + 1) I z) x
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (m + 1 + k + 1) I x from
          (tensorProdWithCLM (I := I) (m + 1) (k + 1) x (Df x)).comp
            (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ]
                DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I x from Bf x))) := by
    apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
      (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
      (V₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z)
      (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1 + k + 1) ℝ E)
      (V₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1 + k + 1) I z)
      (φ := fun x : M =>
        (tensorProdWithCLM (I := I) (m + 1) (k + 1) x (Df x)).comp
          (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I x from Bf x))
    intro om
    have hBom : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (k + 1) ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (k + 1) ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I z) x
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I x from Bf x) (om x))) :=
      ContMDiff.clm_bundle_apply (b := id) hBf om.contMDiff
    have hprod := tensorProdWithCLM_field_contMDiff (I := I) (m + 1) (k + 1)
      (fun x => Df x)
      (fun x => (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I x from Bf x) (om x))
      hDf hBom
    refine hprod.congr (fun x => ?_)
    exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1 + k + 1) ℝ E)
      (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1 + k + 1) I z) x t) rfl
  have hTr := contractTraceField_contMDiff (I := I) 0 (m + 1 + k)
    (fun x : M =>
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (m + 1 + k + 1) I x from
        (tensorProdWithCLM (I := I) (m + 1) (k + 1) x (Df x)).comp
          (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I x from Bf x)))
    hΨ
  have hEval := ContMDiff.clm_bundle_apply (b := id) hTr
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M)).contMDiff
  refine hEval.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1 + k) ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1 + k) I z) x t) rfl

set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder1CLM_field_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) x (Z x))) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) x
        (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
          ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) (Z x))) := by
  have hAsm := (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection.contMDiff
  have hpre102 := slotPermCLM_field_contMDiff (I := I) permutationFinThreeSwapZeroOne Z hZ
  have hpre120 := slotPermCLM_field_contMDiff (I := I) permutationFinThreeCycleZeroOneTwo Z hZ
  have h₁ := slotPermCLM_field_contMDiff (I := I) permutationFinFourCycleOneThreeTwo _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) permutationFinThreeSwapZeroOne x (Z x)) hpre102)
  have h₂ := slotPermCLM_field_contMDiff (I := I) permutationFinFourSwapOneTwo _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) permutationFinThreeCycleZeroOneTwo x (Z x)) hpre120)
  have h₃ := slotPermCLM_field_contMDiff (I := I) permutationFinFourSwapBlocks _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => Z x) hZ)
  have h₄ := slotPermCLM_field_contMDiff (I := I) permutationFinFourCycleZeroOneThreeTwo _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) permutationFinThreeSwapZeroOne x (Z x)) hpre102)
  have h₅ := slotPermCLM_field_contMDiff (I := I) permutationFinFourCycleZeroOneTwo _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) permutationFinThreeCycleZeroOneTwo x (Z x)) hpre120)
  have hsum := ((((h₁.add_section h₂).add_section h₃).add_section h₄).add_section h₅).neg_section
  refine hsum.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) x t) rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem linearizedRicciConnectionDifferenceOrder0CLM_field_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x (Z x))) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) x
        (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
          ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
              (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) (Z x))) := by
  have hAsm := (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection.contMDiff
  have hDAsm := (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection.contMDiff
  have hZswap := slotPermCLM_field_contMDiff (I := I) permutationFinTwoSwapZeroOne Z hZ
  have hinnJ := connContrCLM_field_contMDiff (I := I) 1 1
    (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
    (fun x => Z x) hZ
  have hinnJ' := connContrCLM_field_contMDiff (I := I) 1 1
    (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
    (fun x => slotPermCLM (I := I) permutationFinTwoSwapZeroOne x (Z x)) hZswap
  have hu₃ := slotPermCLM_field_contMDiff (I := I) permutationFinFourCycleZeroThreeOneTwo _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) permutationFinThreeSwapZeroOne x
        (connContrCLM (I := I) 1 1 x ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) (Z x)))
      (slotPermCLM_field_contMDiff (I := I) permutationFinThreeSwapZeroOne _ hinnJ))
  have hu₄ := slotPermCLM_field_contMDiff (I := I) permutationFinFourSwapBlocks _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) permutationFinThreeSwapZeroOne x
        (connContrCLM (I := I) 1 1 x ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          (slotPermCLM (I := I) permutationFinTwoSwapZeroOne x (Z x))))
      (slotPermCLM_field_contMDiff (I := I) permutationFinThreeSwapZeroOne _ hinnJ'))
  have hu₅ := slotPermCLM_field_contMDiff (I := I) permutationFinFourCycleZeroThreeTwo _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) permutationFinThreeCycleZeroOneTwo x
        (connContrCLM (I := I) 1 1 x ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) (Z x)))
      (slotPermCLM_field_contMDiff (I := I) permutationFinThreeCycleZeroOneTwo _ hinnJ))
  have hu₆ := slotPermCLM_field_contMDiff (I := I) permutationFinFourCycleZeroOneThreeTwo _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => connContrCLM (I := I) 1 1 x ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
        (slotPermCLM (I := I) permutationFinTwoSwapZeroOne x (Z x)))
      hinnJ')
  have hu₇ := slotPermCLM_field_contMDiff (I := I) permutationFinFourCycleZeroOneTwo _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => connContrCLM (I := I) 1 1 x
        ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) (Z x))
      hinnJ)
  have hu₈ := slotPermCLM_field_contMDiff (I := I) permutationFinFourSwapZeroTwo _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) permutationFinThreeCycleZeroOneTwo x
        (connContrCLM (I := I) 1 1 x ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          (slotPermCLM (I := I) permutationFinTwoSwapZeroOne x (Z x))))
      (slotPermCLM_field_contMDiff (I := I) permutationFinThreeCycleZeroOneTwo _ hinnJ'))
  have hu₁ := slotPermCLM_field_contMDiff (I := I) permutationFinFourCycleZeroThreeTwoOne _
    (connContrCLM_field_contMDiff (I := I) 1 2
      (fun x => (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
        (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) hDAsm
      (fun x => Z x) hZ)
  have hu₂ := slotPermCLM_field_contMDiff (I := I) permutationFinFourCycleZeroTwoOne _
    (connContrCLM_field_contMDiff (I := I) 1 2
      (fun x => (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
        (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) hDAsm
      (fun x => slotPermCLM (I := I) permutationFinTwoSwapZeroOne x (Z x)) hZswap)
  have hsum := (((((((hu₃.add_section hu₄).add_section hu₅).add_section
    hu₆).add_section hu₇).add_section hu₈).sub_section hu₁).sub_section hu₂)
  refine hsum.congr (fun x => ?_)
  apply TotalSpace.mk_inj.mpr
  rw [linearizedRicciConnectionDifferenceOrder0CLM]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem ricciCometricFourTraceCLM_field_contMDiff (g₁ : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) x (Z x))) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x
        (ricciCometricFourTraceCLM (I := I) g₁ x (Z x))) := by
  have ha := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g₁ 2)
    (slotPermCLM_field_contMDiff (I := I) permutationFinFourCycleOneTwoThree Z hZ)
  have hb := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g₁ 2)
    (slotPermCLM_field_contMDiff (I := I) permutationFinFourSwapOneThree Z hZ)
  have hc := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g₁ 2) hZ
  have hd := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g₁ 2)
    (slotPermCLM_field_contMDiff (I := I) permutationFinFourSwapBlocks Z hZ)
  have hcomb := (((ha.add_section hb).sub_section hc).sub_section hd).const_smul_section
    (a := ((1 : ℝ) / 2))
  refine hcomb.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x t) rfl

noncomputable def linearizedRicciConnectionDifferenceOrder1CometricTracedCLM
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
  (ricciCometricFourTraceCLM (I := I) g₁ x).comp
    (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
      ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x))

noncomputable def linearizedRicciConnectionDifferenceOrder0CometricTracedCLM
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
  (ricciCometricFourTraceCLM (I := I) g₁ x).comp
    (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
      ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
      ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
@[simp] theorem linearizedRicciConnectionDifferenceOrder0CometricTracedCLM_apply
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x) :
    linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x D =
      ricciCometricFourTraceCLM (I := I) g₁ x
        (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
          ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D) := by
  rw [linearizedRicciConnectionDifferenceOrder0CometricTracedCLM, ContinuousLinearMap.comp_apply]

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem linearizedRicciConnectionDifferenceOrder1CometricTracedCLM_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I z) x
        (linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
    (V₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (V₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z)
    (φ := fun x : M => linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x)
  intro Y
  have hE1 := linearizedRicciConnectionDifferenceOrder1CLM_field_contMDiff (I := I) g₀ g₁
    (fun x => Y x) Y.contMDiff
  have hCK := ricciCometricFourTraceCLM_field_contMDiff (I := I) g₁
    (fun x => linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
      ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) (Y x)) hE1
  refine hCK.congr (fun x => ?_)
  apply TotalSpace.mk_inj.mpr
  rw [linearizedRicciConnectionDifferenceOrder1CometricTracedCLM,
    ContinuousLinearMap.comp_apply]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem linearizedRicciConnectionDifferenceOrder0CometricTracedCLM_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I z) x
        (linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (V₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (V₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z)
    (φ := fun x : M => linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x)
  intro Y
  let Z : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x :=
    fun x => linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
      ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
      ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
          (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) (Y x)
  have hE0 : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) x (Z x)) :=
    linearizedRicciConnectionDifferenceOrder0CLM_field_contMDiff (I := I) g₀ g₁
      (fun x => Y x) Y.contMDiff
  have hCK := ricciCometricFourTraceCLM_field_contMDiff (I := I) g₁ Z hE0
  refine hCK.congr (fun x => ?_)
  apply TotalSpace.mk_inj.mpr
  rw [linearizedRicciConnectionDifferenceOrder0CometricTracedCLM]
  rw [ContinuousLinearMap.comp_apply]

noncomputable def linearizedRicciConnectionDifferenceOrder1CoeffField
    (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 3 2 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I x from
          linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x)
      contMDiff_toFun := linearizedRicciConnectionDifferenceOrder1CometricTracedCLM_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

noncomputable def linearizedRicciConnectionDifferenceOrder0CoeffField
    (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I x from
          linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x)
      contMDiff_toFun := linearizedRicciConnectionDifferenceOrder0CometricTracedCLM_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] theorem linearizedRicciConnectionDifferenceOrder1CoeffField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀ g₁).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I x from
        linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
@[simp] theorem linearizedRicciConnectionDifferenceOrder0CoeffField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I x from
        linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x) := rfl

def linearizedRicciConnectionDifferenceOrder1Coeff (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) : SmoothCcTensor g₀ 3 2 :=
  linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)

def linearizedRicciConnectionDifferenceOrder0Coeff (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) : SmoothCcTensor g₀ 2 2 :=
  linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
@[simp] theorem linearizedRicciConnectionDifferenceOrder0Coeff_toSection
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀
      (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (s : ℝ) (x : M) :
    (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I x from
        linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x) := rfl




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference
