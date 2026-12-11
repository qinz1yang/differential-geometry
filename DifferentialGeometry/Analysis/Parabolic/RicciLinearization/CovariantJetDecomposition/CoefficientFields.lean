module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.RiemannFixedFrameBicontraction
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

section NormedSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def linearizedRicciCovariantJetJointSmoothness (g₀ : SmoothRiemannianMetric I M) (r : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r 2) {δ δ' : ℝ} : Prop :=
  ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r 2 ℝ E)) ∞
    (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r 2 ℝ E)
      (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r 2 I z) p.1 ((Φ p.2).toSection p.1))
    ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ'))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem linearizedRicciCovariantJetJointSmoothness_zero (g₀ : SmoothRiemannianMetric I M) (r : ℕ)
    {δ δ' : ℝ} :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r
      (fun _ : ℝ => (0 : SmoothCcTensor g₀ r 2)) (δ := δ) (δ' := δ') := by
  rw [linearizedRicciCovariantJetJointSmoothness]
  have heq : (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r 2 ℝ E)
      (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r 2 I z) p.1
        (((fun _ : ℝ => (0 : SmoothCcTensor g₀ r 2)) p.2).toSection p.1)) =
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r 2 I z) p.1
          (0 : DifferentialGeometry.Geometry.TensorField.TensorRSSpace r 2 I p.1)) := by
    funext p
    refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r 2 ℝ E)
      (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r 2 I z) p.1 t) ?_
    rw [show ((0 : SmoothCcTensor g₀ r 2).toSection : ContMDiffSection I _ ∞ _) = 0 from rfl]
    rfl
  rw [heq]
  have hzero : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r 2 ℝ E)) ∞
      (Bundle.zeroSection (DifferentialGeometry.Geometry.TensorField.TensorRSModel r 2 ℝ E)
        (fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r 2 I z)) :=
    Bundle.contMDiff_zeroSection ℝ (fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r 2 I z)
  exact (hzero.comp contMDiff_fst).contMDiffOn

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem linearizedRicciCovariantJetJointSmoothness_add (g₀ : SmoothRiemannianMetric I M) (r : ℕ)
    (A B : ℝ → SmoothCcTensor g₀ r 2) {δ δ' : ℝ}
    (hA : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r A (δ := δ) (δ' := δ'))
    (hB : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r B (δ := δ) (δ' := δ')) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r
      (fun t => A t + B t) (δ := δ) (δ' := δ') := by
  have hadd := jointTotalSpaceRS_add (I := I) (r := r) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => (A p.2).toSection p.1)
    (fun p : M × ℝ => (B p.2).toSection p.1) hA hB
  refine hadd.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r 2 I z) p.1 t) ?_
  rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem linearizedRicciCovariantJetJointSmoothness_smul (g₀ : SmoothRiemannianMetric I M) (r : ℕ)
    (c : ℝ) (A : ℝ → SmoothCcTensor g₀ r 2) {δ δ' : ℝ}
    (hA : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r A (δ := δ) (δ' := δ')) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r
      (fun t => c • A t) (δ := δ) (δ' := δ') := by
  have hsmul := jointTotalSpaceRS_const_smul (I := I) (r := r) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) c
    (fun p : M × ℝ => (A p.2).toSection p.1) hA
  refine hsmul.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r 2 I z) p.1 t) ?_
  rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem linearizedRicciCovariantJetJointSmoothness_add_smul (g₀ : SmoothRiemannianMetric I M) (r : ℕ)
    (c : ℝ) (A B : ℝ → SmoothCcTensor g₀ r 2) {δ δ' : ℝ}
    (hA : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r A (δ := δ) (δ' := δ'))
    (hB : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r B (δ := δ) (δ' := δ')) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r
      (fun t => A t + c • B t) (δ := δ) (δ' := δ') :=
  linearizedRicciCovariantJetJointSmoothness_add (I := I) (M := M) g₀ r A (fun t => c • B t) hA
    (linearizedRicciCovariantJetJointSmoothness_smul (I := I) (M := M) g₀ r c B hB)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem linearizedRicciCovariantJetJointSmoothness_smul_add (g₀ : SmoothRiemannianMetric I M) (r : ℕ)
    (c : ℝ) (A B : ℝ → SmoothCcTensor g₀ r 2) {δ δ' : ℝ}
    (hA : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r A (δ := δ) (δ' := δ'))
    (hB : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r B (δ := δ) (δ' := δ')) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r
      (fun t => c • A t + B t) (δ := δ) (δ' := δ') :=
  linearizedRicciCovariantJetJointSmoothness_add (I := I) (M := M) g₀ r (fun t => c • A t) B
    (linearizedRicciCovariantJetJointSmoothness_smul (I := I) (M := M) g₀ r c A hA) hB

end NormedSpaceModel

section NormedTermFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def linearizedRicciOrderZeroBaseCoeff (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) : SmoothCcTensor g₀ 2 2 :=
  Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)

noncomputable def linearizedRicciFirstOrderFib (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
  (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
      Tensor.CovGrad.ConnectionDifference.raisedKoszulFib (I := I) g₀ g₁ x).comp
    (cometricDoubleTraceFib (I := I) g₁ 1 x)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem linearizedRicciFirstOrderFib_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x) :
    linearizedRicciFirstOrderFib (I := I) g₀ g₁ x D =
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          Tensor.CovGrad.ConnectionDifference.raisedKoszulFib (I := I) g₀ g₁ x)
        (cometricDoubleTraceFib (I := I) g₁ 1 x D) := by
  rw [linearizedRicciFirstOrderFib, ContinuousLinearMap.comp_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem linearizedRicciFirstOrderFib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I z) x
        (linearizedRicciFirstOrderFib (I := I) g₀ g₁ x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
      (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (φ := fun x : M => linearizedRicciFirstOrderFib (I := I) g₀ g₁ x)
  intro Y
  have hdt : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z) x
        (cometricDoubleTraceFib (I := I) g₁ 1 x (Y x))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_contMDiff (I := I) g₁ 1) Y.contMDiff
  have hkos : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
            Tensor.CovGrad.ConnectionDifference.raisedKoszulFib (I := I) g₀ g₁ x)
          (cometricDoubleTraceFib (I := I) g₁ 1 x (Y x)))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (Tensor.CovGrad.ConnectionDifference.raisedKoszulFib_contMDiff (I := I) g₀ g₁) hdt
  refine hkos.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x t) ?_
  rw [linearizedRicciFirstOrderFib, ContinuousLinearMap.comp_apply]

noncomputable def ricciFirstOrderKoszulCoeff (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 3 2 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I x from linearizedRicciFirstOrderFib (I := I) g₀ g₁ x)
      contMDiff_toFun := linearizedRicciFirstOrderFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] theorem ricciFirstOrderKoszulCoeff_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ g₁).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I x from linearizedRicciFirstOrderFib (I := I) g₀ g₁ x) :=
        rfl

def linearizedRicciFirstOrderBaseCoeff (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) : SmoothCcTensor g₀ 3 2 :=
  ricciFirstOrderKoszulCoeff (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)

def traceHessianSlotPerm : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3

noncomputable def domDomCongrFib (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x :=
  (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) 4 x).symm.toContinuousLinearMap.comp
    (((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
          traceHessianSlotPerm).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) 4 x).toContinuousLinearMap)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem domDomCongrFib_apply (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x) :
    domDomCongrFib (I := I) x D =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr traceHessianSlotPerm
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D)) := by
  rw [domDomCongrFib]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rfl

noncomputable def traceHessianFib (g₁ : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
  (cometricDoubleTraceFib (I := I) g₁ 2 x).comp (domDomCongrFib (I := I) x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem traceHessianFib_toModel (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (traceHessianFib (I := I) g₁ x D) =
      modelDoubleTrace (E := E) 2 (cometricLmodel (I := I) g₁ x)
        (ContinuousMultilinearMap.domDomCongr traceHessianSlotPerm
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D)) := by
  rw [traceHessianFib, ContinuousLinearMap.comp_apply, DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel,
    domDomCongrFib_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem domDomCongr_section_contMDiff {d : ℕ} (ρ : Equiv.Perm (Fin d))
    (Z : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x (Z x))) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
          (ContinuousMultilinearMap.domDomCongr ρ
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Z x))))) := by
  refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
    (fun x => (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr ρ
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Z x))) :
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x))).mpr ?_
  have hZcoord := (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
    (fun x => Z x)).mp hZ
  intro τ x₀
  refine (hZcoord (τ ∘ ρ) x₀).congr_of_eventuallyEq ?_
  filter_upwards [Filter.univ_mem] with x _
  rw [continuousMultilinearMap_basis_repr, continuousMultilinearMap_basis_repr]
  change (ContinuousMultilinearMap.domDomCongr ρ
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Z x)))
      (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((Bundle.Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x₀) x)
          ((Module.finBasis ℝ E) (τ j)))) = _
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem traceHessianFib_contMDiff (g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I z) x
        (traceHessianFib (I := I) g₁ x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
      (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (φ := fun x => traceHessianFib (I := I) g₁ x)
  intro Y
  have hYρ := domDomCongr_section_contMDiff (I := I) traceHessianSlotPerm (fun x => Y x) Y.contMDiff
  have hfield := ContMDiff.clm_bundle_apply (b := id)
    (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_contMDiff (I := I) g₁ 2) hYρ
  refine hfield.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x t) ?_
  rw [traceHessianFib, ContinuousLinearMap.comp_apply, domDomCongrFib_apply]

noncomputable def traceHessianCoeff (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 4 2 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x from traceHessianFib (I := I) g₁ x)
      contMDiff_toFun := traceHessianFib_contMDiff (I := I) g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] theorem traceHessianCoeff_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (traceHessianCoeff (I := I) (M := M) g₀ g₁).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x from traceHessianFib (I := I) g₁ x) := rfl

def linearizedRicciSecondOrderFieldLichnerowicz (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) : SmoothCcTensor g₀ 4 2 :=
  Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    - (1 / 2 : ℝ) • traceHessianCoeff (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma unitModel_eq_ccTensorBilin_local (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (b : M) (u w : TangentSpace I b) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 S b ![u, w] = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ S b u w := by
  rw [Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply (I := I) g₀ S b u w, Intrinsic.MetricRealization.Reconstruction.ccTensorModel]
  rw [show Mixed.ccTensorMultilinear (I := I) g₀ S b =
      (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from S.toSection b)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) b) from rfl]
  rw [Tensor.CovGrad.UnitModel.unitModel]
  refine congrArg _ ?_
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem traceHessianCoeff_apply_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 4)
    (x : M) (v : Fin 2 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 (traceHessianCoeff (I := I) (M := M) g₀ g₁) W)
          x v =
      ∑ k : Fin (Module.finrank ℝ E),
        ContinuousMultilinearMap.domDomCongr traceHessianSlotPerm
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
              ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I
                x from
                W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)))
            (Fin.cons (cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)))
              (Fin.cons ((Module.finBasis ℝ E) k) v)) := by
  rw [Tensor.CovGrad.UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
  rw [show ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        (traceHessianCoeff (I := I) (M := M) g₀ g₁).toSection x).comp
        (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
          W.toSection x)) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        (traceHessianCoeff (I := I) (M := M) g₀ g₁).toSection x)
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
          W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) from rfl]
  rw [traceHessianCoeff_toSection, traceHessianFib_toModel,
    DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply (E := E) 2 (cometricLmodel (I := I) g₁ x)]

omit [NeZero (Module.finrank ℝ E)] in
theorem cDualBasis_trace_basis_indep
    (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (F : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) :
    (∑ k : Fin (Module.finrank ℝ E), F (B.cDualBasis k) (B k)) =
      ∑ k : Fin (Module.finrank ℝ E),
        F ((Module.finBasis ℝ E).cDualBasis k) ((Module.finBasis ℝ E) k) := by
  have hrepr (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (ψ : E →L[ℝ] ℝ)
      (i : Fin (Module.finrank ℝ E)) : b.cDualBasis.repr ψ i = ψ (b i) := by
    have h := congrArg (fun φ : E →L[ℝ] ℝ => φ (b i)) (b.cDualBasis.sum_repr ψ)
    rw [sum_apply] at h
    simp only [smul_apply, smul_eq_mul, Module.Basis.cDualBasis_apply_self, mul_ite, mul_one,
      mul_zero] at h
    have h' : (∑ x : Fin (Module.finrank ℝ E),
        if x = i then (b.cDualBasis.repr ψ) x else 0) = (b.cDualBasis.repr ψ) i :=
      Fintype.sum_ite_eq' i _
    rw [h'] at h
    exact h
  have htrace (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) :
      (∑ k : Fin (Module.finrank ℝ E), F (b.cDualBasis k) (b k)) =
        LinearMap.trace ℝ (E →L[ℝ] ℝ) F := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.cDualBasis F, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    exact (hrepr b (F (b.cDualBasis i)) i).symm
  rw [htrace B, htrace (Module.finBasis ℝ E)]

end NormedTermFields




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition

end
