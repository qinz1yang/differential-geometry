module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.RicciContractionKernel
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Variation.Koszul
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Nabla0SFunAgreement

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E


def koszulCovGradRaw (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) :
    SmoothCcTensor g₀ 0 3 :=
  (1 / 2 : ℝ) •
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 2)
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S)
        + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3)
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S)
        - Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma unitModel_covGrad_eq_totalNabla
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2) (x : M)
    (v : Fin 3 → TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 3 (CovariantGradient.covGrad (I := I) (M := M) g 0 2 S) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) =
      Tensor0SSpace.toModel
        (TensorNabla.Iterated.totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
          2 (leviCivitaConnection (I := I) g)
          (Coordinates.Field.TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) S.toSection) x)
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) := by
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let m : Fin 3 → E := fun i => e (v i)
  let v0 : TangentSpace I x := v 0
  have hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E))
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) y (S.toSection y)) x :=
    (S.toSection.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hunit : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E))
      (fun y : M => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
        (E := fun z : M => Tensor0SSpace 0 I z) y
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x :=
    ((DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M)).contMDiff x).mdifferentiableAt (by simp)
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    ⟨smoothExtensionTangent (I := I) x v0,
      smoothExtensionTangent_contMDiff (I := I) x v0⟩
  have hXx : X x = v0 := smoothExtensionTangent_eq (I := I) x v0
  have hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (X y)) x :=
    (X.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hsplit :=
    DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.tensorRSCovariantDerivative_apply_of_mdifferentiableAt
      (I := I) (M := M) 0 2 (leviCivitaConnection (I := I) g) (fun y => S.toSection y)
      (fun y => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)
      X hτ hunit hV
  rw [hXx] at hsplit
  rw [show DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0
        (leviCivitaConnection (I := I) g) (fun y => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) x v0 = 0 from
      DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.tensor0SCovariantDerivative_unitZero_eq_zero
        (I := I) (M := M) (leviCivitaConnection (I := I) g) x v0] at hsplit
  rw [map_zero, sub_zero] at hsplit
  rw [Tensor.CovGrad.UnitModel.unitModel, CovariantGradient.covGrad_toSection_apply_eval (I := I) (M := M) g 0 2 S x
    (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) m]
  rw [show Matrix.vecTail m = fun i => e (Fin.tail v i) by
    funext i
    rfl]
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 2
          (leviCivitaConnection (I := I) g) (fun y => S.toSection y) x v0)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
      (fun i => e (Fin.tail v i)) =
    Tensor0SSpace.toModel
      (TensorNabla.Iterated.totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        2 (leviCivitaConnection (I := I) g)
        (Coordinates.Field.TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) S.toSection) x)
      (fun i => e (v i))
  rw [hsplit]
  rw [Tensor0SSpace.toModel_apply_tangent]
  conv_rhs => rw [Tensor0SSpace.toModel_apply_tangent]
  rw [show v = Fin.cons v0 (Fin.tail v) by
    change v = Fin.cons (v 0) (Fin.tail v)
    exact (Fin.cons_self_tail v).symm]
  conv_rhs =>
    rw [Tensor0SSpace.eval_eq]
    rw [show v0 = X x from hXx.symm]
    rw [TensorNabla.Iterated.totalNabla0SFun_apply_section (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) 2 (leviCivitaConnection (I := I) g) X
      (Coordinates.Field.TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) S.toSection) x (Fin.tail v)]
  have hnabla :=
    DifferentialGeometry.Geometry.Connection.nabla0SFun_eq_tensor0SCovariantDerivative
      (I := I) (g := g) (s := 2) (X := X)
      (α := Coordinates.Field.TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) S.toSection) (x := x)
  rw [hnabla]
  have hunitOne : ∀ y : M,
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y =
        Coordinates.Field.Tensor0SField.one0 (𝕜 := ℝ) (E := E) (H := H)
          (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) y := fun y => rfl
  simp only [hunitOne, hXx, Tensor0SSpace.eval_eq, Coordinates.Field.TensorRSField.rs0_apply]
  simp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma unitModel_covGrad_eq_totalNabla_model
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2) (x : M)
    (m : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 3 (CovariantGradient.covGrad (I := I) (M := M) g 0 2 S) x m =
      Tensor0SSpace.toModel
        (TensorNabla.Iterated.totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
          2 (leviCivitaConnection (I := I) g)
          (Coordinates.Field.TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) S.toSection) x) m := by
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let v : Fin 3 → TangentSpace I x := fun i => e.symm (m i)
  have hv : (fun i => e (v i)) = m := by
    funext i
    exact e.apply_symm_apply (m i)
  rw [← hv]
  exact unitModel_covGrad_eq_totalNabla (I := I) (M := M) g S x v

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma palatiniKRaw_unitModel (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (a b c : E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x ![c, a, b] =
      (1 / 2 : ℝ) *
        (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x ![b, a, c]
          + Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x ![a, b, c]
          - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x ![c, b, a]) := by
  classical
  set W : SmoothCcTensor g₀ 0 3 := CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S with hW
  have hperm : ∀ (σ : Equiv.Perm (Fin 3)) (m : Fin 3 → E),
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ W) x m =
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 W x (fun i => m (σ i)) := by
    intro σ m
    rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel (I := I) g₀ σ W x,
      ContinuousMultilinearMap.domDomCongr_apply]
  have hlin : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
    ![c, a, b] =
      (1 / 2 : ℝ) *
        (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
              (Equiv.swap (0 : Fin 3) 2) W) x ![c, a, b]
          + Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3) W) x
              ![c, a, b]
          - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
              (Equiv.swap (1 : Fin 3) 2) W) x ![c, a, b]) := by
    simp only [koszulCovGradRaw, Tensor.CovGrad.UnitModel.unitModel, SmoothCcTensor.toSection_smul,
      SmoothCcTensor.toSection_add,
      SmoothCcTensor.toSection_sub, ContMDiffSection.coe_smul, ContMDiffSection.coe_add,
      ContMDiffSection.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    rfl
  rw [hlin, hperm, hperm, hperm]
  have e1 : (fun i => (![c, a, b] : Fin 3 → E) ((Equiv.swap (0 : Fin 3) 2) i)) =
      ![b, a, c] := by
    funext i
    fin_cases i <;> rfl
  have e2 : (fun i => (![c, a, b] : Fin 3 → E) ((finRotate 3) i)) =
      ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  have e3 : (fun i => (![c, a, b] : Fin 3 → E) ((Equiv.swap (1 : Fin 3) 2) i)) =
      ![c, b, a] := by
    funext i
    fin_cases i <;> rfl
  rw [e1, e2, e3]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma palatiniKRaw_unitModel_eq_linearizedKoszul (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (x : M) (a b c : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
          tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b] =
      linearizedKoszulCovec (I := I) g₀ S x a b c := by
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let R := DifferentialGeometry.Geometry.Connection.koszulCovGradRaw (I := I) (M := M) g₀
    (Coordinates.Field.TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) S.toSection) x
  have hOldK :
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
          (koszulCovGradRaw (I := I) (M := M) g₀ S) x ![e c, e a, e b] =
        R ![c, a, b] := by
    rw [palatiniKRaw_unitModel (I := I) (M := M) g₀ S x (e a) (e b) (e c),
      DifferentialGeometry.Geometry.Connection.koszulCovGradRaw_apply (I := I) (M := M)
        g₀ (Coordinates.Field.TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) S.toSection) x a b c]
    rw [unitModel_covGrad_eq_totalNabla_model (I := I) (M := M) g₀ S x ![e b, e a, e c],
      unitModel_covGrad_eq_totalNabla_model (I := I) (M := M) g₀ S x ![e a, e b, e c],
      unitModel_covGrad_eq_totalNabla_model (I := I) (M := M) g₀ S x ![e c, e b, e a]]
    rfl
  have hOldC :
      linearizedKoszulCovec (I := I) g₀ S x a b c = R ![c, a, b] := by
    rw [linearizedKoszulCovec_apply (I := I) g₀ S x a b c]
    change (1 / 2 : ℝ) *
        (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x ![e b, e a, e c] +
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x ![e a, e b, e c] -
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x ![e c, e b, e a]) =
      R ![c, a, b]
    rw [unitModel_covGrad_eq_totalNabla_model (I := I) (M := M) g₀ S x ![e b, e a, e c],
      unitModel_covGrad_eq_totalNabla_model (I := I) (M := M) g₀ S x ![e a, e b, e c],
      unitModel_covGrad_eq_totalNabla_model (I := I) (M := M) g₀ S x ![e c, e b, e a]]
    rw [DifferentialGeometry.Geometry.Connection.koszulCovGradRaw_apply (I := I) (M := M)
      g₀ (Coordinates.Field.TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) S.toSection) x a b c]
    rfl
  have hGCR :
      DifferentialGeometry.Geometry.Connection.linearizedKoszulCovec (I := I) (M := M)
          g₀ (Coordinates.Field.TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) S.toSection) x a b c =
        R ![c, a, b] := by
    rw [DifferentialGeometry.Geometry.Connection.linearizedKoszulCovec_apply,
      DifferentialGeometry.Geometry.Connection.koszulCovGradRaw_apply]
  calc
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
          (koszulCovGradRaw (I := I) (M := M) g₀ S) x ![e c, e a, e b] = R ![c, a, b] := hOldK
    _ = DifferentialGeometry.Geometry.Connection.linearizedKoszulCovec (I := I) (M := M)
          g₀ (Coordinates.Field.TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) S.toSection) x a b c :=
        DifferentialGeometry.Geometry.Connection.koszulCovariantDerivative_eq_linearizedKoszulCovec
          (I := I) (M := M) (g := g₀)
          (S := Coordinates.Field.TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) S.toSection) x a b c
    _ = linearizedKoszulCovec (I := I) g₀ S x a b c := hGCR.trans hOldC.symm

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma palatiniInner_sharpKoszul_left (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (x : M) (a b z : TangentSpace I x) :
    g₁.inner x (ResidualCoefficient.sharpRaisedKoszulVec (I := I) g₀ g₁ S x a b) z =
      linearizedKoszulCovec (I := I) g₀ S x a b z := by
  rw [ResidualCoefficient.sharpRaisedKoszulVec]
  exact DifferentialGeometry.Geometry.Metric.inner_metricSharp (I := I) g₁ x
    (linearizedKoszulCovec (I := I) g₀ S x a b) z

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma palatiniInner_sharpKoszul_right (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (x : M) (a b z : TangentSpace I x) :
    g₁.inner x z (ResidualCoefficient.sharpRaisedKoszulVec (I := I) g₀ g₁ S x a b) =
      linearizedKoszulCovec (I := I) g₀ S x a b z := by
  rw [ResidualCoefficient.sharpRaisedKoszulVec]
  exact DifferentialGeometry.Geometry.Metric.inner_metricSharp_right (I := I) g₁ x
    (linearizedKoszulCovec (I := I) g₀ S x a b) z

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniSlotExtendIter_three_toModel (g₀ : SmoothRiemannianMetric I M)
    (X : SmoothCcTensor g₀ 0 3) (x : M) (D : Tensor0SSpace 3 I x)
    (u : Fin 6 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 6 I x from
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 X).toSection x) D) u =
      Tensor0SSpace.toModel D ![u 0, u 1, u 2] *
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 X x (fun k : Fin 3 => u (Fin.natAdd 3 k)) := by
  let v : Fin 6 → TangentSpace I x :=
    fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u i)
  have h := TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.slotExtendIter_three_toModel (I := I) (M := M) g₀ X x D v
  simpa only [v, tangentSpaceModelContinuousLinearEquiv_symm_apply] using h

def sharpGradKoszulPermutationOne : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![3, 4, 0, 1, 5, 2] : Fin 6 → Fin 6) i,
   fun i => (![2, 3, 5, 0, 1, 4] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

def sharpGradKoszulPermutationTwo : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![0, 4, 3, 1, 5, 2] : Fin 6 → Fin 6) i,
   fun i => (![0, 3, 5, 2, 1, 4] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

def sharpGradKoszulPermutationThree : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![3, 2, 0, 1, 5, 4] : Fin 6 → Fin 6) i,
   fun i => (![2, 3, 1, 0, 5, 4] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

def sharpGradKoszulPermutationFour : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![0, 2, 3, 1, 5, 4] : Fin 6 → Fin 6) i,
   fun i => (![0, 3, 1, 2, 5, 4] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniSGKMvWeight_unitModel_gen (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 6)) (P S : SmoothCcTensor g₀ 0 2) (x : M) (m : Fin 4 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
          (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ S))
              (Tensor.koszulCovecCc (I := I) g₀ P)))) x m =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.koszulCovecCc (I := I) g₀ P) x
            ![((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)) m) :
                  Fin 6 → E) (σ 0)),
              ((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)) m) :
                  Fin 6 → E) (σ 1)),
              ((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)) m) :
                  Fin 6 → E) (σ 2))] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)) m) :
                  Fin 6 → E) (σ 3)),
              ((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)) m) :
                  Fin 6 → E) (σ 4)),
              ((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)) m) :
                  Fin 6 → E) (σ 5))] := by
  classical
  set κ3 : SmoothCcTensor g₀ 0 3 := koszulCovGradRaw (I := I) (M := M) g₀ S with hκ3_def
  set Cval : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (Tensor.koszulCovecCc (I := I) g₀ P).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) with hCval_def
  set Y : Tensor0SSpace 6 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
          (Tensor.koszulCovecCc (I := I) g₀ P))).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) with hY_def
  have hYval : ∀ w : Fin 6 → E,
      Tensor0SSpace.toModel Y w =
        Tensor0SSpace.toModel Cval ![w (σ 0), w (σ 1), w (σ 2)] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 κ3 x
            ![w (σ 3), w (σ 4), w (σ 5)] := by
    intro w
    rw [hY_def]
    rw [show ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
            (Tensor.koszulCovecCc (I := I) g₀ P))).toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
          tensorRSDomDomCongr σ
            ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
              (Tensor.koszulCovecCc (I := I) g₀ P)).toSection x))
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) from by
      rw [Tensor.rsDomDomCongrSection_toSection]]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) σ
      ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
        (Tensor.koszulCovecCc (I := I) g₀ P)).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [show ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
          (Tensor.koszulCovecCc (I := I) g₀ P)).toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 6 I x from
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3).toSection x) Cval) from by
      rw [OperatorField.operatorFieldComposition_toSection]
      rfl]
    rw [palatiniSlotExtendIter_three_toModel (I := I) (M := M) g₀ κ3 x Cval (fun i => w (σ i))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · rw [show Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 κ3 x
          (fun k : Fin 3 => (fun i => w (σ i)) (Fin.natAdd 3 k)) =
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 κ3 x
            ![w (σ 3), w (σ 4), w (σ 5)] from by
        refine congrArg _ ?_
        funext k
        fin_cases k <;> rfl]
  rw [show Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
        (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
            (Tensor.koszulCovecCc (I := I) g₀ P)))) x =
      Tensor0SSpace.toModel (cometricDoubleTraceFib (I := I) g₁ 4 x Y) from by
    rw [Tensor.CovGrad.UnitModel.unitModel, hY_def]
    rw [OperatorField.operatorFieldComposition_toSection]
    rfl]
  rw [DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel (I := I) g₁ 4 x Y]
  rw [DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply (E := E) 4 (cometricLmodel (I := I) g₁ x)]
  rw [DifferentialGeometry.Geometry.Metric.Contraction.cometric_dualTrace_eq_orthoFrame_diag (I := I) g₁ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel Y) m]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hYval]
  rfl

def sharpGradKoszulWeightedTerm (g₀ g₁ : SmoothRiemannianMetric I M) (σ : Equiv.Perm (Fin 6))
    (P S : SmoothCcTensor g₀ 0 2) : SmoothCcTensor g₀ 0 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)
    (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ S))
        (Tensor.koszulCovecCc (I := I) g₀ P)))

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma palatiniSGKWeights_unitModel_eq_kernel (g₀ g₁ : SmoothRiemannianMetric I M)
    (P S : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (x : M) (p q v0 v1 : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S)) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q] =
      ResidualCoefficient.sharpGradKoszulKernelBilin (I := I) g₀ g₁ S x p q v0 v1 := by
  classical
  have hM1 : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S) x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q] =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x v0] := by
    rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
          (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationOne
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ S))
              (Tensor.koszulCovecCc (I := I) g₀ P))) from rfl]
    rw [palatiniSGKMvWeight_unitModel_gen (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q]]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
  have hM2 : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q] =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x v1] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x v0] := by
    rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
          (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationTwo
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ S))
              (Tensor.koszulCovecCc (I := I) g₀ P))) from rfl]
    rw [palatiniSGKMvWeight_unitModel_gen (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q]]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
  have hM3 : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S) x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q] =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x p] := by
    rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
          (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationThree
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ S))
              (Tensor.koszulCovecCc (I := I) g₀ P))) from rfl]
    rw [palatiniSGKMvWeight_unitModel_gen (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q]]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
  have hM4 : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S) x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q] =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x p] := by
    rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
          (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationFour
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ S))
              (Tensor.koszulCovecCc (I := I) g₀ P))) from rfl]
    rw [palatiniSGKMvWeight_unitModel_gen (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q]]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
  have hT1 : g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p
      (ResidualCoefficient.sharpRaisedKoszulVec (I := I) g₀ g₁ S x q v0)) v1 =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x v0] := by
    conv_lhs => rw [smoothOrthoFrame_parseval_expand (I := I) (M := M) g₁ x
      (ResidualCoefficient.sharpRaisedKoszulVec (I := I) g₀ g₁ S x q v0)]
    rw [map_sum, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, map_smul, smul_apply, smul_eq_mul]
    rw [palatiniInner_sharpKoszul_right (I := I) (M := M) g₀ g₁ S x q v0
      (smoothOrthoFrame (I := I) g₁ x e x)]
    rw [TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.koszulCovecCc_unitModel_eq_connectionDifference_g1_inner (I := I) (M := M) g₀ g₁ P htie x p
      (smoothOrthoFrame (I := I) g₁ x e x) v1]
    rw [palatiniKRaw_unitModel_eq_linearizedKoszul (I := I) (M := M) g₀ S x q v0
      (smoothOrthoFrame (I := I) g₁ x e x)]
    ring
  have hT2 : g₁.inner x (ResidualCoefficient.sharpRaisedKoszulVec (I := I) g₀ g₁ S x q v0)
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v1) =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x v1] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x v0] := by
    conv_lhs => rw [smoothOrthoFrame_parseval_expand (I := I) (M := M) g₁ x
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v1)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul]
    rw [palatiniInner_sharpKoszul_left (I := I) (M := M) g₀ g₁ S x q v0
      (smoothOrthoFrame (I := I) g₁ x e x)]
    rw [g₁.symm x (smoothOrthoFrame (I := I) g₁ x e x)
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v1)]
    rw [← TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.koszulCovecCc_unitModel_eq_connectionDifference_g1_inner (I := I) (M := M) g₀ g₁ P htie x p v1
      (smoothOrthoFrame (I := I) g₁ x e x)]
    rw [← palatiniKRaw_unitModel_eq_linearizedKoszul (I := I) (M := M) g₀ S x q v0
      (smoothOrthoFrame (I := I) g₁ x e x)]
  have hT3 : g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v0
      (ResidualCoefficient.sharpRaisedKoszulVec (I := I) g₀ g₁ S x q p)) v1 =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x p] := by
    conv_lhs => rw [smoothOrthoFrame_parseval_expand (I := I) (M := M) g₁ x
      (ResidualCoefficient.sharpRaisedKoszulVec (I := I) g₀ g₁ S x q p)]
    rw [map_sum, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, map_smul, smul_apply, smul_eq_mul]
    rw [palatiniInner_sharpKoszul_right (I := I) (M := M) g₀ g₁ S x q p
      (smoothOrthoFrame (I := I) g₁ x e x)]
    rw [TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.koszulCovecCc_unitModel_eq_connectionDifference_g1_inner (I := I) (M := M) g₀ g₁ P htie x v0
      (smoothOrthoFrame (I := I) g₁ x e x) v1]
    rw [palatiniKRaw_unitModel_eq_linearizedKoszul (I := I) (M := M) g₀ S x q p
      (smoothOrthoFrame (I := I) g₁ x e x)]
    ring
  have hT4 : g₁.inner x (ResidualCoefficient.sharpRaisedKoszulVec (I := I) g₀ g₁ S x q p)
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v0 v1) =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x p] := by
    conv_lhs => rw [smoothOrthoFrame_parseval_expand (I := I) (M := M) g₁ x
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v0 v1)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul]
    rw [palatiniInner_sharpKoszul_left (I := I) (M := M) g₀ g₁ S x q p
      (smoothOrthoFrame (I := I) g₁ x e x)]
    rw [g₁.symm x (smoothOrthoFrame (I := I) g₁ x e x)
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v0 v1)]
    rw [← TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.koszulCovecCc_unitModel_eq_connectionDifference_g1_inner (I := I) (M := M) g₀ g₁ P htie x v0 v1
      (smoothOrthoFrame (I := I) g₁ x e x)]
    rw [← palatiniKRaw_unitModel_eq_linearizedKoszul (I := I) (M := M) g₀ S x q p
      (smoothOrthoFrame (I := I) g₁ x e x)]
  rw [Tensor.CovGrad.unitModel_sub (I := I) (M := M) g₀ 4 _ _ x,
    Tensor.CovGrad.unitModel_add (I := I) (M := M) g₀ 4 _ _ x,
    Tensor.CovGrad.unitModel_add (I := I) (M := M) g₀ 4 _ _ x,
    sub_apply, add_apply, add_apply]
  rw [hM1, hM2, hM3, hM4]
  rw [ResidualCoefficient.sharpGradKoszulKernelBilin_apply (I := I) g₀ g₁ S x p q v0 v1]
  rw [hT1, hT2, hT3, hT4]

omit [SigmaCompactSpace M] [I.Boundaryless] in
lemma ricciCovariantTermSharpGradKoszulResidualField_eq_decomposition (g₀ g₁ : SmoothRiemannianMetric I M)
    (P S : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w) :
    ResidualCoefficient.ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁ S =
      (2 : ℝ) •
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S)))) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  beta_reduce
  have hRHSsmul : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (((2 : ℝ) •
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S))))).toSection
                    x)) D) =
      (2 : ℝ) • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S))))).toSection
                    x) D) := by
    rw [show ((((2 : ℝ) •
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S))))).toSection
                    x)) =
        (2 : ℝ) •
          ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
            (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
                    sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
                  (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
                    sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S))))).toSection
                      x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rfl
  rw [hRHSsmul, Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rw [palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀ g₁
    ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S)) x D v]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ResidualCoefficient.ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁ S).toSection x) D) =
      ResidualCoefficient.sharpGradKoszulBiContrFib (I := I) g₀ g₁ S x D from rfl]
  rw [show ResidualCoefficient.sharpGradKoszulBiContrFib (I := I) g₀ g₁ S x =
      ResidualCoefficient.sharpGradKoszulBiContrFibFixedFrame (I := I) g₀ g₁ S
        (smoothOrthoFrame (I := I) g₁ x) x from rfl]
  rw [ResidualCoefficient.sharpGradKoszulBiContrFibFixedFrame_toModel (I := I) g₀ g₁ S
    (smoothOrthoFrame (I := I) g₁ x) x D v]
  change (2 * ∑ a, ∑ b,
      Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x b x)] *
        ResidualCoefficient.sharpGradKoszulKernelBilin (I := I) g₀ g₁ S x
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))) = _
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  have hkernel := palatiniSGKWeights_unitModel_eq_kernel (I := I) (M := M) g₀ g₁ P S htie x
    (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
  rw [show Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S)) x
      ![v 0, v 1,
        tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)] =
      ResidualCoefficient.sharpGradKoszulKernelBilin (I := I) g₀ g₁ S x
        (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) from by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hkernel]

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma palatiniCovGrad_unitModel_smul (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) (x : M) (v : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (c • T)) x v =
      c * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T) x v := by
  rw [CovariantGradient.covGrad_smul (I := I) (M := M)]
  rw [Tensor.CovGrad.unitModel_smul (I := I) (M := M) g₀ 3 c (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T) x]
  rw [smul_apply, smul_eq_mul]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma palatiniCcTensor02SymmCovGrad3_unitModel_smul (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) (x : M) (v : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3 (I := I) g₀ (c • T)) x v =
      c * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3 (I := I) g₀ T) x v := by
  rw [Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3_def, Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3_def, Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_smul (I := I) (M := M) g₀ c T]
  exact palatiniCovGrad_unitModel_smul (I := I) (M := M) g₀ (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T) c x v

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma palatiniKoszulCc_unitModel_smul (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) (x : M) (m : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.koszulCovecCc (I := I) g₀ (c • T)) x m =
      c * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.koszulCovecCc (I := I) g₀ T) x m := by
  let mt : Fin 3 → TangentSpace I x :=
    fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)
  rw [show m = ![
      tangentSpaceModelContinuousLinearEquiv (I := I) x (mt 0),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (mt 1),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (mt 2)] from by
    have hm : m = ![m 0, m 1, m 2] := by
      funext k
      fin_cases k <;> rfl
    simpa only [mt, ContinuousLinearEquiv.apply_symm_apply] using hm]
  rw [Tensor.koszulCovecCc_unitModel (I := I) g₀ (c • T) x (mt 1) (mt 2) (mt 0),
    Tensor.koszulCovecCc_unitModel (I := I) g₀ T x (mt 1) (mt 2) (mt 0)]
  rw [palatiniCcTensor02SymmCovGrad3_unitModel_smul (I := I) (M := M) g₀ T c x,
    palatiniCcTensor02SymmCovGrad3_unitModel_smul (I := I) (M := M) g₀ T c x,
    palatiniCcTensor02SymmCovGrad3_unitModel_smul (I := I) (M := M) g₀ T c x]
  ring

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma palatiniKRaw_unitModel_smul (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) (x : M) (m : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ (c • T)) x m =
      c * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ T) x m := by
  rw [show m = ![m 0, m 1, m 2] from by
    funext k
    fin_cases k <;> rfl]
  rw [palatiniKRaw_unitModel (I := I) (M := M) g₀ (c • T) x (m 1) (m 2) (m 0),
    palatiniKRaw_unitModel (I := I) (M := M) g₀ T x (m 1) (m 2) (m 0)]
  rw [palatiniCovGrad_unitModel_smul (I := I) (M := M) g₀ T c x,
    palatiniCovGrad_unitModel_smul (I := I) (M := M) g₀ T c x,
    palatiniCovGrad_unitModel_smul (I := I) (M := M) g₀ T c x]
  ring

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma palatiniSGKMvWeight_smul (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 6)) (T : SmoothCcTensor g₀ 0 2) (c : ℝ) :
    sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ (c • T) (c • T) =
      (c * c) • sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ T T := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro t
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  have hdecomp := DifferentialGeometry.Analysis.Sobolev.tensor0S_zero_rank_decomp_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) x t
  rw [hdecomp, map_smul, map_smul]
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, Tensor0SSpace.toModel_smul,
    smul_apply, smul_apply]
  refine congrArg _ ?_
  change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ (c • T) (c • T)) x m =
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      ((c * c) • sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ T T) x m
  rw [Tensor.CovGrad.unitModel_smul (I := I) (M := M) g₀ 4 (c * c)
    (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ T T) x]
  rw [smul_apply, smul_eq_mul]
  rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ (c • T) (c • T) =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
        (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3
              (koszulCovGradRaw (I := I) (M := M) g₀ (c • T)))
            (Tensor.koszulCovecCc (I := I) g₀ (c • T)))) from rfl]
  rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ T T =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
        (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
            (Tensor.koszulCovecCc (I := I) g₀ T))) from rfl]
  rw [palatiniSGKMvWeight_unitModel_gen (I := I) (M := M) g₀ g₁ σ (c • T) (c • T) x m,
    palatiniSGKMvWeight_unitModel_gen (I := I) (M := M) g₀ g₁ σ T T x m]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [palatiniKoszulCc_unitModel_smul (I := I) (M := M) g₀ T c x,
    palatiniKRaw_unitModel_smul (I := I) (M := M) g₀ T c x]
  ring

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma palatiniSGKWeights_pair_smul (g₀ g₁ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) :
    (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne (c • T) (c • T) +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo (c • T) (c • T)) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree (c • T) (c • T) +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour (c • T) (c • T)) =
      (c * c) •
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)) := by
  rw [palatiniSGKMvWeight_smul (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T c,
    palatiniSGKMvWeight_smul (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T c,
    palatiniSGKMvWeight_smul (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T c,
    palatiniSGKMvWeight_smul (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T c]
  rw [← smul_add, ← smul_add, ← smul_sub]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniXiChain_toModel (g₀ : SmoothRiemannianMetric I M)
    (X : SmoothCcTensor g₀ 0 4) (x : M) (D : Tensor0SSpace 2 I x) (w : Fin 6 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D) w =
      Tensor0SSpace.toModel D
          ![(fun i => w (TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation i)) 0, (fun i => w (TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation i)) 1] *
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 X x
          (fun k : Fin 4 => (fun i => w (TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation i)) (Fin.natAdd 2 k)) := by
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D) =
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        tensorRSDomDomCongr TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          ((Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x)) D) from by
    rw [Tensor.rsDomDomCongrSection_toSection]]
  rw [toModel_rsDomDomCongr_apply (I := I) (M := M) TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
    ((Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x) D]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  exact DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.slotExtendIter_two_toModel (I := I) (M := M) g₀ X x D
    (fun i => w (TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation i))

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
lemma sharpGradKoszulDecomposition_smul (g₀ g₁ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) :
    Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne (c • T) (c • T) +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo (c • T) (c • T)) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree (c • T) (c • T) +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour (c • T) (c • T)))) =
    (c * c) • Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))) := by
  classical
  rw [palatiniSGKWeights_pair_smul (I := I) (M := M) g₀ g₁ T c]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (((c * c) • Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))).toSection x)) D)
                =
      (c * c) • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
                sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
              (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
                sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))).toSection x)
                  D) from by
    rw [show ((((c * c) • Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))).toSection x)) =
        (c * c) • ((Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
                sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
              (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
                sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))).toSection x)
                  from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rfl]
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rw [palatiniXiChain_toModel (I := I) (M := M) g₀ ((c * c) •
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))) x D w,
    palatiniXiChain_toModel (I := I) (M := M) g₀
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)) x D w]
  rw [Tensor.CovGrad.unitModel_smul (I := I) (M := M) g₀ 4 (c * c)
    ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)) x]
  rw [smul_apply, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniTensorProd_toModel (x : M) (D : Tensor0SSpace 2 I x)
    (W : Tensor0SSpace 4 I x) (u : Fin 6 → E) :
    Tensor0SSpace.toModel (ConnectionDifference.tensorProdWithCLM (I := I) 2 4 x D W) u =
      Tensor0SSpace.toModel D ![u 0, u 1] *
        Tensor0SSpace.toModel W ![u 2, u 3, u 4, u 5] := by
  rw [ConnectionDifference.tensorProdWithCLM_apply (I := I) 2 4 x D W, Tensor0SSpace.toModel_ofModel]
  rw [Bundle.continuousMultilinearMap.modelProduct_apply]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg _ ?_
    funext k
    fin_cases k <;> rfl
  · refine congrArg _ ?_
    funext k
    fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniSGKProd_toSection (g₀ : SmoothRiemannianMetric I M)
    (X : SmoothCcTensor g₀ 0 4) (x : M) (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D =
      Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Tensor0SSpace.toModel (ConnectionDifference.tensorProdWithCLM (I := I) 2 4 x D
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from X.toSection x)
              (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))))) := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  beta_reduce
  rw [Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [palatiniTensorProd_toModel (I := I) (M := M) x D]
  rw [palatiniXiChain_toModel (I := I) (M := M) g₀ X x D w]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg _ ?_
    funext k
    fin_cases k <;> rfl
  · rw [show Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 X x
        (fun k : Fin 4 => (fun i => w (TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation i)) (Fin.natAdd 2 k)) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from X.toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
          (fun k : Fin 4 => (fun i => w (TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation i)) (Fin.natAdd 2 k)) from rfl]
    refine congrArg _ ?_
    funext k
    fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem palatiniTensorProdField_jointContMDiffOn (m k : ℕ) {S : Set ℝ}
    (P : ∀ p : M × ℝ, Tensor0SSpace m I p.1)
    (Q : ∀ p : M × ℝ, Tensor0SSpace k I p.1)
    (hP : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel m ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel m ℝ E)
        (E := fun z : M => Tensor0SSpace m I z) p.1 (P p))
      ((Set.univ : Set M) ×ˢ S))
    (hQ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel k ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel k ℝ E)
        (E := fun z : M => Tensor0SSpace k I z) p.1 (Q p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel (m + k) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel (m + k) ℝ E)
        (E := fun z : M => Tensor0SSpace (m + k) I z) p.1
        (ConnectionDifference.tensorProdWithCLM (I := I) m k p.1 (P p) (Q p)))
      ((Set.univ : Set M) ×ˢ S) := by
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  have hP' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := Tensor0SModel m ℝ E)
    (E := fun z : M => Tensor0SSpace m I z)).mp (hP p₀ hp₀)
  have hQ' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := Tensor0SModel k ℝ E)
    (E := fun z : M => Tensor0SSpace k I z)).mp (hQ p₀ hp₀)
  have h_combine : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, Tensor0SModel (m + k) ℝ E) ∞
      (fun p : M × ℝ => Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) m k
        ((trivializationAt (Tensor0SModel m ℝ E)
          (fun z : M => Tensor0SSpace m I z) x₀ ⟨p.1, P p⟩).2)
        ((trivializationAt (Tensor0SModel k ℝ E)
          (fun z : M => Tensor0SSpace k I z) x₀ ⟨p.1, Q p⟩).2))
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    ((contMDiffWithinAt_const (c := Bundle.continuousMultilinearMap.modelProductL
        (𝕜 := ℝ) (F := E) m k)).clm_apply hP'.2).clm_apply hQ'.2
  have hpointwise : ∀ p : M × ℝ,
      p.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet →
      (trivializationAt (Tensor0SModel (m + k) ℝ E)
        (fun z : M => Tensor0SSpace (m + k) I z) x₀
        ⟨p.1, ConnectionDifference.tensorProdWithCLM (I := I) m k p.1 (P p) (Q p)⟩).2 =
      Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) m k
        ((trivializationAt (Tensor0SModel m ℝ E)
          (fun z : M => Tensor0SSpace m I z) x₀ ⟨p.1, P p⟩).2)
        ((trivializationAt (Tensor0SModel k ℝ E)
          (fun z : M => Tensor0SSpace k I z) x₀ ⟨p.1, Q p⟩).2) := by
    intro p hx
    apply ContinuousMultilinearMap.ext
    intro v
    rw [Bundle.continuousMultilinearMap.modelProductL_apply,
      Bundle.continuousMultilinearMap.modelProduct_apply]
    set symmL := (trivializationAt E (TangentSpace I) x₀).symmL ℝ p.1 with hsymmL
    change (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
        (Tensor0SSpace.toModel (P p))
        (Tensor0SSpace.toModel (Q p)))
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) p.1 (symmL (v i))) = _
    rw [Bundle.continuousMultilinearMap.modelProduct_apply]
    rfl
  refine h_combine.congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S),
        p.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact hpointwise p hx
  · exact hpointwise p₀ (by rw [← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniSection_smul_apply (g₀ : SmoothRiemannianMetric I M)
    (r s : ℕ) (c : ℝ) (A : SmoothCcTensor g₀ r s) (x : M) (D : Tensor0SSpace r I x) :
    (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
      (c • A).toSection x) D =
      c • (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from A.toSection x) D := by
  rw [SmoothCcTensor.toSection_smul]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniSGKWeightedTerm_unitEval (g₀ g₁ : SmoothRiemannianMetric I M)
    (τ : Equiv.Perm (Fin 6)) (P S : SmoothCcTensor g₀ 0 2) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ τ P S).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
    cometricDoubleTraceFib (I := I) g₁ 4 x
      (unitEvalSection (I := I) (M := M) g₀ 6
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3
              (koszulCovGradRaw (I := I) (M := M) g₀ S))
            (Tensor.koszulCovecCc (I := I) g₀ P))) x) := by
  rw [sharpGradKoszulWeightedTerm, OperatorField.operatorFieldComposition_toSection]
  rfl

omit [SigmaCompactSpace M] in
theorem ricciCovariantTermSharpGradKoszulResidualField_metricPerturbationPath_covariantJetJointSmoothness
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ) :
    CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => ResidualCoefficient.ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T)) (δ := δ) (δ' := δ) := by
  classical
  let gm : ℝ → SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g₀ T 0 hδ hδZ
  let Z (τ : Equiv.Perm (Fin 6)) : SmoothCcTensor g₀ 0 6 :=
    Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3
          (koszulCovGradRaw (I := I) (M := M) g₀ T))
        (Tensor.koszulCovecCc (I := I) g₀ T))
  let V (τ : Equiv.Perm (Fin 6)) (q : M × ℝ) : Tensor0SSpace 4 I q.1 :=
    cometricDoubleTraceFib (I := I) (gm q.2) 4 q.1
      (unitEvalSection (I := I) (M := M) g₀ 6 (Z τ) q.1)
  let W (s : ℝ) : SmoothCcTensor g₀ 0 4 :=
    (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ (gm s)
        sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ (gm s)
        sharpGradKoszulPermutationTwo T T) -
    (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ (gm s)
        sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ (gm s)
        sharpGradKoszulPermutationFour T T)
  let Wv (q : M × ℝ) : Tensor0SSpace 4 I q.1 :=
    (V sharpGradKoszulPermutationOne q + V sharpGradKoszulPermutationTwo q) -
      (V sharpGradKoszulPermutationThree q + V sharpGradKoszulPermutationFour q)
  have hW (q : M × ℝ) :
      (show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
        (W q.2).toSection q.1) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) q.1) = Wv q := by
    dsimp only [W]
    rw [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_add,
      SmoothCcTensor.toSection_add]
    change
      (((show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ (gm q.2)
            sharpGradKoszulPermutationOne T T).toSection q.1)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) q.1) +
        (show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ (gm q.2)
            sharpGradKoszulPermutationTwo T T).toSection q.1)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) q.1)) -
        ((show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ (gm q.2)
            sharpGradKoszulPermutationThree T T).toSection q.1)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) q.1) +
        (show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ (gm q.2)
            sharpGradKoszulPermutationFour T T).toSection q.1)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) q.1))) = Wv q
    rw [palatiniSGKWeightedTerm_unitEval, palatiniSGKWeightedTerm_unitEval,
      palatiniSGKWeightedTerm_unitEval, palatiniSGKWeightedTerm_unitEval]
  have hV : ∀ τ : Equiv.Perm (Fin 6),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
          (E := fun z : M => Tensor0SSpace 4 I z) q.1 (V τ q))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
    intro τ
    have hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 6 ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
          (E := fun z : M => Tensor0SSpace 6 I z) q.1
          (unitEvalSection (I := I) (M := M) g₀ 6 (Z τ) q.1))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :=
      ((contMDiff_unitEvalSection (I := I) (M := M) g₀ 6 (Z τ)).comp_contMDiffOn
        contMDiffOn_fst).mono (Set.subset_univ _)
    exact cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
      g₀ T 0 hδ hδZ
      (fun q : M × ℝ => unitEvalSection (I := I) (M := M) g₀ 6 (Z τ) q.1) hZ
  have hX12 := jointTotalSpace_add (I := I) (M := M) (d := 4)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) _ _
    (hV sharpGradKoszulPermutationOne) (hV sharpGradKoszulPermutationTwo)
  have hX34 := jointTotalSpace_add (I := I) (M := M) (d := 4)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) _ _
    (hV sharpGradKoszulPermutationThree) (hV sharpGradKoszulPermutationFour)
  have hX := jointTotalSpace_sub (I := I) (M := M) (d := 4)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) _ _ hX12 hX34
  have hperY : ∀ (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) p.1
          (ResidualCoefficient.sharpGradKoszulBiContrFib (I := I) g₀ (gm p.2) (p.2 • T) p.1 (Y p.1)))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
    intro Y
    let TP (q : M × ℝ) := ConnectionDifference.tensorProdWithCLM (I := I) 2 4 q.1 (Y q.1) (Wv q)
    let RX (q : M × ℝ) := Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := q.1)
      (ContinuousMultilinearMap.domDomCongr TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation (Tensor0SSpace.toModel (TP q)))
    let DT4 (q : M × ℝ) := cometricDoubleTraceFib (I := I) (gm q.2) 4 q.1 (RX q)
    let DT2 (q : M × ℝ) := cometricDoubleTraceFib (I := I) (gm q.2) 2 q.1 (DT4 q)
    have hYj : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) q.1 (Y q.1))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :=
      (Y.contMDiff.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
    have hTP := palatiniTensorProdField_jointContMDiffOn (I := I) (M := M) 2 4
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (fun q : M × ℝ => Y q.1) Wv hYj hX
    have hRX := domDomCongrField_jointContMDiffOn (I := I) (M := M) (d := 6) TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) TP hTP
    have hDT4 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
      g₀ T 0 hδ hδZ RX hRX
    have hDT2 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2)
      g₀ T 0 hδ hδZ DT4 hDT4
    have hsmul := Tensor.CovGrad.RicciDeTurck.jointTotalSpace0S_smulFun_local (I := I) (M := M) (d := 2)
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (f := fun s : ℝ => (2 : ℝ) * (s * s))
      ((contDiff_const.mul (contDiff_id.mul contDiff_id) :
        ContDiff ℝ ∞ (fun s : ℝ => (2 : ℝ) * (s * s)))) DT2 hDT2
    refine hsmul.congr (fun q hq => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
      (E := fun z : M => Tensor0SSpace 2 I z) q.1 t) ?_
    have hs : q.2 ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) := hq.2
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (gm q.2).inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ (q.2 • T) y v w := by
      intro y v w
      have h0 := metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs y v w
      rwa [show convexPerturbation (I := I) g₀ T 0 q.2 = q.2 • T from by
        rw [convexPerturbation, smul_zero, zero_add]] at h0
    change (show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
      (ResidualCoefficient.ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀
        (gm q.2) (q.2 • T)).toSection q.1) (Y q.1) = _
    rw [ricciCovariantTermSharpGradKoszulResidualField_eq_decomposition (I := I) (M := M)
      g₀ (gm q.2) (q.2 • T) (q.2 • T) htie,
      sharpGradKoszulDecomposition_smul (I := I) (M := M) g₀ (gm q.2) T q.2]
    change (show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
      ((2 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (gm q.2))
        ((q.2 * q.2) • Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 (W q.2)))).toSection q.1)
        (Y q.1) = _
    rw [OperatorField.operatorFieldComposition_smul_right (I := I) (M := M) g₀ 2 6 2]
    rw [palatiniSection_smul_apply, palatiniSection_smul_apply, smul_smul]
    refine congrArg (fun t => ((2 : ℝ) * (q.2 * q.2)) • t) ?_
    rw [OperatorField.operatorFieldComposition_toSection]
    change cometricDoubleTraceFib (I := I) (gm q.2) 2 q.1
      (cometricDoubleTraceFib (I := I) (gm q.2) 4 q.1
        ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 6 I q.1 from
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 (W q.2))).toSection q.1) (Y q.1))) = DT2 q
    rw [palatiniSGKProd_toSection (I := I) (M := M) g₀ (W q.2) q.1 (Y q.1), hW q]
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ => ResidualCoefficient.sharpGradKoszulBiContrFib (I := I) g₀ (gm p.2) (p.2 • T) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) hperY
  refine hCLM.congr (fun p _ => ?_)
  rfl

omit [SigmaCompactSpace M] in
theorem ricciContractionRemainderField_metricPerturbationPath_covariantJetJointSmoothness
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ) :
    CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => ResidualCoefficient.ricciContractionRemainderField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T)) (δ := δ) (δ' := δ) := by
  classical
  have hperY : ∀ (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) p.1
          (ResidualCoefficient.ricciContractionBiContrFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2)
            (p.2 • T) p.1 (Y p.1)))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
    intro Y
    have hXiApp : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 6 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
          (E := fun z : M => Tensor0SSpace 6 I z) x
          ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
            (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x) (Y x))) :=
      ContMDiff.clm_bundle_apply (b := id)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection.contMDiff Y.contMDiff
    have hXiJoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 6 ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
          (E := fun z : M => Tensor0SSpace 6 I z) q.1
          ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 6 I q.1 from
            (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection q.1) (Y q.1)))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :=
      (hXiApp.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
    have hcdtf4 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
      g₀ T 0 hδ hδZ
      (fun q : M × ℝ => (show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 6 I q.1 from
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection q.1) (Y q.1)) hXiJoint
    have hcdtf2 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2)
      g₀ T 0 hδ hδZ
      (fun q : M × ℝ => cometricDoubleTraceFib (I := I)
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
        ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 6 I q.1 from
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection q.1) (Y q.1))) hcdtf4
    have hsmul := Tensor.CovGrad.RicciDeTurck.jointTotalSpace0S_smulFun_local (I := I) (M := M) (d := 2)
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (f := fun s : ℝ => (-(1 / 2) : ℝ) * s)
      ((contDiff_const.mul contDiff_id :
        ContDiff ℝ ∞ (fun s : ℝ => (-(1 / 2) : ℝ) * s)))
      (fun q : M × ℝ => cometricDoubleTraceFib (I := I)
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 2 q.1
        (cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 6 I q.1 from
            (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection q.1) (Y q.1))))
      hcdtf2
    refine hsmul.congr (fun q _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
      (E := fun z : M => Tensor0SSpace 2 I z) q.1 t) ?_
    have h1 : ResidualCoefficient.ricciContractionBiContrFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2)
        (q.2 • T) q.1 (Y q.1) =
        (show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
          (((-(1 / 2) : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
            (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ (q.2 • T) +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ (q.2 • T))))).toSection q.1))
          (Y q.1) := by
      rw [← palatiniRicciContraction_eq_decomposition (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) (q.2 • T)]
      rfl
    rw [h1]
    rw [palatiniRicciContractionXi_smul (I := I) (M := M) g₀ T q.2]
    rw [OperatorField.operatorFieldComposition_smul_right (I := I) (M := M) g₀ 2 6 2 q.2
      (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))]
    rw [show ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
        (((-(1 / 2) : ℝ) • q.2 • OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1)) (Y q.1)) =
        ((-(1 / 2) : ℝ) * q.2) • ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
          ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
            (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1)) (Y q.1))
                    from by
      rw [show ((((-(1 / 2) : ℝ) • q.2 • OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1)) =
          (-(1 / 2) : ℝ) • q.2 • ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
            (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1) from by
        rw [SmoothCcTensor.toSection_smul, SmoothCcTensor.toSection_smul]; rfl]
      rw [show (((-(1 / 2) : ℝ) • q.2 • ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1)) : _) =
          ((-(1 / 2) : ℝ) * q.2) • ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
            (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1) from by
        rw [smul_smul]]
      rfl]
    refine congrArg (fun t => ((-(1 / 2) : ℝ) * q.2) • t) ?_
    rw [show ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
        ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1)) (Y q.1)) =
        cometricDoubleTraceFib (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 2 q.1
          (cometricDoubleTraceFib (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
            ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 6 I q.1 from
              (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
                (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                    palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection q.1) (Y q.1)))
                      from by
      rw [OperatorField.operatorFieldComposition_toSection]
      rfl]
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ => ResidualCoefficient.ricciContractionBiContrFib (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) (p.2 • T) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) hperY
  refine hCLM.congr (fun p _ => ?_)
  rfl




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

end
