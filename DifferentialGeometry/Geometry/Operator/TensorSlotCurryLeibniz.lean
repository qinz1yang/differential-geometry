module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorCommutator
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Parseval
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.FirstOrder.DirichletPairing

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Operator



open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (tensor00Scalar tensor00Scalar_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry (tensor0SToTensorRS tensor0SAsRS_apply)
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S
open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma tensor00Scalar_unitZeroSec (x : M) :
    tensor00Scalar (I := I) (M := M) x (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) = 1 := by
  rw [tensor00Scalar_apply (I := I) (M := M) x _ (fun k : Fin 0 => k.elim0)]
  rw [show ((DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) (fun k : Fin 0 => k.elim0) : ℝ) =
      Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) (fun k : Fin 0 => k.elim0) from rfl]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.constOfIsEmpty_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma tensor0SAsRS_unit_eval (t : ℕ) (x : M) (C : Tensor0SSpace t I x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
        tensor0SToTensorRS (I := I) (M := M) x C)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) = C := by
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
        tensor0SToTensorRS (I := I) (M := M) x C)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      tensor00Scalar (I := I) (M := M) x (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) • C from
    tensor0SAsRS_apply (I := I) (M := M) x C (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)]
  rw [tensor00Scalar_unitZeroSec (I := I) (M := M) x, one_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma contMDiff_tensor00Scalar_read
    (Y : Cₛ^∞⟮I; Tensor0SModel 0 ℝ E, (fun z : M => Tensor0SSpace 0 I z)⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun y : M => tensor00Scalar (I := I) (M := M) y (Y y)) := by
  have heq : (fun y : M => tensor00Scalar (I := I) (M := M) y (Y y)) =
      Tensor0SBridge.scalarFn I M (fun y : M => Y y) := by
    funext y
    rfl
  rw [heq]
  exact (Connection.Realization.contMDiff_scalarFn_iff_section I M (fun y : M => Y y)).mpr Y.contMDiff

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma contMDiff_tensor0SAsRS_wrap (t : ℕ) {C : Π y : M, Tensor0SSpace t I y}
    (hC : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel t ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel t ℝ E)
        (E := fun z : M => Tensor0SSpace t I z) y (C y))) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 t ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 t ℝ E)
        (E := fun z : M => TensorRSSpace 0 t I z) y
        (tensor0SToTensorRS (I := I) (M := M) y (C y))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 0 ℝ E) (V₁ := fun z : M => Tensor0SSpace 0 I z)
    (F₂ := Tensor0SModel t ℝ E) (V₂ := fun z : M => Tensor0SSpace t I z)
    (φ := fun y : M => tensor0SToTensorRS (I := I) (M := M) y (C y))
  intro Y
  have hsmul := ContMDiff.smul_section (n := (∞ : WithTop ℕ∞))
    (contMDiff_tensor00Scalar_read (I := I) (M := M) Y) hC
  refine hsmul.congr fun y => ?_
  rw [show ((fun z : M => tensor00Scalar (I := I) (M := M) z (Y z)) • C) y =
      tensor00Scalar (I := I) (M := M) y (Y y) • C y from rfl]
  rw [← tensor0SAsRS_apply (I := I) (M := M) y (C y) (Y y)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma contMDiff_unitEvalSection (g : SmoothRiemannianMetric I M) (k : ℕ)
    (Z : SmoothCcTensor g 0 k) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel k ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel k ℝ E)
        (E := fun z : M => Tensor0SSpace k I z) y
        ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace k I y from Z.toSection y)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) := by
  exact ContMDiff.clm_bundle_apply (b := fun y : M => y)
    (E₁ := fun z : M => Tensor0SSpace 0 I z) (E₂ := fun z : M => Tensor0SSpace k I z)
    (F₁ := Tensor0SModel 0 ℝ E) (F₂ := Tensor0SModel k ℝ E)
    Z.toSection.contMDiff (Connection.contMDiff_unitZeroSection (I := I) (M := M))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma contMDiff_slot0Read (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Z : SmoothCcTensor g 0 (s + 1)) {X : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I)))) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y
        (tensor0SToTensorRS (I := I) (M := M) y
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
            ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
              Z.toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) (X y)))) := by
  have hUzS := contMDiff_unitEvalSection (I := I) (M := M) g (s + 1) Z
  have hcur := fun y : M =>
    Multilinear.Bundle.contMDiffAt_curriedSection_of_contMDiffAt_section
      (I := I) (M := M)
      (fun z : M => (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace (s + 1) I z from
        Z.toSection z) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) y (hUzS y)
  have hCs := ContMDiff.clm_bundle_apply (b := fun y : M => y)
    (E₁ := TangentSpace I) (E₂ := fun z : M => Tensor0SSpace s I z)
    (F₁ := E) (F₂ := Tensor0SModel s ℝ E) hcur hX
  exact contMDiff_tensor0SAsRS_wrap (I := I) (M := M) s hCs

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem tensor0S_curry_covApply_slot0_leibniz_fib
    (g : SmoothRiemannianMetric I M) (s : ℕ) (Z : SmoothCcTensor g 0 (s + 1))
    {V X : Π b : M, TangentSpace I b}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, V b⟩ : TotalSpace E (TangentSpace I))))
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) :
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          covApply (tensorCov (I := I) g 0 (s + 1)) V
            (fun y : M => Z.toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))) (X x) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        covApply (tensorCov (I := I) g 0 s) V
          (fun y : M => tensor0SToTensorRS (I := I) (M := M) y
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
              ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
                Z.toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) (X y))) x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          Z.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)))
        ((Connection.leviCivitaConnection (I := I) g).toFun X x (V x)) := by
  classical
  let U := fun y : M =>
    (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
      Z.toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)
  let C := fun y : M =>
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y (U y)) (X y)
  let ρ := fun y : M =>
    tensor0SToTensorRS (I := I) (M := M) y (C y)
  have hVAt := (hV x).mdifferentiableAt (by simp)
  have hunitAt :=
    ((Connection.contMDiff_unitZeroSection (I := I) (M := M)) x).mdifferentiableAt (by simp)
  have hunit : Connection.TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (Connection.leviCivitaConnection (I := I) g)
      (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) x (V x) = 0 :=
    tensor0SCovariantDerivative_unitZero_eq_zero (I := I) (M := M)
      (Connection.leviCivitaConnection (I := I) g) x (V x)
  have hZAt := (Z.toSection.contMDiff x).mdifferentiableAt (by simp)
  have hA := tensorRSCovariantDerivative_apply_of_mdifferentiableAt (I := I) (M := M)
    0 (s + 1) (Connection.leviCivitaConnection (I := I) g) (fun y : M => Z.toSection y)
    (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) V hZAt hunitAt hVAt
  simp only [hunit, map_zero, sub_zero] at hA
  have hUzAt :=
    ((contMDiff_unitEvalSection (I := I) (M := M) g (s + 1) Z) x).mdifferentiableAt
      (by simp)
  have hB := Connection.tensor0SCovariantDerivative_curriedSection_hom_leibniz (I := I) (M := M)
    g s U hUzAt ⟨X, hX⟩ (V x)
  have hB' := eq_sub_of_add_eq hB.symm
  simp only [ContMDiffSection.coeFn_mk, Connection.Realization.curriedSection_apply] at hB'
  have hρAt :=
    ((contMDiff_slot0Read (I := I) (M := M) g s Z hX) x).mdifferentiableAt (by simp)
  have hsec : (fun y : M => (ρ y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) = C := by
    funext y
    exact tensor0SAsRS_unit_eval (I := I) (M := M) s y (C y)
  have hC := tensorRSCovariantDerivative_apply_of_mdifferentiableAt (I := I) (M := M)
    0 s (Connection.leviCivitaConnection (I := I) g) ρ
    (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) V hρAt hunitAt hVAt
  simp only [hunit, map_zero, sub_zero, hsec] at hC
  exact (congrArg (fun T =>
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x T) (X x)) hA).trans
    (hB'.trans (congrArg (fun T =>
      T - (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x (U x))
        ((Connection.leviCivitaConnection (I := I) g).toFun X x (V x))) hC.symm))

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem tensor0S_curry_covApply_slot0_leibniz
    (g : SmoothRiemannianMetric I M) (s : ℕ) (Z : SmoothCcTensor g 0 (s + 1))
    {V X : Π b : M, TangentSpace I b}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, V b⟩ : TotalSpace E (TangentSpace I))))
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) (m : Fin s → E) :
    Tensor0SSpace.toModel
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            covApply (tensorCov (I := I) g 0 (s + 1)) V
              (fun y : M => Z.toSection y) x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))) (X x)) m =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          covApply (tensorCov (I := I) g 0 s) V
            (fun y : M => tensor0SToTensorRS (I := I) (M := M) y
              ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
                ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
                  Z.toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) (X y))) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) m -
      Tensor0SSpace.toModel
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            Z.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)))
          ((Connection.leviCivitaConnection (I := I) g).toFun X x (V x))) m := by
  rw [tensor0S_curry_covApply_slot0_leibniz_fib (I := I) (M := M) g s Z hV hX x]
  rw [Tensor0SSpace.toModel_sub]
  rfl



end DifferentialGeometry.Geometry.Operator

end
